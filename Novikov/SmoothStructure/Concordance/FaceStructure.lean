module

public import Novikov.SmoothStructure.Concordance.Face

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure FaceData (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (Θ : DiffStructure I X) (ι : Y → X) where
  embedding : IsEmbedding ι
  lam : E' →L[ℝ] E
  mu : E →L[ℝ] E'
  κ : E →L[ℝ] ℝ
  left : ∀ v, mu (lam v) = v
  into : ∀ v ∈ range J, lam v ∈ range I
  κlam : ∀ v, κ (lam v) = 0
  onto : ∀ w ∈ range I, κ w = 0 → lam (mu w) = w
  proj : ∀ w ∈ range I, mu w ∈ range J
  adapted : ∀ y, ∃ e ∈ Θ.atlas, ι y ∈ e.source ∧
    ∀ p ∈ e.source, (p ∈ range ι ↔ κ (I (e p)) = 0)

namespace FaceData

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {Θ : DiffStructure I X}
  {ι : Y → X} (F : FaceData I J Θ ι)

def Adapted (e : OpenPartialHomeomorph X H) : Prop :=
  ∀ p ∈ e.source, (p ∈ range ι ↔ F.κ (I (e p)) = 0)

def lift (h : H') : H := I.symm (F.lam (J h))

theorem I_lift (h : H') : I (F.lift h) = F.lam (J h) :=
  I.right_inv (F.into _ (mem_range_self h))

theorem continuous_lift : Continuous F.lift :=
  I.continuous_symm.comp (F.lam.continuous.comp J.continuous)

theorem contMDiff_lift : ContMDiff J I ∞ F.lift :=
  (I.contMDiffOn_symm (n := ∞)).comp_contMDiff (F.lam.contMDiff.comp (J.contMDiff (n := ∞)))
    fun h => F.into _ (mem_range_self h)

variable {e : OpenPartialHomeomorph X H}

theorem J_value (he : F.Adapted e) {y : Y} (hy : ι y ∈ e.source) :
    J (J.symm (F.mu (I (e (ι y))))) = F.mu (I (e (ι y))) ∧
      F.lift (J.symm (F.mu (I (e (ι y))))) = e (ι y) := by
  have a : J (J.symm (F.mu (I (e (ι y))))) = F.mu (I (e (ι y))) :=
    J.right_inv (F.proj _ (mem_range_self _))
  refine ⟨a, ?_⟩
  have k := F.onto _ (mem_range_self (e (ι y))) ((he _ hy).1 (mem_range_self y))
  rw [lift, a, k, I.left_inv]

theorem on_face (he : F.Adapted e) {h : H'} (hh : F.lift h ∈ e.target) :
    e.symm (F.lift h) ∈ range ι := by
  refine (he _ (e.map_target hh)).2 ?_
  rw [e.right_inv hh, F.I_lift, F.κlam]

def chart [Nonempty Y] (e : OpenPartialHomeomorph X H) (he : F.Adapted e) :
    OpenPartialHomeomorph Y H' where
  toFun y := J.symm (F.mu (I (e (ι y))))
  invFun h := invFun ι (e.symm (F.lift h))
  source := ι ⁻¹' e.source
  target := F.lift ⁻¹' e.target
  map_source' y hy := by
    change F.lift (J.symm (F.mu (I (e (ι y))))) ∈ e.target
    rw [(F.J_value he hy).2]
    exact e.map_source hy
  map_target' h hh := by
    change ι (invFun ι (e.symm (F.lift h))) ∈ e.source
    rw [invFun_eq (F.on_face he hh)]
    exact e.map_target hh
  left_inv' y hy := by
    rw [(F.J_value he hy).2, e.left_inv hy, leftInverse_invFun F.embedding.injective]
  right_inv' h hh := by
    rw [invFun_eq (F.on_face he hh), e.right_inv hh, F.I_lift, F.left, J.left_inv]
  open_source := e.open_source.preimage F.embedding.continuous
  open_target := e.open_target.preimage F.continuous_lift
  continuousOn_toFun :=
    J.continuous_symm.comp_continuousOn (F.mu.continuous.comp_continuousOn
      (I.continuous.comp_continuousOn
        (e.continuousOn.comp F.embedding.continuous.continuousOn fun _ h => h)))
  continuousOn_invFun := by
    refine F.embedding.isInducing.continuousOn_iff.2 ?_
    refine (e.continuousOn_symm.comp F.continuous_lift.continuousOn fun _ h => h).congr
      fun h hh => ?_
    exact invFun_eq (F.on_face he hh)

theorem chart_mem [Nonempty Y] {e e' : OpenPartialHomeomorph X H} (he : F.Adapted e)
    (he' : F.Adapted e') (k : e.symm.trans e' ∈ contDiffGroupoid ∞ I) :
    (F.chart e he).symm.trans (F.chart e' he') ∈ contDiffGroupoid ∞ J := by
  have key : ∀ (a b : OpenPartialHomeomorph X H) (ha : F.Adapted a) (hb : F.Adapted b),
      ContDiffOn ℝ ∞ (I ∘ a.symm.trans b ∘ I.symm)
        (I.symm ⁻¹' (a.symm.trans b).source ∩ range I) →
      ContDiffOn ℝ ∞ (J ∘ (F.chart a ha).symm.trans (F.chart b hb) ∘ J.symm)
        (J.symm ⁻¹' ((F.chart a ha).symm.trans (F.chart b hb)).source ∩ range J) := by
    intro a b ha hb c
    have src : ∀ v ∈ J.symm ⁻¹' ((F.chart a ha).symm.trans (F.chart b hb)).source ∩ range J,
        F.lift (J.symm v) ∈ a.target ∧ a.symm (F.lift (J.symm v)) ∈ b.source ∧
          F.lift (J.symm v) = I.symm (F.lam v) := by
      intro v hv
      have h1 : F.lift (J.symm v) ∈ a.target := hv.1.1
      have h2 : ι (invFun ι (a.symm (F.lift (J.symm v)))) ∈ b.source := hv.1.2
      rw [invFun_eq (F.on_face ha h1)] at h2
      refine ⟨h1, h2, ?_⟩
      rw [lift, J.right_inv hv.2]
    have maps : MapsTo F.lam
        (J.symm ⁻¹' ((F.chart a ha).symm.trans (F.chart b hb)).source ∩ range J)
        (I.symm ⁻¹' (a.symm.trans b).source ∩ range I) := by
      intro v hv
      have s := src v hv
      refine ⟨?_, F.into _ hv.2⟩
      change I.symm (F.lam v) ∈ (a.symm.trans b).source
      rw [← s.2.2]
      exact ⟨s.1, s.2.1⟩
    refine (F.mu.contDiff.comp_contDiffOn (c.comp F.lam.contDiff.contDiffOn maps)).congr
      fun v hv => ?_
    have s := src v hv
    change J (J.symm (F.mu (I (b (ι (invFun ι (a.symm (F.lift (J.symm v)))))))))
      = F.mu (I (b (a.symm (I.symm (F.lam v)))))
    rw [J.right_inv (F.proj _ (mem_range_self _)), invFun_eq (F.on_face ha s.1), s.2.2]
  refine ⟨key e e' he he' k.1, ?_⟩
  have k' : e'.symm.trans e ∈ contDiffGroupoid ∞ I := by
    have := (contDiffGroupoid ∞ I).symm k
    rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] at this
  have r := key e' e he' he k'.1
  have q : ((F.chart e he).symm.trans (F.chart e' he')).symm
      = (F.chart e' he').symm.trans (F.chart e he) := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  rw [← q] at r
  exact r

def structure' : DiffStructure J Y :=
  letI : ChartedSpace H' Y :=
    { atlas := {c | ∃ (_ : Nonempty Y), ∃ e ∈ Θ.atlas, ∃ he : F.Adapted e, c = F.chart e he}
      chartAt := fun y => haveI : Nonempty Y := ⟨y⟩
        F.chart (F.adapted y).choose (F.adapted y).choose_spec.2.2
      mem_chart_source := fun y => (F.adapted y).choose_spec.2.1
      chart_mem_atlas := fun y => ⟨⟨y⟩, _, (F.adapted y).choose_spec.1,
        (F.adapted y).choose_spec.2.2, rfl⟩ }
  haveI : HasGroupoid Y (contDiffGroupoid ∞ J) := ⟨by
    rintro _ _ ⟨_, e, he, ae, rfl⟩ ⟨_, e', he', ae', rfl⟩
    exact F.chart_mem ae ae' (Θ.compatible e he e' he')⟩
  haveI := IsManifold.mk' J ∞ Y
  ofChartedSpace J Y

theorem chart_mem_atlas [Nonempty Y] (he : e ∈ Θ.atlas) (ae : F.Adapted e) :
    F.chart e ae ∈ F.structure'.atlas := by
  let : ChartedSpace H' Y :=
    { atlas := {c | ∃ (_ : Nonempty Y), ∃ e ∈ Θ.atlas, ∃ he : F.Adapted e, c = F.chart e he}
      chartAt := fun y => haveI : Nonempty Y := ⟨y⟩
        F.chart (F.adapted y).choose (F.adapted y).choose_spec.2.2
      mem_chart_source := fun y => (F.adapted y).choose_spec.2.1
      chart_mem_atlas := fun y => ⟨⟨y⟩, _, (F.adapted y).choose_spec.1,
        (F.adapted y).choose_spec.2.2, rfl⟩ }
  have : HasGroupoid Y (contDiffGroupoid ∞ J) := ⟨by
    rintro _ _ ⟨_, a, ha, aa, rfl⟩ ⟨_, b, hb, ab, rfl⟩
    exact F.chart_mem aa ab (Θ.compatible a ha b hb)⟩
  have := IsManifold.mk' J ∞ Y
  change _ ∈ IsManifold.maximalAtlas J ∞ Y
  exact IsManifold.subset_maximalAtlas ⟨inferInstance, e, he, ae, rfl⟩

theorem smooth_incl : F.structure'.Smooth Θ ι := by
  refine smooth_of_charts fun y => ?_
  have : Nonempty Y := ⟨y⟩
  obtain ⟨e, he, ye, ae⟩ := F.adapted y
  refine ⟨F.chart e ae, F.chart_mem_atlas he ae, e, he, F.lift, ye,
    F.contMDiff_lift.contMDiffAt, ?_, ?_⟩
  · change F.lift (J.symm (F.mu (I (e (ι y))))) ∈ e.target
    rw [(F.J_value ae ye).2]
    exact e.map_source ye
  · filter_upwards [(e.open_source.preimage F.embedding.continuous).mem_nhds ye] with z hz
    change ι z = e.symm (F.lift (J.symm (F.mu (I (e (ι z))))))
    rw [(F.J_value ae hz).2, e.left_inv hz]

def retractDomain (e : OpenPartialHomeomorph X H) : Set X :=
  e.source ∩ {p | I.symm (F.lam (F.mu (I (e p)))) ∈ e.target}

theorem isOpen_retractDomain (e : OpenPartialHomeomorph X H) : IsOpen (F.retractDomain e) := by
  have c : ContinuousOn (fun p => I.symm (F.lam (F.mu (I (e p))))) e.source :=
    I.continuous_symm.comp_continuousOn (F.lam.continuous.comp_continuousOn
      (F.mu.continuous.comp_continuousOn (I.continuous.comp_continuousOn e.continuousOn)))
  exact c.isOpen_inter_preimage e.open_source e.open_target

theorem mem_retractDomain (ae : F.Adapted e) {y : Y} (hy : ι y ∈ e.source) :
    ι y ∈ F.retractDomain e := by
  refine ⟨hy, ?_⟩
  change I.symm (F.lam (F.mu (I (e (ι y))))) ∈ e.target
  rw [F.onto _ (mem_range_self _) ((ae _ hy).1 (mem_range_self y)), I.left_inv]
  exact e.map_source hy

theorem exists_retract [Nonempty Y] (he : e ∈ Θ.atlas) (ae : F.Adapted e) :
    ∃ r : X → Y, Θ.SmoothOn F.structure' r (F.retractDomain e) ∧
      (∀ p ∈ F.retractDomain e, ι (r p) = e.symm (I.symm (F.lam (F.mu (I (e p)))))) ∧
      ∀ y, ι y ∈ e.source → r (ι y) = y := by
  set c := F.chart e ae with hc
  have cm := F.chart_mem_atlas he ae
  set r : X → Y := fun p => c.symm (J.symm (F.mu (I (e p)))) with hr
  have val : ∀ p ∈ F.retractDomain e,
      F.lift (J.symm (F.mu (I (e p)))) = I.symm (F.lam (F.mu (I (e p)))) := by
    intro p _
    rw [lift, J.right_inv (F.proj _ (mem_range_self _))]
  have tg : ∀ p ∈ F.retractDomain e, J.symm (F.mu (I (e p))) ∈ c.target := by
    intro p hp
    change F.lift (J.symm (F.mu (I (e p)))) ∈ e.target
    rw [val p hp]
    exact hp.2
  refine ⟨r, ?_, fun p hp => ?_, fun y hy => ?_⟩
  · have me : e ∈ (let _ := Θ.chartedSpace; IsManifold.maximalAtlas I ∞ X) := by
      let _ := Θ.chartedSpace
      have := Θ.isManifold
      exact IsManifold.subset_maximalAtlas he
    have mc : c ∈ (let _ := F.structure'.chartedSpace; IsManifold.maximalAtlas J ∞ Y) := by
      let _ := F.structure'.chartedSpace
      have := F.structure'.isManifold
      exact IsManifold.subset_maximalAtlas cm
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    let _ := F.structure'.chartedSpace
    have := F.structure'.isManifold
    have a : ContMDiffOn I J ∞ (fun p => J.symm (F.mu (I (e p)))) (F.retractDomain e) := by
      have a1 : ContMDiffOn I 𝓘(ℝ, E') ∞ (fun p => F.mu (I (e p))) e.source :=
        F.mu.contMDiff.comp_contMDiffOn ((I.contMDiff (n := ∞)).comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas me))
      exact (J.contMDiffOn_symm (n := ∞)).comp (a1.mono inter_subset_left)
        fun p _ => F.proj _ (mem_range_self _)
    change ContMDiffOn I J ∞ r (F.retractDomain e)
    exact (contMDiffOn_symm_of_mem_maximalAtlas mc).comp a tg
  · change ι (invFun ι (e.symm (F.lift (J.symm (F.mu (I (e p))))))) = _
    rw [invFun_eq (F.on_face ae (tg p hp)), val p hp]
  · change invFun ι (e.symm (F.lift (J.symm (F.mu (I (e (ι y))))))) = y
    rw [(F.J_value ae hy).2, e.left_inv hy, leftInverse_invFun F.embedding.injective]

theorem smoothOn_lift {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z]
    {τ : DiffStructure K Z} {f : Z → Y} {s : Set Z} (hs : IsOpen s)
    (h : τ.SmoothOn Θ (ι ∘ f) s) : τ.SmoothOn F.structure' f s := by
  have cont : ContinuousOn f s := by
    refine F.embedding.isInducing.continuousOn_iff.2 ?_
    let _ := τ.chartedSpace
    let _ := Θ.chartedSpace
    exact ContMDiffOn.continuousOn (I := K) (I' := I) (n := ∞) h
  have local_ : ∀ z ∈ s, ∃ t : Set Z, IsOpen t ∧ z ∈ t ∧ t ⊆ s ∧ τ.SmoothOn F.structure' f t := by
    intro z hz
    have : Nonempty Y := ⟨f z⟩
    obtain ⟨e, he, ye, ae⟩ := F.adapted (f z)
    obtain ⟨r, rs, -, rv⟩ := F.exists_retract he ae
    set t := s ∩ f ⁻¹' (ι ⁻¹' e.source) with ht
    have topen : IsOpen t :=
      cont.isOpen_inter_preimage hs (e.open_source.preimage F.embedding.continuous)
    refine ⟨t, topen, ⟨hz, ye⟩, inter_subset_left, ?_⟩
    have a : τ.SmoothOn F.structure' (r ∘ (ι ∘ f)) t :=
      SmoothOn.trans (h.restrictSet inter_subset_left) rs fun w hw => F.mem_retractDomain ae hw.2
    exact a.of_eqOn fun w hw => (rv _ hw.2).symm
  let _ := τ.chartedSpace
  let _ := F.structure'.chartedSpace
  intro z hz
  obtain ⟨t, topen, zt, -, k⟩ := local_ z hz
  have k' : ContMDiffOn K J ∞ f t := k
  exact (k'.contMDiffAt (topen.mem_nhds zt)).contMDiffWithinAt

theorem smooth_lift {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z]
    {τ : DiffStructure K Z} {f : Z → Y} (h : τ.Smooth Θ (ι ∘ f)) : τ.Smooth F.structure' f := by
  have k := F.smoothOn_lift isOpen_univ (h.smoothOn univ)
  let _ := τ.chartedSpace
  let _ := F.structure'.chartedSpace
  exact contMDiffOn_univ.1 k

theorem injective_mfderiv_incl (y : Y) :
    letI := F.structure'.chartedSpace
    letI := Θ.chartedSpace
    Injective (mfderiv J I ι y) := by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨e, he, ye, ae⟩ := F.adapted y
  obtain ⟨r, rs, -, rv⟩ := F.exists_retract he ae
  let _ := F.structure'.chartedSpace
  have := F.structure'.isManifold
  let _ := Θ.chartedSpace
  have := Θ.isManifold
  have si : ContMDiff J I ∞ ι := F.smooth_incl
  have rs' : ContMDiffOn I J ∞ r (F.retractDomain e) := rs
  have m : ι y ∈ F.retractDomain e := F.mem_retractDomain ae ye
  have rd : MDifferentiableAt I J r (ι y) :=
    (rs'.contMDiffAt ((F.isOpen_retractDomain e).mem_nhds m)).mdifferentiableAt (by simp)
  have c := mfderiv_comp y rd ((si y).mdifferentiableAt (by simp))
  have ev : r ∘ ι =ᶠ[𝓝 y] id := by
    filter_upwards [(e.open_source.preimage F.embedding.continuous).mem_nhds ye] with z hz
    exact rv z hz
  rw [ev.mfderiv_eq, mfderiv_id] at c
  intro a b h
  have h1 := DFunLike.congr_fun c a
  have h2 := DFunLike.congr_fun c b
  exact h1.trans ((congrArg _ h).trans h2.symm)

end FaceData

end Novikov.DiffStructure
