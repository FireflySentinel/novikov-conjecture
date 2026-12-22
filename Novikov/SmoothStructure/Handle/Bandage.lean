module

public import Novikov.SmoothStructure.Handle.Translation
public import Novikov.SmoothStructure.Handle.BandHomotopy
public import Novikov.SmoothStructure.Handle.Fibre
public import Novikov.SmoothStructure.Product.Local
public import Novikov.SmoothCobordism.SCobordism
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Novikov.WallSurgery.Normal.Boundary
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

theorem mem_atlas_of_mem_maximalAtlas (σ : DiffStructure I M) {e : OpenPartialHomeomorph M H}
    (h : letI := σ.chartedSpace; e ∈ IsManifold.maximalAtlas I ∞ M) : e ∈ σ.atlas := by
  let _ := σ.chartedSpace
  exact σ.maximal e fun e' he' => (h e' he').1

theorem mem_atlas_of_contMDiffOn (σ : DiffStructure I M) {e : OpenPartialHomeomorph M H}
    (h1 : letI := σ.chartedSpace; ContMDiffOn I I ∞ e e.source)
    (h2 : letI := σ.chartedSpace; ContMDiffOn I I ∞ e.symm e.target) : e ∈ σ.atlas := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  exact σ.mem_atlas_of_mem_maximalAtlas
    (OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn e h1 h2)

theorem mem_maximalAtlas_of_mem_atlas (σ : DiffStructure I M) {e : OpenPartialHomeomorph M H}
    (h : e ∈ σ.atlas) : letI := σ.chartedSpace; e ∈ IsManifold.maximalAtlas I ∞ M := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  exact IsManifold.subset_maximalAtlas h

theorem contMDiffOn_of_mem_atlas (σ : DiffStructure I M) {e : OpenPartialHomeomorph M H}
    (h : e ∈ σ.atlas) : letI := σ.chartedSpace; ContMDiffOn I I ∞ e e.source := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  exact contMDiffOn_of_mem_maximalAtlas (σ.mem_maximalAtlas_of_mem_atlas h)

theorem contMDiffOn_symm_of_mem_atlas (σ : DiffStructure I M) {e : OpenPartialHomeomorph M H}
    (h : e ∈ σ.atlas) : letI := σ.chartedSpace; ContMDiffOn I I ∞ e.symm e.target := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  exact contMDiffOn_symm_of_mem_maximalAtlas (σ.mem_maximalAtlas_of_mem_atlas h)

theorem restr_mem_atlas (σ : DiffStructure I M) {e : OpenPartialHomeomorph M H}
    (h : e ∈ σ.atlas) {s : Set M} (hs : IsOpen s) : e.restr s ∈ σ.atlas := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  exact σ.mem_atlas_of_mem_maximalAtlas
    (restr_mem_maximalAtlas (contDiffGroupoid ∞ I) (σ.mem_maximalAtlas_of_mem_atlas h) hs)

end Novikov.DiffStructure

namespace Novikov.EndCobordism

open DiffStructure Engulfing

theorem frontier_modelEquiv {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} (φ : ModelEquiv I J) (x : H) :
    J (φ.base x) ∈ frontier (range J) ↔ I x ∈ frontier (range I) := by
  have r : range J = φ.linear.toHomeomorph '' range I := by
    have h1 : J ∘ φ.base = φ.linear ∘ I := funext φ.comm
    have h2 := congrArg range h1
    rw [range_comp, range_comp, φ.base.surjective.range_eq, image_univ] at h2
    exact h2
  rw [φ.comm, r, ← Homeomorph.image_frontier]
  exact φ.linear.toHomeomorph.injective.mem_set_image

theorem isImmersion_comp_local {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N N' : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] [TopologicalSpace N'] [ChartedSpace H' N']
    [IsManifold J ∞ N'] {f : M → N} (hf : Manifold.IsImmersion I J ∞ f) {g : M → N'}
    (h : ∀ x, ∃ P : PartialDiffeomorph J J N N' ∞, f x ∈ P.source ∧ g =ᶠ[𝓝 x] P ∘ f) :
    Manifold.IsImmersion I J ∞ g := by
  refine Manifold.IsImmersionOfComplement.isImmersion (F := hf.complement) fun x => ?_
  have hx := hf.isImmersionOfComplement_complement x
  obtain ⟨P, hP, hg⟩ := h x
  set e : OpenPartialHomeomorph N N' := P.toOpenPartialHomeomorph with hedef
  set cod := e.symm.trans hx.codChart with hcod
  have hcodmem : cod ∈ IsManifold.maximalAtlas J ∞ N' := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).comp
        (P.contMDiffOn_invFun.mono fun y hy => hy.1) fun y hy => hy.2
    · exact P.contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).mono
          fun y hy => hy.1) fun y hy => hy.2
  have fc : Continuous f := continuous_iff_continuousAt.2 fun y =>
    (hf.isImmersionOfComplement_complement y).contMDiffAt.continuousAt
  obtain ⟨O, hO, hOo, xO⟩ : ∃ O, O ⊆ f ⁻¹' P.source ∧ IsOpen O ∧ x ∈ O :=
    ⟨f ⁻¹' P.source, Subset.rfl, e.open_source.preimage fc, hP⟩
  set dom := hx.domChart.restr O with hdom
  have dommem : dom ∈ IsManifold.maximalAtlas I ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ I) hx.domChart_mem_maximalAtlas hOo
  have mk : Manifold.IsImmersionAtOfComplement hf.complement I J ∞ (P ∘ f) x := by
    have cont : ContinuousAt (P ∘ f) x :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hP)).comp fc.continuousAt
    have eP : e.symm (e (f x)) = f x := e.left_inv hP
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt cont hx.equiv dom cod ?_ ?_
      dommem hcodmem fun u hu => ?_
    · rw [hdom, OpenPartialHomeomorph.restr_source' _ _ hOo]
      exact ⟨hx.mem_domChart_source, xO⟩
    · refine ⟨e.map_source hP, ?_⟩
      change e.symm (e (f x)) ∈ hx.codChart.source
      rw [eP]
      exact hx.mem_codChart_source
    · have hu' : u ∈ (hx.domChart.extend I).target ∧ hx.domChart.symm (I.symm u) ∈ O := by
        rw [hdom, OpenPartialHomeomorph.extend_target] at hu
        obtain ⟨h1, h2⟩ := hu
        have h1' : I.symm u ∈ hx.domChart.target ∩ hx.domChart.symm ⁻¹' interior O := h1
        refine ⟨?_, interior_subset h1'.2⟩
        rw [OpenPartialHomeomorph.extend_target]
        exact ⟨h1'.1, h2⟩
      have key := hx.writtenInCharts hu'.1
      have m : f (hx.domChart.symm (I.symm u)) ∈ e.source := hO hu'.2
      have el : e.symm (e (f (hx.domChart.symm (I.symm u)))) = f (hx.domChart.symm (I.symm u)) :=
        e.left_inv m
      change J (hx.codChart (e.symm (e (f (hx.domChart.symm (I.symm u)))))) = hx.equiv (u, 0)
      rw [el]
      exact key
  exact mk.congr_of_eventuallyEq hg.symm

theorem isImmersion_of_sliceData {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N Z : Type*} [TopologicalSpace N]
    [TopologicalSpace Z] (ρ : DiffStructure I N) (Θ : DiffStructure (I.prod (𝓡∂ 1)) Z)
    {s : N → Z} (sc : Continuous s)
    (data : ∀ x, ∃ c ∈ Θ.atlas, ∃ d ∈ ρ.atlas, x ∈ d.source ∧
      ∀ w ∈ d.source, s w ∈ c.source ∧ c (s w) = (d w, Collaring.atTime 0)) :
    letI := ρ.chartedSpace
    letI := Θ.chartedSpace
    Manifold.IsImmersion I (I.prod (𝓡∂ 1)) ∞ s := by
  let _ := ρ.chartedSpace
  let _ := Θ.chartedSpace
  have := ρ.isManifold
  have := Θ.isManifold
  refine Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x => ?_
  obtain ⟨c, hc, d, hd, hx, h⟩ := data x
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt sc.continuousAt
    (ContinuousLinearEquiv.refl ℝ (E × EuclideanSpace ℝ (Fin 1))) d c hx (h x hx).1
    (ρ.mem_maximalAtlas_of_mem_atlas hd) (Θ.mem_maximalAtlas_of_mem_atlas hc) fun u hu => ?_
  rw [OpenPartialHomeomorph.extend_target] at hu
  obtain ⟨h1, h2⟩ := hu
  have h1 : I.symm u ∈ d.target := h1
  have m := h (d.symm (I.symm u)) (d.map_target h1)
  change (I.prod (𝓡∂ 1)) (c (s (d.symm (I.symm u)))) = (u, 0)
  rw [m.2, d.right_inv h1]
  refine Prod.ext (I.right_inv h2) ?_
  change (Collaring.atTime 0).1 = 0
  ext i
  rw [Subsingleton.elim i 0]
  exact Collaring.time_atTime_of_nonneg le_rfl

theorem sliceData_quotient {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N Z : Type*} [TopologicalSpace N]
    [TopologicalSpace Z] [Nonempty N] [Nonempty Z] (SN : Shift N) (SZ : Shift Z)
    (ρ : DiffStructure I N) (Θ : DiffStructure (I.prod (𝓡∂ 1)) Z)
    (hρ : ρ.Smooth ρ SN.toHomeomorph) (hρ' : ρ.Smooth ρ SN.toHomeomorph.symm)
    (hΘ : Θ.Smooth Θ SZ.toHomeomorph) (hΘ' : Θ.Smooth Θ SZ.toHomeomorph.symm)
    {s : N → Z} (sc : Continuous s) {t : SN.Space → SZ.Space}
    (ht : ∀ w, t (SN.proj w) = SZ.proj (s w))
    (data : ∀ x, ∃ c ∈ Θ.atlas, ∃ d ∈ ρ.atlas, x ∈ d.source ∧
      ∀ w ∈ d.source, s w ∈ c.source ∧ c (s w) = (d w, Collaring.atTime 0)) :
    ∀ y, ∃ c ∈ (SZ.smoothStructure Θ hΘ hΘ').atlas, ∃ d ∈ (SN.smoothStructure ρ hρ hρ').atlas,
      y ∈ d.source ∧ ∀ w ∈ d.source, t w ∈ c.source ∧ c (t w) = (d w, Collaring.atTime 0) := by
  intro y
  obtain ⟨x, rfl⟩ := SN.surjective_proj y
  obtain ⟨c, hc, d, hd, hx, h⟩ := data x
  set O : Set N := SN.window x ∩ d.source ∩ s ⁻¹' SZ.window (s x) with hO
  have Oo : IsOpen O :=
    ((SN.isOpen_window x).inter d.open_source).inter ((SZ.isOpen_window (s x)).preimage sc)
  have xO : x ∈ O := ⟨⟨SN.mem_window x, hx⟩, SZ.mem_window (s x)⟩
  have PO : IsOpen (SN.proj '' O) := SN.isOpenMap_proj O Oo
  refine ⟨_, SZ.mem_atlas_smoothStructure Θ hΘ hΘ' (s x) hc, _,
    (SN.smoothStructure ρ hρ hρ').restr_mem_atlas
      (SN.mem_atlas_smoothStructure ρ hρ hρ' x hd) PO, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ PO]
    refine ⟨⟨⟨x, SN.mem_window x, rfl⟩, ?_⟩, ⟨x, xO, rfl⟩⟩
    change (SN.localSection x).symm (SN.proj x) ∈ d.source
    rw [SN.localSection_symm_proj (SN.mem_window x)]
    exact hx
  · intro w hw
    rw [OpenPartialHomeomorph.restr_source' _ _ PO] at hw
    obtain ⟨-, a, ha, rfl⟩ := hw
    have e1 : (SN.localSection x).symm (SN.proj a) = a := SN.localSection_symm_proj ha.1.1
    have e2 : (SZ.localSection (s x)).symm (SZ.proj (s a)) = s a := SZ.localSection_symm_proj ha.2
    have m := h a ha.1.2
    rw [ht]
    refine ⟨⟨⟨s a, ha.2, rfl⟩, ?_⟩, ?_⟩
    · change (SZ.localSection (s x)).symm (SZ.proj (s a)) ∈ c.source
      rw [e2]
      exact m.1
    · change c ((SZ.localSection (s x)).symm (SZ.proj (s a)))
        = (d ((SN.localSection x).symm (SN.proj a)), Collaring.atTime 0)
      rw [e1, e2]
      exact m.2

def lineEquiv (q : ℕ) (hq : 0 < q) : ModelEquiv (lineModel q) (manifoldModel (q + 1)) where
  base :=
    { toFun := fun p => ⟨Fin.snoc p.1.1 p.2, fun i hi => by
        have e : i = Fin.castSucc (⟨0, hq⟩ : Fin q) := Fin.ext hi
        rw [e, Fin.snoc_castSucc]
        exact p.1.2 _ rfl⟩
      invFun := fun v => (⟨Fin.init v.1, fun i hi => v.2 i.castSucc hi⟩, v.1 (Fin.last q))
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · exact Fin.init_snoc (α := fun _ => ℝ) p.2 p.1.1
        · exact Fin.snoc_last (α := fun _ => ℝ) p.2 p.1.1
      right_inv := fun v => Subtype.ext (Fin.snoc_init_self (α := fun _ => ℝ) v.1)
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact continuous_snd
        · simp only [Fin.snoc_castSucc]
          exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
      continuous_invFun :=
        (Continuous.subtype_mk (continuous_pi fun i =>
          (continuous_apply i.castSucc).comp continuous_subtype_val) _).prodMk
          ((continuous_apply _).comp continuous_subtype_val) }
  linear := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun v => (Fin.init v, v (Fin.last q))
      map_add' := fun a b => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      left_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℝ) p.2 p.1)
        (Fin.snoc_last (α := fun _ => ℝ) p.2 p.1)
      right_inv := fun v => Fin.snoc_init_self (α := fun _ => ℝ) v }
  comm _ := rfl

variable {q : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ChartedSpace (ManifoldHalfSpace q) M] [IsManifold (manifoldModel q) ∞ M]

theorem smoothOn_comp_general {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] {σ : DiffStructure I M} {τ : DiffStructure J N}
    {ρ : DiffStructure K P} {g : N → P} {f : M → N} {s : Set M} {t : Set N}
    (hg : τ.SmoothOn ρ g t) (hf : σ.SmoothOn τ f s) (h : MapsTo f s t) :
    σ.SmoothOn ρ (g ∘ f) s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := ρ.chartedSpace
  exact ContMDiffOn.comp (I' := J) hg hf h

theorem smoothOn_of_immersive_factor {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {K : ModelWithCorners ℝ E' H'} {M M' P : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace P] (σ : DiffStructure I M) (τ : DiffStructure I M')
    (Θ : DiffStructure K P) {f : M → M'} {g : M' → M} {s : M → P} {k : M' → P} {W : Set M}
    {W' : Set M'} (hW : IsOpen W) (hW' : IsOpen W') (hf : σ.SmoothOn τ f W)
    (hg : ContinuousOn g W') (hm : MapsTo g W' W) (hr : ∀ y ∈ W', f (g y) = y)
    (hd : ∀ x, letI := σ.chartedSpace; letI := Θ.chartedSpace; Injective (mfderiv I K s x))
    (hk : τ.SmoothOn Θ k (f '' W)) (hkW : IsOpen (f '' W)) (e : EqOn s (k ∘ f) W) :
    τ.SmoothOn σ g W' := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := Θ.chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  have := Θ.isManifold
  have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have fs : ContMDiffOn I I ∞ f W := hf
  have inj : ∀ x ∈ W, Injective (mfderiv I I f x) := by
    intro x hx u v huv
    have fd := (fs.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt n0
    have k' : ContMDiffOn I K ∞ k (f '' W) := hk
    have kd := (k'.contMDiffAt (hkW.mem_nhds (mem_image_of_mem f hx))).mdifferentiableAt n0
    have ev : s =ᶠ[𝓝 x] k ∘ f := eventuallyEq_of_mem (hW.mem_nhds hx) e
    refine hd x ?_
    rw [ev.mfderiv_eq, mfderiv_comp x kd fd]
    exact congrArg (mfderiv I K k (f x)) huv
  exact contMDiffOn_of_rightInverse (I := I) (J := I) hW hW' fs hg hm hr
    (fun y hy => inj _ (hm hy)) fun y hy =>
      (LinearMap.injective_iff_surjective
        (f := (show E →L[ℝ] E from mfderiv I I f (g y)).toLinearMap)).mp (inj _ (hm hy))

theorem smoothOn_mono_set {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {σ : DiffStructure I M} {τ : DiffStructure J N}
    {f : M → N} {s t : Set M} (h : σ.SmoothOn τ f t) (st : s ⊆ t) : σ.SmoothOn τ f s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact ContMDiffOn.mono h st

theorem contMDiffOn_chart_comp {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [TopologicalSpace M']
    (σ : DiffStructure I M) (τ : DiffStructure I M') {j : M → M'} {g : M' → H} {t : Set M}
    {U : Set M'} (hg : letI := τ.chartedSpace; ContMDiffOn I I ∞ g U)
    (hj : σ.SmoothOn τ j t) (hm : MapsTo j t U) :
    letI := σ.chartedSpace; ContMDiffOn I I ∞ (g ∘ j) t := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have hj' : ContMDiffOn I I ∞ j t := hj
  exact hg.comp hj' hm

theorem contMDiffOn_comp_chart {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [TopologicalSpace M']
    (σ : DiffStructure I M) (τ : DiffStructure I M') {j : M' → M} {g : H → M'} {t : Set H}
    {U : Set M'} (hg : letI := τ.chartedSpace; ContMDiffOn I I ∞ g t)
    (hj : τ.SmoothOn σ j U) (hm : MapsTo g t U) :
    letI := σ.chartedSpace; ContMDiffOn I I ∞ (j ∘ g) t := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have hj' : ContMDiffOn I I ∞ j U := hj
  exact hj'.comp hg hm

theorem mem_atlas_of_agree {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    (σ τ : DiffStructure I M) {U : Opens M} (h : σ.restrict U = τ.restrict U)
    {e : OpenPartialHomeomorph M H} (he : e ∈ τ.atlas) : e.restr U ∈ σ.atlas := by
  have r := τ.restr_mem_atlas he U.isOpen
  have toτ : σ.SmoothOn τ id U := smoothOn_id_of_restrict_eq h
  have ofτ : τ.SmoothOn σ id U := smoothOn_id_of_restrict_eq h.symm
  set c := e.restr (U : Set M) with hc
  have src : c.source ⊆ U := by
    rw [hc, OpenPartialHomeomorph.restr_source' _ _ U.isOpen]
    exact inter_subset_right
  have tgt : MapsTo c.symm c.target U := fun y hy => src (c.map_target hy)
  refine σ.mem_atlas_of_contMDiffOn ?_ ?_
  · exact contMDiffOn_chart_comp σ τ (j := id) (τ.contMDiffOn_of_mem_atlas r)
      (smoothOn_mono_set toτ src) fun y hy => hy
  · exact contMDiffOn_comp_chart σ τ (j := id) (τ.contMDiffOn_symm_of_mem_atlas r) ofτ tgt

omit [IsManifold (manifoldModel q) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem boundary_total (Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)) :
    Θ.boundary = edge q M ∪ univ ×ˢ {1} := by
  rw [boundary_eq (I := totalModel q), ModelWithCorners.boundary_prod,
    ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  ext z
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · rcases h with h | h
      · exact Or.inl (Or.inr ⟨mem_univ _, h⟩)
      · exact Or.inr ⟨mem_univ _, h⟩
    · exact Or.inl (Or.inl ⟨h, mem_univ _⟩)
  · rintro ((h | h) | h)
    · exact Or.inr ⟨h.1, mem_univ _⟩
    · exact Or.inl ⟨mem_univ _, Or.inl h.2⟩
    · exact Or.inl ⟨mem_univ _, Or.inr h.2⟩

omit [IsManifold (manifoldModel q) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem apply_top {Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)} (T : Move Θ)
    (w : M × ℝ) : (T.toHomeomorph (w, 1)).2 = 1 := by
  by_cases hw : w.1 ∈ (manifoldModel q).boundary M
  · have e : (w, (1 : unitInterval)) ∈ edge q M := Or.inl ⟨⟨hw, mem_univ _⟩, mem_univ _⟩
    rw [T.map_edge _ e]
  have n1 : (w, (1 : unitInterval)) ∉ edge q M := by
    rintro (h | h)
    · exact hw h.1.1
    · exact one_ne_zero h.2
  have b : (w, (1 : unitInterval)) ∈ Θ.boundary := by
    rw [boundary_total]
    exact Or.inr ⟨mem_univ _, rfl⟩
  have b' := (mem_boundary_homeomorph Θ T.toHomeomorph _).1 b
  rw [boundary_total] at b'
  rcases b' with h | h
  · refine absurd ?_ n1
    have := T.symm_edge h
    rw [T.toHomeomorph.symm_apply_apply] at this
    rw [this]
    exact mem_edge_shift _ h
  · exact h.2

def topMap {Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)} (T : Move Θ) :
    M × ℝ ≃ₜ M × ℝ where
  toFun w := (T.toHomeomorph (w, 1)).1
  invFun w := (T.toHomeomorph.symm (w, 1)).1
  left_inv w := by
    have e : ((T.toHomeomorph (w, 1)).1, (1 : unitInterval)) = T.toHomeomorph (w, 1) :=
      Prod.ext rfl (apply_top T w).symm
    change (T.toHomeomorph.symm ((T.toHomeomorph (w, 1)).1, 1)).1 = w
    rw [e, T.toHomeomorph.symm_apply_apply]
  right_inv w := by
    have e : ((T.toHomeomorph.symm (w, 1)).1, (1 : unitInterval)) = T.toHomeomorph.symm (w, 1) :=
      Prod.ext rfl (apply_top T.symm w).symm
    change (T.toHomeomorph ((T.toHomeomorph.symm (w, 1)).1, 1)).1 = w
    rw [e, T.toHomeomorph.apply_symm_apply]
  continuous_toFun := continuous_fst.comp
    (T.toHomeomorph.continuous.comp (continuous_id.prodMk continuous_const))
  continuous_invFun := continuous_fst.comp
    (T.toHomeomorph.symm.continuous.comp (continuous_id.prodMk continuous_const))

omit [IsManifold (manifoldModel q) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem apply_top_eq {Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)} (T : Move Θ)
    (w : M × ℝ) : T.toHomeomorph (w, 1) = (topMap T w, 1) :=
  Prod.ext rfl (apply_top T w)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem exists_bottomData (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (x : M × ℝ) :
    ∃ c ∈ Γ.total.atlas, ∃ d ∈ (stdLine q M).atlas, x ∈ d.source ∧
      ∀ w ∈ d.source, (w, (0 : unitInterval)) ∈ c.source ∧
        c (w, 0) = (d w, Collaring.atTime 0) := by
  obtain ⟨U, hEU, hU⟩ := hΓ
  set d0 := chartAt (ModelProd (ManifoldHalfSpace q) ℝ) x with hd0
  set z0 : (M × ℝ) × unitInterval := (x, 0) with hz0
  set e := chartAt (EuclideanHalfSpace 1) (0 : unitInterval) with he
  have e0 : (0 : unitInterval) ∈ e.source := mem_chart_source _ _
  have ev : e (0 : unitInterval) = Collaring.atTime 0 := by
    have h : e = IccLeftChart (0 : ℝ) 1 := by
      rw [he]
      exact ite_eq_left (show ((0 : unitInterval) : ℝ) < 1 by norm_num)
    rw [h, Collaring.atTime]
    refine Subtype.ext ?_
    ext i
    change ((0 : unitInterval) : ℝ) - 0 = max 0 0
    norm_num
  set c0 := (d0.prod e).restr (U : Set ((M × ℝ) × unitInterval)) with hc0
  have mstd : d0.prod e ∈ (stdTotal q M).atlas :=
    prod_mem_atlas _ _ (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas (0 : unitInterval))
  have c0mem : c0 ∈ Γ.total.atlas := mem_atlas_of_agree _ _ hU mstd
  have O : IsOpen {w : M × ℝ | (w, (0 : unitInterval)) ∈ U} :=
    U.isOpen.preimage (continuous_id.prodMk continuous_const)
  refine ⟨c0, c0mem, d0.restr {w | (w, 0) ∈ U},
    (stdLine q M).restr_mem_atlas (IsManifold.chart_mem_maximalAtlas x) O, ?_, fun w hw => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ O]
    exact ⟨mem_chart_source _ x, hEU (Or.inr ⟨mem_univ _, rfl⟩)⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ O] at hw
    refine ⟨?_, ?_⟩
    · rw [hc0, OpenPartialHomeomorph.restr_source' _ _ U.isOpen]
      exact ⟨⟨hw.1, e0⟩, hw.2⟩
    · exact Prod.ext rfl ev

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem cornerFree_concordance (hq : 0 < q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ) :
    letI := Γ.total.chartedSpace
    CornerFree (X := (M × ℝ) × unitInterval) hq (Homeomorph.refl ((M × ℝ) × unitInterval)) := by
  let _ := Γ.total.chartedSpace
  intro z hz e he hze ⟨h1, h2⟩
  have hb : z.1 ∈ (stdLine q M).boundary := by
    have e1 : (e z).1.1.1 (zeroIndex hq) = 0 := h1
    have e2' : (e z).2.1 0 = 0 := h2
    have f1 : (lineModel q) (e z).1 ∈ frontier (range (lineModel q)) := by
      rw [(lineModel q).isClosed_range.frontier_eq]
      refine ⟨mem_range_self _, fun h => ?_⟩
      have r : range (lineModel q) = range (manifoldModel q) ×ˢ univ := by
        have c : ⇑(lineModel q) = Prod.map (manifoldModel q) id := rfl
        rw [c, range_prodMap, range_id]
      rw [r, interior_prod_eq, interior_univ] at h
      have h' := (mem_interior_range_manifoldModel hq _).1 h.1
      change 0 < (e z).1.1.1 (zeroIndex hq) at h'
      rw [e1] at h'
      exact lt_irrefl _ h'
    have f2 : (𝓡∂ 1) (e z).2 ∈ frontier (range (𝓡∂ 1)) := by
      rw [(𝓡∂ 1).isClosed_range.frontier_eq]
      refine ⟨mem_range_self _, fun h => ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace, interior_halfSpace] at h
      have h' : (0 : ℝ) < (e z).2.1 0 := h
      rw [e2'] at h'
      exact lt_irrefl _ h'
    exact ((Γ.corners e he z hze).1 ⟨f1, f2⟩).1
  rw [boundary_stdLine] at hb
  have hz' : z.1.1 ∈ euclideanPart q M := hz
  exact (mem_euclideanPart_iff _).1 hz' hb.1

def shiftHalf (i : Fin q) (a : ℝ) : TopSpace q ≃ₜ TopSpace q :=
  Homeomorph.addRight ((Pi.single i a : Fin q → ℝ), (0 : ℝ))

def halfChart (hq : 0 < q) (a : ℝ) :
    OpenPartialHomeomorph (TopSpace q) (ModelProd (ManifoldHalfSpace q) ℝ) where
  toFun v := ((manifoldModel q).symm (shiftHalf (zeroIndex hq) a v).1, v.2)
  invFun y := (shiftHalf (zeroIndex hq) a).symm ((manifoldModel q) y.1, y.2)
  source := {v | 0 < v.1 (zeroIndex hq) + a}
  target := {y | 0 < y.1.1 (zeroIndex hq)}
  map_source' v hv := by
    have h : (manifoldModel q) ((manifoldModel q).symm (shiftHalf (zeroIndex hq) a v).1)
        = (shiftHalf (zeroIndex hq) a v).1 := by
      refine (manifoldModel q).right_inv ?_
      refine interior_subset (s := range (manifoldModel q))
        ((mem_interior_range_manifoldModel hq _).2 ?_)
      change 0 < v.1 (zeroIndex hq) + (Pi.single (zeroIndex hq) a : Fin q → ℝ) (zeroIndex hq)
      rw [Pi.single_eq_same]
      exact hv
    change 0 < ((manifoldModel q) ((manifoldModel q).symm
      (shiftHalf (zeroIndex hq) a v).1)) (zeroIndex hq)
    rw [h]
    change 0 < v.1 (zeroIndex hq) + (Pi.single (zeroIndex hq) a : Fin q → ℝ) (zeroIndex hq)
    rw [Pi.single_eq_same]
    exact hv
  map_target' y hy := by
    change 0 < ((manifoldModel q) y.1 - (Pi.single (zeroIndex hq) a : Fin q → ℝ)) (zeroIndex hq) + a
    rw [Pi.sub_apply, Pi.single_eq_same, sub_add_cancel]
    exact hy
  left_inv' v hv := by
    have h : (manifoldModel q) ((manifoldModel q).symm (shiftHalf (zeroIndex hq) a v).1)
        = (shiftHalf (zeroIndex hq) a v).1 := by
      refine (manifoldModel q).right_inv ?_
      refine interior_subset (s := range (manifoldModel q))
        ((mem_interior_range_manifoldModel hq _).2 ?_)
      change 0 < v.1 (zeroIndex hq) + (Pi.single (zeroIndex hq) a : Fin q → ℝ) (zeroIndex hq)
      rw [Pi.single_eq_same]
      exact hv
    change (shiftHalf (zeroIndex hq) a).symm (_, v.2) = v
    rw [h]
    have e : ((shiftHalf (zeroIndex hq) a v).1, v.2) = shiftHalf (zeroIndex hq) a v :=
      Prod.ext rfl (add_zero _).symm
    rw [e, Homeomorph.symm_apply_apply]
  right_inv' y _ := by
    have e : shiftHalf (zeroIndex hq) a ((shiftHalf (zeroIndex hq) a).symm
        ((manifoldModel q) y.1, y.2)) = ((manifoldModel q) y.1, y.2) :=
      Homeomorph.apply_symm_apply _ _
    refine Prod.ext ?_ ?_
    · change (manifoldModel q).symm (shiftHalf (zeroIndex hq) a
        ((shiftHalf (zeroIndex hq) a).symm ((manifoldModel q) y.1, y.2))).1 = y.1
      rw [e]
      exact (manifoldModel q).left_inv _
    · change ((shiftHalf (zeroIndex hq) a).symm ((manifoldModel q) y.1, y.2)).2 = y.2
      have := congrArg Prod.snd e
      change _ + (0 : ℝ) = y.2 at this
      rwa [add_zero] at this
  open_source := isOpen_lt continuous_const
    (((continuous_apply _).comp continuous_fst).add continuous_const)
  open_target := isOpen_lt continuous_const
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst))
  continuousOn_toFun := (((manifoldModel q).continuous_symm.comp
    (continuous_fst.comp (shiftHalf (zeroIndex hq) a).continuous)).prodMk
    continuous_snd).continuousOn
  continuousOn_invFun := ((shiftHalf (zeroIndex hq) a).symm.continuous.comp
    (((manifoldModel q).continuous.comp continuous_fst).prodMk continuous_snd)).continuousOn

theorem lineModel_halfChart (hq : 0 < q) (a : ℝ) {v : TopSpace q}
    (hv : v ∈ (halfChart hq a).source) :
    (lineModel q) (halfChart hq a v) = shiftHalf (zeroIndex hq) a v := by
  refine Prod.ext ?_ (add_zero _).symm
  refine (manifoldModel q).right_inv (interior_subset (s := range (manifoldModel q))
    ((mem_interior_range_manifoldModel hq _).2 ?_))
  change 0 < v.1 (zeroIndex hq) + (Pi.single (zeroIndex hq) a : Fin q → ℝ) (zeroIndex hq)
  rw [Pi.single_eq_same]
  exact hv

theorem contMDiffOn_halfChart (hq : 0 < q) (a : ℝ) :
    ContMDiffOn 𝓘(ℝ, TopSpace q) (lineModel q) ∞ (halfChart hq a) (halfChart hq a).source := by
  have sh : ContDiff ℝ ∞ (shiftHalf (zeroIndex hq) a) := contDiff_id.add contDiff_const
  have m : MapsTo (shiftHalf (zeroIndex hq) a) (halfChart hq a).source (range (lineModel q)) :=
    fun v hv => ⟨halfChart hq a v, lineModel_halfChart hq a hv⟩
  refine (((lineModel q).contMDiffOn_symm).comp sh.contMDiff.contMDiffOn m).congr
    fun v hv => ?_
  change halfChart hq a v = (lineModel q).symm (shiftHalf (zeroIndex hq) a v)
  rw [← lineModel_halfChart hq a hv, ModelWithCorners.left_inv]

theorem contMDiff_halfChart_symm (hq : 0 < q) (a : ℝ) :
    ContMDiff (lineModel q) 𝓘(ℝ, TopSpace q) ∞ (halfChart hq a).symm := by
  have sh : ContDiff ℝ ∞ (shiftHalf (zeroIndex hq) a).symm := by
    have e : ⇑(shiftHalf (zeroIndex hq) a).symm
        = fun v => v - ((Pi.single (zeroIndex hq) a : Fin q → ℝ), (0 : ℝ)) := by
      funext v
      exact (sub_eq_add_neg _ _).symm
    rw [e]
    exact contDiff_id.sub contDiff_const
  exact sh.contMDiff.comp ((lineModel q).contMDiff)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem exists_topData_interior (hq : 0 < q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ) (x : M × ℝ) (hx : x.1 ∈ euclideanPart q M) :
    ∃ c ∈ Γ.total.atlas, ∃ d ∈ σ.atlas, x ∈ d.source ∧
      ∀ w ∈ d.source, (w, (1 : unitInterval)) ∈ c.source ∧
        c (w, 1) = (d w, Collaring.atTime 0) := by
  let _ : ChartedSpace (TotalH q) ((M × ℝ) × unitInterval) := Γ.total.chartedSpace
  have : IsManifold (totalModel q) ∞ ((M × ℝ) × unitInterval) := Γ.total.isManifold
  have corner := cornerFree_concordance hq σ Γ
  obtain ⟨F, hF⟩ := exists_faceChart (X := (M × ℝ) × unitInterval) hq
    (Homeomorph.refl _) corner (x, 1) hx rfl
  set s : M × ℝ → (M × ℝ) × unitInterval := fun w => (w, 1) with hs
  have sc : Continuous s := continuous_id.prodMk continuous_const
  set g : M × ℝ → TopSpace q := fun w => (F.proj (s w)).1 with hg
  set O : Set (M × ℝ) := s ⁻¹' F.dom with hO
  have Oo : IsOpen O := F.isOpen_dom.preimage sc
  have xO : x ∈ O := hF
  have zero : ∀ w ∈ O, (F.proj (s w)).2 = 0 := fun w hw => (F.face _ hw).2.2.1 rfl
  have back : ∀ w ∈ O, F.inc (g w, 0) = s w := fun w hw => by
    have e : (g w, (0 : ℝ)) = F.proj (s w) := Prod.ext rfl (zero w hw).symm
    rw [e, F.inc_proj _ hw]
  have gO : ∀ w ∈ O, g w ∈ F.base := fun w hw => (F.mapsTo_proj hw).1
  have v0 : ∀ v ∈ F.base, (v, (0 : ℝ)) ∈ F.base ×ˢ Ico 0 F.height := fun v hv =>
    ⟨hv, le_rfl, F.height_pos⟩
  set gi : TopSpace q → M × ℝ := fun v => (F.inc (v, 0)).1 with hgi
  have top : ∀ v ∈ F.base, s (gi v) = F.inc (v, 0) := fun v hv => by
    have d := F.mapsTo_inc (v0 v hv)
    have h1 : (((F.inc (v, 0)).2 : ℝ)) = 1 :=
      (F.face _ d).2.2.2 (by rw [F.proj_inc _ (v0 v hv)])
    exact Prod.ext rfl (Subtype.ext h1).symm
  have giO : ∀ v ∈ F.base, gi v ∈ O := fun v hv => by
    change s (gi v) ∈ F.dom
    rw [top v hv]
    exact F.mapsTo_inc (v0 v hv)
  have ggi : ∀ v ∈ F.base, g (gi v) = v := fun v hv => by
    change (F.proj (s (gi v))).1 = v
    rw [top v hv, F.proj_inc _ (v0 v hv)]
  have gig : ∀ w ∈ O, gi (g w) = w := fun w hw => by
    change (F.inc (g w, 0)).1 = w
    rw [back w hw]
  have sσ : σ.Smooth Γ.total s := by
    let _ := σ.chartedSpace
    exact Γ.slice_one.1
  have gs : letI := σ.chartedSpace
      ContMDiffOn (lineModel q) 𝓘(ℝ, TopSpace q) ∞ g O := by
    let _ := σ.chartedSpace
    have a : ContMDiffOn (lineModel q) (totalModel q) ∞ s O := by
      have h : ContMDiff (lineModel q) (totalModel q) ∞ s := sσ
      exact h.contMDiffOn
    have b := F.smooth_proj.comp a fun w hw => hw
    exact (contMDiff_iff_contDiff.2 contDiff_fst).comp_contMDiffOn
      (show ContMDiffOn (lineModel q) 𝓘(ℝ, InSpace q) ∞ (F.proj ∘ s) O from b)
  have gd : ∀ w ∈ O, letI := σ.chartedSpace
      Injective (mfderiv (lineModel q) 𝓘(ℝ, TopSpace q) g w) ∧
        Surjective (mfderiv (lineModel q) 𝓘(ℝ, TopSpace q) g w) := by
    intro w hw
    have d1 : Injective (@mfderiv ℝ _ _ _ _ _ _ (lineModel q) (M × ℝ) _ σ.chartedSpace
        _ _ _ _ _ (totalModel q) ((M × ℝ) × unitInterval) _ Γ.total.chartedSpace s w) :=
      Γ.slice_one.2 w
    let _ := σ.chartedSpace
    have := σ.isManifold
    have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have inj : Injective (mfderiv (lineModel q) 𝓘(ℝ, TopSpace q) g w) := by
      set L : TopSpace q →L[ℝ] InSpace q := ContinuousLinearMap.inl ℝ (TopSpace q) ℝ with hL
      have hg : MDifferentiableAt (lineModel q) 𝓘(ℝ, TopSpace q) g w :=
        (gs.contMDiffAt (Oo.mem_nhds hw)).mdifferentiableAt n0
      have hf := (L.hasMFDerivAt (x := g w)).comp w hg.hasMFDerivAt
      have m : L (g w) ∈ F.base ×ˢ Ico 0 F.height := v0 _ (gO w hw)
      have incd := (F.smooth_inc.mdifferentiableOn n0 (L (g w)) m).hasMFDerivWithinAt
      have sub : O ⊆ (L ∘ g) ⁻¹' (F.base ×ˢ Ico 0 F.height) := fun y hy => v0 _ (gO y hy)
      have comp := incd.comp w (hf.hasMFDerivWithinAt (s := O)) sub
      have ev : s =ᶠ[𝓝 w] F.inc ∘ (L ∘ g) := by
        filter_upwards [Oo.mem_nhds hw] with y hy
        exact (back y hy).symm
      have ds := ((comp.hasMFDerivAt (Oo.mem_nhds hw)).congr_of_eventuallyEq ev).mfderiv
      intro u v huv
      refine d1 ?_
      rw [ds]
      exact congrArg (fun a => mfderivWithin 𝓘(ℝ, InSpace q) (totalModel q) F.inc
        (F.base ×ˢ Ico 0 F.height) (L (g w)) (L a)) huv
    exact ⟨inj, (LinearMap.injective_iff_surjective
      (f := (show TopSpace q →L[ℝ] TopSpace q from
        mfderiv (lineModel q) 𝓘(ℝ, TopSpace q) g w).toLinearMap)).mp inj⟩
  set i := zeroIndex hq with hi
  set a : ℝ := |(g x).1 i| + 1 with ha
  set P : OpenPartialHomeomorph (M × ℝ) (TopSpace q) :=
    { toFun := g
      invFun := gi
      source := O
      target := F.base
      map_source' := gO
      map_target' := giO
      left_inv' := gig
      right_inv' := ggi
      open_source := Oo
      open_target := F.isOpen_base
      continuousOn_toFun := by
        let _ := σ.chartedSpace
        exact gs.continuousOn
      continuousOn_invFun := continuous_fst.comp_continuousOn
        (F.smooth_inc.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn v0) }
    with hP
  have gis : letI := σ.chartedSpace
      ContMDiffOn 𝓘(ℝ, TopSpace q) (lineModel q) ∞ gi F.base := by
    let _ := σ.chartedSpace
    have := σ.isManifold
    exact contMDiffOn_of_rightInverse (I := lineModel q) (J := 𝓘(ℝ, TopSpace q)) Oo
      F.isOpen_base gs P.continuousOn_invFun giO ggi
      (fun v hv => (gd _ (giO v hv)).1) (fun v hv => (gd _ (giO v hv)).2)
  set d := P.trans (halfChart hq a) with hd
  have xd : x ∈ d.source := by
    refine ⟨xO, ?_⟩
    change 0 < (g x).1 i + a
    have := neg_abs_le ((g x).1 i)
    linarith
  have dmem : d ∈ σ.atlas := by
    refine σ.mem_atlas_of_contMDiffOn ?_ ?_
    · let _ := σ.chartedSpace
      have h := contMDiffOn_halfChart hq a
      exact h.comp (gs.mono fun y hy => hy.1) fun y hy => hy.2
    · let _ := σ.chartedSpace
      have h := (contMDiff_halfChart_symm hq a).contMDiffOn (s := (halfChart hq a).target)
      exact gis.comp (h.mono fun y hy => hy.1) fun y hy => hy.2
  set c : OpenPartialHomeomorph ((M × ℝ) × unitInterval) (TotalH q) :=
    { toFun := fun z => (halfChart hq a (F.proj z).1, Collaring.atTime (F.proj z).2)
      invFun := fun y => F.inc ((halfChart hq a).symm y.1, Collaring.time y.2)
      source := F.dom ∩ {z | (F.proj z).1 ∈ (halfChart hq a).source}
      target := {y | y.1 ∈ (halfChart hq a).target ∧ (halfChart hq a).symm y.1 ∈ F.base ∧
        Collaring.time y.2 < F.height}
      map_source' := fun z hz => by
        have m := F.mapsTo_proj hz.1
        refine ⟨(halfChart hq a).map_source hz.2, ?_, ?_⟩
        · change (halfChart hq a).symm (halfChart hq a (F.proj z).1) ∈ F.base
          rw [(halfChart hq a).left_inv hz.2]
          exact m.1
        · change Collaring.time (Collaring.atTime (F.proj z).2) < F.height
          rw [Collaring.time_atTime_of_nonneg m.2.1]
          exact m.2.2
      map_target' := fun y hy => by
        have m : ((halfChart hq a).symm y.1, Collaring.time y.2) ∈ F.base ×ˢ Ico 0 F.height :=
          ⟨hy.2.1, Collaring.time_nonneg _, hy.2.2⟩
        refine ⟨F.mapsTo_inc m, ?_⟩
        change (F.proj (F.inc _)).1 ∈ (halfChart hq a).source
        rw [F.proj_inc _ m]
        exact (halfChart hq a).map_target hy.1
      left_inv' := fun z hz => by
        have m := F.mapsTo_proj hz.1
        change F.inc ((halfChart hq a).symm (halfChart hq a (F.proj z).1),
          Collaring.time (Collaring.atTime (F.proj z).2)) = z
        rw [(halfChart hq a).left_inv hz.2, Collaring.time_atTime_of_nonneg m.2.1, Prod.mk.eta,
          F.inc_proj _ hz.1]
      right_inv' := fun y hy => by
        have m : ((halfChart hq a).symm y.1, Collaring.time y.2) ∈ F.base ×ˢ Ico 0 F.height :=
          ⟨hy.2.1, Collaring.time_nonneg _, hy.2.2⟩
        change (halfChart hq a (F.proj (F.inc _)).1,
          Collaring.atTime (F.proj (F.inc _)).2) = y
        rw [F.proj_inc _ m]
        exact Prod.ext ((halfChart hq a).right_inv hy.1) (Collaring.atTime_time _)
      open_source := by
        have h : ContinuousOn (fun z => (F.proj z).1) F.dom :=
          continuous_fst.comp_continuousOn F.smooth_proj.continuousOn
        exact h.isOpen_inter_preimage F.isOpen_dom (halfChart hq a).open_source
      open_target := by
        have h : IsOpen ((halfChart hq a).target ∩ (halfChart hq a).symm ⁻¹' F.base) :=
          (halfChart hq a).isOpen_inter_preimage_symm F.isOpen_base
        have h2 := (h.preimage (continuous_fst : Continuous fun y : TotalH q => y.1)).inter
          (isOpen_lt (Collaring.continuous_time.comp
            (continuous_snd : Continuous fun y : TotalH q => y.2))
            (continuous_const (y := F.height)))
        have e : {y : TotalH q | y.1 ∈ (halfChart hq a).target ∧
            (halfChart hq a).symm y.1 ∈ F.base ∧ Collaring.time y.2 < F.height}
            = (Prod.fst ⁻¹' ((halfChart hq a).target ∩ (halfChart hq a).symm ⁻¹' F.base))
              ∩ {y | (Collaring.time ∘ Prod.snd) y < F.height} := by
          ext y
          exact and_assoc.symm
        rw [e]
        exact h2
      continuousOn_toFun := by
        refine ContinuousOn.prodMk ?_ (Collaring.continuous_atTime.comp_continuousOn
          (continuous_snd.comp_continuousOn
            (F.smooth_proj.continuousOn.mono inter_subset_left)))
        exact (halfChart hq a).continuousOn.comp (continuous_fst.comp_continuousOn
          (F.smooth_proj.continuousOn.mono inter_subset_left)) fun z hz => hz.2
      continuousOn_invFun := by
        refine F.smooth_inc.continuousOn.comp (ContinuousOn.prodMk ?_
          (Collaring.continuous_time.comp continuous_snd).continuousOn)
          fun y hy => ⟨hy.2.1, Collaring.time_nonneg _, hy.2.2⟩
        exact (halfChart hq a).continuousOn_symm.comp continuous_fst.continuousOn
          fun y hy => hy.1 }
    with hc
  have cmem : c ∈ Γ.total.atlas := by
    refine Γ.total.mem_atlas_of_contMDiffOn ?_ ?_
    · have pf : ContMDiffOn (totalModel q) 𝓘(ℝ, TopSpace q) ∞ (fun z => (F.proj z).1) c.source :=
        (contMDiff_iff_contDiff.2 contDiff_fst).comp_contMDiffOn
          (F.smooth_proj.mono inter_subset_left)
      have ps : ContMDiffOn (totalModel q) 𝓘(ℝ, ℝ) ∞ (fun z => (F.proj z).2) c.source :=
        (contMDiff_iff_contDiff.2 contDiff_snd).comp_contMDiffOn
          (F.smooth_proj.mono inter_subset_left)
      have h := ContMDiffOn.prodMk ((contMDiffOn_halfChart hq a).comp pf fun z hz => hz.2)
        (Collaring.contMDiffOn_atTime.comp ps fun z hz => (F.mapsTo_proj hz.1).2.1)
      rw [chartedSpaceSelf_prod] at h
      exact h
    · have p1 : ContMDiff (totalModel q) 𝓘(ℝ, TopSpace q) ∞
          (fun y : TotalH q => (halfChart hq a).symm y.1) := by
        have h := (contMDiff_halfChart_symm hq a).comp
          (contMDiff_fst (I := lineModel q) (J := 𝓡∂ 1) (n := ∞)
            (M := ModelProd (ManifoldHalfSpace q) ℝ) (N := EuclideanHalfSpace 1))
        rw [chartedSpaceSelf_prod] at h
        exact h
      have p2 : ContMDiff (totalModel q) 𝓘(ℝ, ℝ) ∞ (fun y : TotalH q => Collaring.time y.2) := by
        have h := Collaring.contMDiff_time.comp
          (contMDiff_snd (I := lineModel q) (J := 𝓡∂ 1) (n := ∞)
            (M := ModelProd (ManifoldHalfSpace q) ℝ) (N := EuclideanHalfSpace 1))
        rw [chartedSpaceSelf_prod] at h
        exact h
      exact F.smooth_inc.comp (p1.prodMk_space p2).contMDiffOn
        fun y hy => ⟨hy.2.1, Collaring.time_nonneg _, hy.2.2⟩
  refine ⟨c, cmem, d, dmem, xd, fun w hw => ?_⟩
  have wO : w ∈ O := hw.1
  have ws : g w ∈ (halfChart hq a).source := hw.2
  refine ⟨⟨wO, ws⟩, ?_⟩
  change (halfChart hq a (g w), Collaring.atTime (F.proj (s w)).2) = (d w, Collaring.atTime 0)
  rw [zero w wO]
  rfl

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem exists_std_near (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (x : M × ℝ)
    (hx : x.1 ∈ (manifoldModel q).boundary M) :
    ∃ W : Opens (M × ℝ), x ∈ W ∧ σ.restrict W = (stdLine q M).restrict W := by
  obtain ⟨U, hEU, hU⟩ := hΓ
  have toStd : Γ.total.SmoothOn (stdTotal q M) id U := smoothOn_id_of_restrict_eq hU
  have ofStd : (stdTotal q M).SmoothOn Γ.total id U := smoothOn_id_of_restrict_eq hU.symm
  set s : M × ℝ → (M × ℝ) × unitInterval := fun w => (w, 1) with hs
  have sc : Continuous s := continuous_id.prodMk continuous_const
  set W : Opens (M × ℝ) := ⟨s ⁻¹' U, U.isOpen.preimage sc⟩ with hW
  have xW : x ∈ W := hEU (Or.inl ⟨⟨hx, mem_univ _⟩, mem_univ _⟩)
  have sσ : σ.Smooth Γ.total s := by
    let _ := σ.chartedSpace
    let _ := Γ.total.chartedSpace
    exact Γ.slice_one.1
  have fst' : (stdTotal q M).Smooth (stdLine q M) Prod.fst := smooth_fst _ _
  have a : σ.SmoothOn (stdLine q M) id W := by
    have m : MapsTo s W U := fun _ h => h
    have b : σ.SmoothOn (stdTotal q M) s W :=
      (smoothOn_comp_general toStd (sσ.smoothOn (W : Set (M × ℝ))) m).congr_fun fun _ _ => rfl
    exact smoothOn_comp_general (fst'.smoothOn univ) b (mapsTo_univ _ _)
  have sstd : (stdLine q M).Smooth (stdTotal q M) s :=
    Smooth.prodMk (stdLine q M).smooth_id_self
      ((stdLine q M).smooth_const_fun interval (1 : unitInterval))
  have k : (stdLine q M).SmoothOn Γ.total s (id '' (W : Set (M × ℝ))) := by
    rw [image_id]
    have m : MapsTo s W U := fun _ h => h
    exact (smoothOn_comp_general ofStd (sstd.smoothOn (W : Set (M × ℝ))) m).congr_fun
      fun _ _ => rfl
  have b : (stdLine q M).SmoothOn σ id W := by
    refine smoothOn_of_immersive_factor σ (stdLine q M) Γ.total W.isOpen W.isOpen a
      continuousOn_id (mapsTo_id _) (fun _ _ => rfl) Γ.slice_one.2 k (by rw [image_id]; exact W.isOpen) (fun _ _ => rfl)
  exact ⟨W, xW, restrict_eq_of_smoothOn_id a b⟩

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem exists_topData (hq : 0 < q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (x : M × ℝ) :
    ∃ c ∈ Γ.total.atlas, ∃ d ∈ σ.atlas, x ∈ d.source ∧
      ∀ w ∈ d.source, (w, (1 : unitInterval)) ∈ c.source ∧
        c (w, 1) = (d w, Collaring.atTime 0) := by
  by_cases hx : x.1 ∈ (manifoldModel q).boundary M
  swap
  · exact exists_topData_interior hq σ Γ x ((mem_euclideanPart_iff _).2 hx)
  obtain ⟨W, xW, hW⟩ := exists_std_near σ Γ hΓ x hx
  obtain ⟨U, hEU, hU⟩ := hΓ
  set d0 := chartAt (ModelProd (ManifoldHalfSpace q) ℝ) x with hd0
  set e := chartAt (EuclideanHalfSpace 1) (1 : unitInterval) with he
  have e1 : (1 : unitInterval) ∈ e.source := mem_chart_source _ _
  have ev : e (1 : unitInterval) = Collaring.atTime 0 := by
    have h : e = IccRightChart (0 : ℝ) 1 := by
      rw [he]
      exact ite_eq_right (show ¬ ((1 : unitInterval) : ℝ) < 1 by norm_num)
    rw [h, Collaring.atTime]
    refine Subtype.ext ?_
    ext i
    change 1 - ((1 : unitInterval) : ℝ) = max 0 0
    norm_num
  set c0 := (d0.prod e).restr (U : Set ((M × ℝ) × unitInterval)) with hc0
  have mstd : d0.prod e ∈ (stdTotal q M).atlas :=
    prod_mem_atlas _ _ (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas (1 : unitInterval))
  have c0mem : c0 ∈ Γ.total.atlas := mem_atlas_of_agree _ _ hU mstd
  have O : IsOpen {w : M × ℝ | (w, (1 : unitInterval)) ∈ U} :=
    U.isOpen.preimage (continuous_id.prodMk continuous_const)
  set d1 := d0.restr {w | (w, 1) ∈ U} with hd1
  have d1mem : d1 ∈ (stdLine q M).atlas :=
    (stdLine q M).restr_mem_atlas (IsManifold.chart_mem_maximalAtlas x) O
  have dmem : d1.restr W ∈ σ.atlas := mem_atlas_of_agree _ _ hW d1mem
  refine ⟨c0, c0mem, d1.restr W, dmem, ?_, fun w hw => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ W.isOpen, hd1,
      OpenPartialHomeomorph.restr_source' _ _ O]
    exact ⟨⟨mem_chart_source _ x, hEU (Or.inl ⟨⟨hx, mem_univ _⟩, mem_univ _⟩)⟩, xW⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ W.isOpen, hd1,
      OpenPartialHomeomorph.restr_source' _ _ O] at hw
    refine ⟨?_, ?_⟩
    · rw [hc0, OpenPartialHomeomorph.restr_source' _ _ U.isOpen]
      exact ⟨⟨hw.1.1, e1⟩, hw.1.2⟩
    · exact Prod.ext rfl ev

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem smooth_topMap (hq : 0 < q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (T : Move Γ.total) :
    σ.Smooth σ (topMap T) := by
  refine smooth_of_locally fun x => ?_
  obtain ⟨c, hc, d, hd, hx, h⟩ := exists_topData hq σ Γ hΓ (topMap T x)
  set s : M × ℝ → (M × ℝ) × unitInterval := fun w => (w, 1) with hs
  refine ⟨topMap T ⁻¹' d.source, d.open_source.preimage (topMap T).continuous, hx, ?_⟩
  have sσ : σ.Smooth Γ.total s := by
    let _ := σ.chartedSpace
    let _ := Γ.total.chartedSpace
    exact Γ.slice_one.1
  have cs := Γ.total.contMDiffOn_of_mem_atlas hc
  have ds := σ.contMDiffOn_symm_of_mem_atlas hd
  have Ts := T.smooth
  have key : ∀ w ∈ topMap T ⁻¹' d.source,
      T.toHomeomorph (s w) ∈ c.source ∧ c (T.toHomeomorph (s w))
        = (d (topMap T w), Collaring.atTime 0) := by
    intro w hw
    have e : T.toHomeomorph (s w) = (topMap T w, 1) := apply_top_eq T w
    rw [e]
    exact h _ hw
  let _ := σ.chartedSpace
  let _ := Γ.total.chartedSpace
  have a : ContMDiff (lineModel q) (totalModel q) ∞ (T.toHomeomorph ∘ s) := by
    have t : ContMDiff (totalModel q) (totalModel q) ∞ T.toHomeomorph := Ts
    have u : ContMDiff (lineModel q) (totalModel q) ∞ s := sσ
    exact t.comp u
  have b : ContMDiffOn (lineModel q) (totalModel q) ∞ (c ∘ (T.toHomeomorph ∘ s))
      (topMap T ⁻¹' d.source) := cs.comp a.contMDiffOn fun w hw => (key w hw).1
  have b' : ContMDiffOn (lineModel q) (lineModel q) ∞ (fun w => (c (T.toHomeomorph (s w))).1)
      (topMap T ⁻¹' d.source) := by
    have b0 := b
    rw [show (chartedSpaceSelf (TotalH q) : ChartedSpace (TotalH q) (TotalH q))
      = prodChartedSpace (ModelProd (ManifoldHalfSpace q) ℝ)
          (ModelProd (ManifoldHalfSpace q) ℝ) (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)
      from chartedSpaceSelf_prod.symm] at b0
    exact (contMDiff_fst (I := lineModel q) (J := 𝓡∂ 1) (n := ∞)
      (M := ModelProd (ManifoldHalfSpace q) ℝ) (N := EuclideanHalfSpace 1)).comp_contMDiffOn b0
  have m : MapsTo (fun w => (c (T.toHomeomorph (s w))).1) (topMap T ⁻¹' d.source) d.target := by
    intro w hw
    change (c (T.toHomeomorph (s w))).1 ∈ d.target
    rw [(key w hw).2]
    exact d.map_source hw
  have r := ds.comp b' m
  refine r.congr fun w hw => ?_
  change topMap T w = d.symm (c (T.toHomeomorph (s w))).1
  rw [(key w hw).2]
  exact (d.left_inv hw).symm

def Shift.ofMove {Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)} (T : Move Θ)
    (hT : ∀ z, z.1.2 + 1 < (T.toHomeomorph z).1.2 ∧ (T.toHomeomorph z).1.2 < z.1.2 + 7) :
    Shift ((M × ℝ) × unitInterval) where
  toHomeomorph := T.toHomeomorph
  height z := z.1.2
  continuous_height := continuous_snd.comp continuous_fst
  lower z := (hT z).1
  upper z := (hT z).2
  proper a b := by
    have e : (fun z : (M × ℝ) × unitInterval => z.1.2) ⁻¹' Icc a b
        = (univ ×ˢ Icc a b) ×ˢ univ := by
      ext z
      exact ⟨fun h => ⟨⟨mem_univ _, h⟩, mem_univ _⟩, fun h => h.1.2⟩
    rw [e]
    exact (isCompact_univ.prod isCompact_Icc).prod isCompact_univ

def Shift.line (f : M × ℝ ≃ₜ M × ℝ)
    (h : ∀ w, w.2 + 1 < (f w).2 ∧ (f w).2 < w.2 + 7) : Shift (M × ℝ) where
  toHomeomorph := f
  height w := w.2
  continuous_height := continuous_snd
  lower w := (h w).1
  upper w := (h w).2
  proper a b := by
    have e : (fun w : M × ℝ => w.2) ⁻¹' Icc a b = univ ×ˢ Icc a b := by
      ext w
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    rw [e]
    exact isCompact_univ.prod isCompact_Icc

theorem contMDiff_of_smooth_ofChartedSpace {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N P : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P] {f : N → P}
    (h : (ofChartedSpace I N).Smooth (ofChartedSpace J P) f) : ContMDiff I J ∞ f := by
  obtain ⟨hc, h2⟩ := (smoothOn_iff (ofChartedSpace I N) (ofChartedSpace J P) f univ
    isOpen_univ).1 (h.smoothOn univ)
  intro x
  have c1 := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x
  have c2 := IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) (f x)
  have m := h2 _ c1 _ c2
  have o : IsOpen ((chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source) :=
    (chartAt H x).open_source.inter
      ((chartAt H' (f x)).open_source.preimage (continuousOn_univ.1 hc))
  have k : ContMDiffOn I J ∞ f ((chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source) := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' c1 c2 inter_subset_left
      (fun y hy => hy.2)).2 (m.mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, mem_range_self (chartAt H x z)⟩
    rw [mem_preimage, OpenPartialHomeomorph.extend_coe, comp_apply, I.left_inv]
    refine ⟨(chartAt H x).map_source hz.1, ?_⟩
    rw [mem_preimage, (chartAt H x).left_inv hz.1]
    exact ⟨mem_univ _, hz.2⟩
  exact k.contMDiffAt (o.mem_nhds ⟨mem_chart_source _ x, mem_chart_source _ (f x)⟩)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem contDiff_shift [Nonempty M] (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (T : Move Γ.total) :
    ContDiff ℝ ∞ T.shift := by
  obtain ⟨U, hEU, hU⟩ := hΓ
  have toStd : Γ.total.SmoothOn (stdTotal q M) id U := smoothOn_id_of_restrict_eq hU
  have ofStd : (stdTotal q M).SmoothOn Γ.total id U := smoothOn_id_of_restrict_eq hU.symm
  set m0 : M := Classical.arbitrary M with hm0
  set p : ℝ → (M × ℝ) × unitInterval := fun t => ((m0, t), 0) with hp
  have pE : ∀ t, p t ∈ edge q M := fun t => Or.inr ⟨mem_univ _, rfl⟩
  have pc : ContMDiff 𝓘(ℝ, ℝ) (totalModel q) ∞ p :=
    (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
  have inU : ∀ t, T.toHomeomorph (p t) ∈ U := fun t => by
    rw [T.map_edge _ (pE t)]
    exact hEU (mem_edge_shift _ (pE t))
  set R : DiffStructure 𝓘(ℝ, ℝ) ℝ := ofChartedSpace _ _ with hR
  have a : R.Smooth (stdTotal q M) p := by
    rw [stdTotal_eq]
    exact smooth_ofChartedSpace pc
  have b : R.Smooth Γ.total p :=
    (Smooth.compOn ofStd U.isOpen a fun t => hEU (pE t)).congr_fun fun _ => rfl
  have c : R.Smooth Γ.total (T.toHomeomorph ∘ p) := T.smooth.comp b
  have d : R.Smooth (stdTotal q M) (T.toHomeomorph ∘ p) :=
    (Smooth.compOn toStd U.isOpen c inU).congr_fun fun _ => rfl
  have pr : (stdTotal q M).Smooth R fun z => z.1.2 := by
    rw [stdTotal_eq]
    exact smooth_ofChartedSpace (contMDiff_snd.comp contMDiff_fst)
  have e : R.Smooth R T.shift := (pr.comp d).congr_fun fun t => by
    change T.shift t = (T.toHomeomorph (p t)).1.2
    rw [T.map_edge _ (pE t)]
  exact contMDiff_iff_contDiff.1 (contMDiff_of_smooth_ofChartedSpace e)

theorem smoothOn_ofChartedSpace_general {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N P : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P] {f : N → P} {s : Set N}
    (h : ContMDiffOn I J ∞ f s) (hs : IsOpen s) :
    (ofChartedSpace I N).SmoothOn (ofChartedSpace J P) f s := by
  refine (smoothOn_iff _ _ _ _ hs).2 ⟨h.continuousOn, fun d hd d' hd' => ?_⟩
  refine ((contMDiffOn_iff_of_mem_maximalAtlas' (I := I) (I' := J) (n := ∞) hd hd'
    (s := d.source ∩ (s ∩ f ⁻¹' d'.source)) inter_subset_left (fun x hx => hx.2.2)).1
    (h.mono (inter_subset_right.trans inter_subset_left))).mono ?_
  rintro y ⟨⟨hy, hys⟩, ⟨w, rfl⟩⟩
  have hy : w ∈ d.target := by simpa only [mem_preimage, ModelWithCorners.left_inv] using hy
  have hys : d.symm w ∈ s ∩ f ⁻¹' d'.source := by
    simpa only [mem_preimage, ModelWithCorners.left_inv] using hys
  refine ⟨d.symm w, ⟨d.map_target hy, hys⟩, ?_⟩
  change I (d (d.symm w)) = I w
  rw [d.right_inv hy]

theorem contMDiffOn_of_smoothOn_charted {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N P : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace P] (τ : DiffStructure J P) {f : N → P} {s : Set N} (hs : IsOpen s)
    (h : (ofChartedSpace I N).SmoothOn τ f s) :
    letI := τ.chartedSpace; ContMDiffOn I J ∞ f s := by
  let _ := τ.chartedSpace
  have := τ.isManifold
  obtain ⟨hc, h2⟩ := (smoothOn_iff (ofChartedSpace I N) τ f s hs).1 h
  intro x hx
  obtain ⟨e', he', hxe'⟩ := τ.cover (f x)
  have c1 := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x
  have c2 := τ.mem_maximalAtlas_of_mem_atlas he'
  have o : IsOpen ((chartAt H x).source ∩ (s ∩ f ⁻¹' e'.source)) :=
    (chartAt H x).open_source.inter (hc.isOpen_inter_preimage hs e'.open_source)
  have k : ContMDiffOn I J ∞ f ((chartAt H x).source ∩ (s ∩ f ⁻¹' e'.source)) := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' c1 c2 inter_subset_left
      (fun y hy => hy.2.2)).2 ((h2 _ c1 e' he').mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, mem_range_self (chartAt H x z)⟩
    rw [mem_preimage, OpenPartialHomeomorph.extend_coe, comp_apply, I.left_inv]
    refine ⟨(chartAt H x).map_source hz.1, ?_⟩
    rw [mem_preimage, (chartAt H x).left_inv hz.1]
    exact hz.2
  exact (k.contMDiffAt (o.mem_nhds ⟨mem_chart_source _ x, hx, hxe'⟩)).contMDiffWithinAt

theorem smoothOn_charted_of_contMDiffOn {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N P : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace P] (τ : DiffStructure J P) {f : N → P} {s : Set N} (hs : IsOpen s)
    (h : letI := τ.chartedSpace; ContMDiffOn I J ∞ f s) :
    (ofChartedSpace I N).SmoothOn τ f s := by
  refine (smoothOn_iff (ofChartedSpace I N) τ f s hs).2 ?_
  let _ := τ.chartedSpace
  have := τ.isManifold
  refine ⟨h.continuousOn, fun d hd d' hd' => ?_⟩
  refine ((contMDiffOn_iff_of_mem_maximalAtlas' (I := I) (I' := J) (n := ∞) hd
    (τ.mem_maximalAtlas_of_mem_atlas hd')
    (s := d.source ∩ (s ∩ f ⁻¹' d'.source)) inter_subset_left (fun x hx => hx.2.2)).1
    (h.mono (inter_subset_right.trans inter_subset_left))).mono ?_
  rintro y ⟨⟨hy, hys⟩, ⟨w, rfl⟩⟩
  have hy : w ∈ d.target := by simpa only [mem_preimage, ModelWithCorners.left_inv] using hy
  have hys : d.symm w ∈ s ∩ f ⁻¹' d'.source := by
    simpa only [mem_preimage, ModelWithCorners.left_inv] using hys
  refine ⟨d.symm w, ⟨d.map_target hy, hys⟩, ?_⟩
  change I (d (d.symm w)) = I w
  rw [d.right_inv hy]

theorem contMDiffOn_of_smoothOn_charted_target {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N P : Type*} [TopologicalSpace N] [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold J ∞ P] (σ : DiffStructure I N) {f : N → P} {s : Set N} (hs : IsOpen s)
    (h : σ.SmoothOn (ofChartedSpace J P) f s) :
    letI := σ.chartedSpace; ContMDiffOn I J ∞ f s := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  obtain ⟨hc, h2⟩ := (smoothOn_iff σ (ofChartedSpace J P) f s hs).1 h
  intro x hx
  obtain ⟨e, he, hxe⟩ := σ.cover x
  have c1 := σ.mem_maximalAtlas_of_mem_atlas he
  have c2 := IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) (f x)
  have o : IsOpen (e.source ∩ (s ∩ f ⁻¹' (chartAt H' (f x)).source)) :=
    e.open_source.inter (hc.isOpen_inter_preimage hs (chartAt H' (f x)).open_source)
  have k : ContMDiffOn I J ∞ f (e.source ∩ (s ∩ f ⁻¹' (chartAt H' (f x)).source)) := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' c1 c2 inter_subset_left
      (fun y hy => hy.2.2)).2 ((h2 e he _ c2).mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, mem_range_self (e z)⟩
    rw [mem_preimage, OpenPartialHomeomorph.extend_coe, comp_apply, I.left_inv]
    refine ⟨e.map_source hz.1, ?_⟩
    rw [mem_preimage, e.left_inv hz.1]
    exact hz.2
  exact (k.contMDiffAt (o.mem_nhds ⟨hxe, hx, mem_chart_source _ (f x)⟩)).contMDiffWithinAt

theorem smoothOn_charted_of_contMDiffOn_model {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N P : Type*} [TopologicalSpace N] [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold J ∞ P] (σ : DiffStructure I N) (f : N → P) {s : Set N} (hs : IsOpen s)
    (h : letI := σ.chartedSpace; ContMDiffOn I J ∞ f s) :
    σ.SmoothOn (ofChartedSpace J P) f s := by
  refine (smoothOn_iff σ (ofChartedSpace J P) f s hs).2 ?_
  let _ := σ.chartedSpace
  have := σ.isManifold
  refine ⟨h.continuousOn, fun d hd d' hd' => ?_⟩
  refine ((contMDiffOn_iff_of_mem_maximalAtlas' (I := I) (I' := J) (n := ∞)
    (σ.mem_maximalAtlas_of_mem_atlas hd) hd'
    (s := d.source ∩ (s ∩ f ⁻¹' d'.source)) inter_subset_left (fun x hx => hx.2.2)).1
    (h.mono (inter_subset_right.trans inter_subset_left))).mono ?_
  rintro y ⟨⟨hy, hys⟩, ⟨w, rfl⟩⟩
  have hy : w ∈ d.target := by simpa only [mem_preimage, ModelWithCorners.left_inv] using hy
  have hys : d.symm w ∈ s ∩ f ⁻¹' d'.source := by
    simpa only [mem_preimage, ModelWithCorners.left_inv] using hys
  refine ⟨d.symm w, ⟨d.map_target hy, hys⟩, ?_⟩
  change I (d (d.symm w)) = I w
  rw [d.right_inv hy]

theorem contMDiffOn_of_smoothOn_ofChartedSpace {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N P : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P] {f : N → P} {s : Set N}
    (hs : IsOpen s) (h : (ofChartedSpace I N).SmoothOn (ofChartedSpace J P) f s) :
    ContMDiffOn I J ∞ f s := by
  obtain ⟨hc, h2⟩ := (smoothOn_iff (ofChartedSpace I N) (ofChartedSpace J P) f s hs).1 h
  intro x hx
  have c1 := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x
  have c2 := IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) (f x)
  have o : IsOpen ((chartAt H x).source ∩ (s ∩ f ⁻¹' (chartAt H' (f x)).source)) :=
    (chartAt H x).open_source.inter (hc.isOpen_inter_preimage hs (chartAt H' (f x)).open_source)
  have k : ContMDiffOn I J ∞ f ((chartAt H x).source ∩ (s ∩ f ⁻¹' (chartAt H' (f x)).source)) := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' c1 c2 inter_subset_left
      (fun y hy => hy.2.2)).2 ((h2 _ c1 _ c2).mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, mem_range_self (chartAt H x z)⟩
    rw [mem_preimage, OpenPartialHomeomorph.extend_coe, comp_apply, I.left_inv]
    refine ⟨(chartAt H x).map_source hz.1, ?_⟩
    rw [mem_preimage, (chartAt H x).left_inv hz.1]
    exact hz.2
  exact (k.contMDiffAt (o.mem_nhds ⟨mem_chart_source _ x, hx,
    mem_chart_source _ (f x)⟩)).contMDiffWithinAt

theorem quotient_mem_boundary {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
    (S : Shift Z) [ChartedSpace H' S.Space] (φ : ModelEquiv I J) (z : Z) :
    S.proj z ∈ J.boundary S.Space ↔ z ∈ I.boundary Z := by
  set e := (S.localSection z).symm.trans ((chartAt H z).transHomeomorph φ.base) with he
  have l : (S.localSection z).symm (S.proj z) = z := S.localSection_symm_proj (S.mem_window z)
  have hx : S.proj z ∈ e.source := by
    refine ⟨⟨z, S.mem_window z, rfl⟩, ?_⟩
    change (S.localSection z).symm (S.proj z) ∈ (chartAt H z).source
    rw [l]
    exact mem_chart_source H z
  have v : e (S.proj z) = φ.base (chartAt H z z) := by
    change φ.base (chartAt H z ((S.localSection z).symm (S.proj z))) = _
    rw [l]
  rw [mem_boundary_iff_of_chart (I := J) hx,
    mem_boundary_iff_of_chart (I := I) (mem_chart_source H z), v]
  exact frontier_modelEquiv φ _

theorem pow_equivariant {N Z : Type*} [TopologicalSpace N] [TopologicalSpace Z] (SN : Shift N)
    (SZ : Shift Z) {s : N → Z} (h : ∀ w, SZ.toHomeomorph (s w) = s (SN.toHomeomorph w))
    (n : ℤ) (w : N) : SZ.pow n (s w) = s (SN.pow n w) := by
  have inv : ∀ w, SZ.toHomeomorph.symm (s w) = s (SN.toHomeomorph.symm w) := fun w => by
    refine SZ.toHomeomorph.injective ?_
    rw [SZ.toHomeomorph.apply_symm_apply, h, SN.toHomeomorph.apply_symm_apply]
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [add_comm, Shift.pow_add_apply, Shift.pow_add_apply, ih, Shift.pow_one_apply,
      Shift.pow_one_apply, h]
  | pred n ih =>
    rw [sub_eq_neg_add, Shift.pow_add_apply, Shift.pow_add_apply, ih, Shift.pow_neg_one_apply,
      Shift.pow_neg_one_apply, inv]

@[implicit_reducible]
def Shift.action {Z : Type*} [TopologicalSpace Z] (S : Shift Z) :
    MulAction (Multiplicative ℤ) Z where
  smul n z := S.pow n.toAdd z
  one_smul _ := rfl
  mul_smul a b z := S.pow_add_apply a.toAdd b.toAdd z

theorem Shift.isQuotientCoveringMap {Z : Type*} [TopologicalSpace Z] (S : Shift Z) :
    letI := S.action
    IsQuotientCoveringMap S.proj (Multiplicative ℤ) := by
  let _ := S.action
  refine
    { toIsQuotientMap := S.isQuotientMap_proj
      continuous_const_smul := fun g => S.continuous_pow g.toAdd
      apply_eq_iff_mem_orbit := fun {a b} => ?_
      disjoint := fun z => ?_ }
  · rw [eq_comm, S.proj_eq_iff]
    constructor
    · rintro ⟨n, h⟩
      exact ⟨Multiplicative.ofAdd n, h⟩
    · rintro ⟨g, h⟩
      exact ⟨g.toAdd, h⟩
  · refine ⟨S.window z, (S.isOpen_window z).mem_nhds (S.mem_window z), fun g ⟨y, hy⟩ => ?_⟩
    obtain ⟨⟨x, hx, rfl⟩, hy⟩ := hy
    have : g.toAdd = 0 := by
      refine S.eq_zero_of_height_lt (z := x) ?_
      have hy : S.pow g.toAdd x ∈ S.window z := hy
      exact abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    exact this

theorem nonempty_mulEquiv_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (x : X)
    (y : Y) : Nonempty (FundamentalGroup (X × Y) (x, y) ≃*
      FundamentalGroup X x × FundamentalGroup Y y) := by
  refine ⟨MulEquiv.ofBijective
    ((FundamentalGroup.map (ContinuousMap.fst : C(X × Y, X)) (x, y)).prod
      (FundamentalGroup.map (ContinuousMap.snd : C(X × Y, Y)) (x, y))) ⟨?_, ?_⟩⟩
  · intro a b h
    have h1 : Path.Homotopic.projLeft a.toPath = Path.Homotopic.projLeft b.toPath :=
      congrArg (fun p => p.1.toPath) h
    have h2 : Path.Homotopic.projRight a.toPath = Path.Homotopic.projRight b.toPath :=
      congrArg (fun p => p.2.toPath) h
    have e : a.toPath = b.toPath := by
      rw [← Path.Homotopic.prod_projLeft_projRight a.toPath,
        ← Path.Homotopic.prod_projLeft_projRight b.toPath, h1, h2]
    exact congrArg FundamentalGroup.fromPath e
  · rintro ⟨a, b⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.prod a.toPath b.toPath), Prod.ext ?_ ?_⟩
    · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.projLeft_prod a.toPath b.toPath)
    · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.projRight_prod a.toPath b.toPath)

theorem subsingleton_whiteheadGroup {G : Type} [Group G] {r : ℕ}
    (e : Multiplicative (Fin r → ℤ) ≃* G) : Subsingleton (WhiteheadGroup G) := by
  let _ : CommGroup G :=
    { ‹Group G› with
      mul_comm := fun a b => by
        have h := congrArg e (mul_comm (e.symm a) (e.symm b))
        simpa only [map_mul, MulEquiv.apply_symm_apply] using h }
  refine ⟨fun a b => ?_⟩
  rw [WhiteheadGroup.eq_zero_of_mulEquiv e (WhiteheadGroup.freeAbelian_eq_zero r) a,
    WhiteheadGroup.eq_zero_of_mulEquiv e (WhiteheadGroup.freeAbelian_eq_zero r) b]

theorem exists_edge_fixing [ConnectedSpace M] (hq : 4 ≤ q)
    (hπ : ∀ x : M, ∃ r : ℕ, Nonempty (FundamentalGroup M x ≃* Multiplicative (Fin r → ℤ)))
    (σ : DiffStructure (lineModel q) (M × ℝ)) (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) :
    ∃ f : (M × ℝ) × unitInterval ≃ₜ (M × ℝ) × unitInterval,
      (stdTotal q M).Smooth Γ.total f ∧ Γ.total.Smooth (stdTotal q M) f.symm ∧
      ∀ z ∈ edge q M, f z = z := by
  have q0 : 0 < q := by omega
  obtain ⟨T, hT⟩ := exists_translation (M := M) hq σ Γ hΓ
  set φ := T.shift with hφ
  set m0 : M := Classical.arbitrary M with hm0
  have φb : ∀ t, t + 1 < φ t ∧ φ t < t + 7 := by
    intro t
    have e : (((m0, t), 0) : (M × ℝ) × unitInterval) ∈ edge q M := Or.inr ⟨mem_univ _, rfl⟩
    have := hT ((m0, t), 0)
    rwa [T.map_edge _ e] at this
  set f0 : M × ℝ ≃ₜ M × ℝ := (Homeomorph.refl M).prodCongr φ with hf0
  set f1 : M × ℝ ≃ₜ M × ℝ := topMap T with hf1
  set S : Shift ((M × ℝ) × unitInterval) := Shift.ofMove T hT with hS
  set S0 : Shift (M × ℝ) := Shift.line f0 (fun w => φb w.2) with hS0
  have h1b : ∀ w : M × ℝ, w.2 + 1 < (f1 w).2 ∧ (f1 w).2 < w.2 + 7 := fun w => hT (w, 1)
  set S1 : Shift (M × ℝ) := Shift.line f1 h1b with hS1
  have s0 : (stdLine q M).Smooth (stdLine q M) f0 := smooth_ofChartedSpace
    (contMDiff_id.prodMap (contDiff_shift σ Γ hΓ T).contMDiff)
  have s0' : (stdLine q M).Smooth (stdLine q M) f0.symm := smooth_ofChartedSpace
    (contMDiff_id.prodMap (contDiff_shift σ Γ hΓ T.symm).contMDiff)
  have s1 : σ.Smooth σ f1 := smooth_topMap q0 σ Γ hΓ T
  have s1' : σ.Smooth σ f1.symm := smooth_topMap q0 σ Γ hΓ T.symm
  have lv0 : ∀ w : M × ℝ, S.toHomeomorph (w, 0) = (S0.toHomeomorph w, 0) := fun w =>
    T.map_edge (w, 0) (Or.inr ⟨mem_univ _, rfl⟩)
  have lv1 : ∀ w : M × ℝ, S.toHomeomorph (w, 1) = (S1.toHomeomorph w, 1) := fun w =>
    apply_top_eq T w
  have side_eq : ∀ (w : M × ℝ), w.1 ∈ (manifoldModel q).boundary M → ∀ s : unitInterval,
      T.toHomeomorph (w, s) = (f0 w, s) := fun w hw s =>
    T.map_edge (w, s) (Or.inl ⟨⟨hw, mem_univ _⟩, mem_univ _⟩)
  have S0fst : ∀ (n : ℤ) (w : M × ℝ), (S0.pow n w).1 = w.1 := by
    intro n
    exact S0.pow_induction (P := fun g => ∀ w, (g w).1 = w.1) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun f g hf hg w => (hf (g w)).trans (hg w)) n
  have sidepow : ∀ (n : ℤ) (w : M × ℝ), w.1 ∈ (manifoldModel q).boundary M → ∀ s : unitInterval,
      S.pow n (w, s) = (S0.pow n w, s) := by
    intro n w hw s
    have key : ∀ v : {w : M × ℝ // w.1 ∈ (manifoldModel q).boundary M},
        S.toHomeomorph (v.1, s) = (S0.toHomeomorph v.1, s) := fun v => side_eq v.1 v.2 s
    have inv : ∀ v : M × ℝ, v.1 ∈ (manifoldModel q).boundary M →
        S.toHomeomorph.symm (v, s) = (S0.toHomeomorph.symm v, s) := by
      intro v hv
      refine S.toHomeomorph.injective ?_
      have hv' : (S0.toHomeomorph.symm v).1 ∈ (manifoldModel q).boundary M := hv
      rw [S.toHomeomorph.apply_symm_apply, key ⟨_, hv'⟩, S0.toHomeomorph.apply_symm_apply]
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      rw [add_comm, Shift.pow_add_apply, Shift.pow_add_apply, ih w hw, Shift.pow_one_apply,
        Shift.pow_one_apply, key ⟨_, (S0fst n w).symm ▸ hw⟩]
    | pred n ih =>
      rw [sub_eq_neg_add, Shift.pow_add_apply, Shift.pow_add_apply, ih w hw,
        Shift.pow_neg_one_apply, Shift.pow_neg_one_apply,
        inv _ ((S0fst (-(n : ℤ)) w).symm ▸ hw)]
  have S1pow : ∀ (n : ℤ) (w : M × ℝ), w.1 ∈ (manifoldModel q).boundary M →
      S1.pow n w = S0.pow n w := by
    intro n w hw
    have a := pow_equivariant S1 S (s := fun w => (w, (1 : unitInterval))) lv1 n w
    rw [sidepow n w hw] at a
    exact (congrArg Prod.fst a).symm
  set μ := lineEquiv q q0 with hμ
  set μ' := μ.prodRight (𝓡∂ 1) with hμ'
  set Y := S.smoothStructure Γ.total T.smooth T.smooth_symm with hY
  set V := S0.smoothStructure (stdLine q M) s0 s0' with hV
  set V' := S1.smoothStructure σ s1 s1' with hV'
  set Yc := Y.changeModel μ' with hYc
  set Vc := V.changeModel μ with hVc
  set V'c := V'.changeModel μ with hV'c
  let Vm : SmoothCobordism.CompactManifold.{0} (manifoldModel (q + 1)) :=
    { carrier := S0.Space
      hausdorff := S0.t2Space
      secondCountable := S0.secondCountable
      compact := S0.compactSpace
      charts := Vc.chartedSpace
      smooth := Vc.isManifold }
  let V'm : SmoothCobordism.CompactManifold.{0} (manifoldModel (q + 1)) :=
    { carrier := S1.Space
      hausdorff := S1.t2Space
      secondCountable := S1.secondCountable
      compact := S1.compactSpace
      charts := V'c.chartedSpace
      smooth := V'c.isManifold }
  let Ym : SmoothCobordism.CompactManifold.{0} (SmoothCobordism.cobordismModel (q + 1)) :=
    { carrier := S.Space
      hausdorff := S.t2Space
      secondCountable := S.secondCountable
      compact := S.compactSpace
      charts := Yc.chartedSpace
      smooth := Yc.isManifold }
  have : T2Space S.Space := S.t2Space
  have : T2Space S0.Space := S0.t2Space
  have : T2Space S1.Space := S1.t2Space
  have : CompactSpace S0.Space := S0.compactSpace
  let _ : ChartedSpace (ManifoldHalfSpace (q + 1)) S0.Space := Vc.chartedSpace
  have : IsManifold (manifoldModel (q + 1)) ∞ S0.Space := Vc.isManifold
  let _ : ChartedSpace (ManifoldHalfSpace (q + 1)) S1.Space := V'c.chartedSpace
  have : IsManifold (manifoldModel (q + 1)) ∞ S1.Space := V'c.isManifold
  let _ : ChartedSpace (ModelProd (ManifoldHalfSpace (q + 1)) (EuclideanHalfSpace 1)) S.Space :=
    Yc.chartedSpace
  have : IsManifold (SmoothCobordism.cobordismModel (q + 1)) ∞ S.Space := Yc.isManifold
  have mkwd : ∀ (ε : unitInterval) (R : Shift (M × ℝ))
      (_ : ∀ w, S.toHomeomorph (w, ε) = (R.toHomeomorph w, ε)) (a b : M × ℝ),
      R.setoid a b → S.proj (a, ε) = S.proj (b, ε) := by
    intro ε R h a b hab
    obtain ⟨n, hn⟩ := (show ∃ n : ℤ, R.pow n a = b from hab)
    refine (S.proj_eq_iff).2 ⟨n, ?_⟩
    rw [pow_equivariant R S (s := fun w => (w, ε)) h, hn]
  set ℓ : S0.Space → S.Space :=
    Quotient.lift (s := S0.setoid) (fun w => S.proj (w, 0)) (mkwd 0 S0 lv0) with hℓ
  set u : S1.Space → S.Space :=
    Quotient.lift (s := S1.setoid) (fun w => S.proj (w, 1)) (mkwd 1 S1 lv1) with hu
  have ℓc : Continuous ℓ := continuous_quot_lift _
    (S.continuous_proj.comp (continuous_id.prodMk continuous_const))
  have uc : Continuous u := continuous_quot_lift _
    (S.continuous_proj.comp (continuous_id.prodMk continuous_const))
  have level_inj : ∀ (ε ε' : unitInterval) (R : Shift (M × ℝ))
      (_ : ∀ w, S.toHomeomorph (w, ε) = (R.toHomeomorph w, ε)) (a b : M × ℝ),
      S.proj (a, ε) = S.proj (b, ε') → ε = ε' ∧ R.proj a = R.proj b := by
    intro ε ε' R h a b hab
    obtain ⟨n, hn⟩ := S.proj_eq_iff.1 hab
    rw [pow_equivariant R S (s := fun w => (w, ε)) h] at hn
    exact ⟨congrArg Prod.snd hn, R.proj_eq_iff.2 ⟨n, congrArg Prod.fst hn⟩⟩
  have ℓi : Injective ℓ := by
    intro a b h
    obtain ⟨a, rfl⟩ := S0.surjective_proj a
    obtain ⟨b, rfl⟩ := S0.surjective_proj b
    exact (level_inj 0 0 S0 lv0 a b h).2
  have ui : Injective u := by
    intro a b h
    obtain ⟨a, rfl⟩ := S1.surjective_proj a
    obtain ⟨b, rfl⟩ := S1.surjective_proj b
    exact (level_inj 1 1 S1 lv1 a b h).2
  have cm : ∀ {c : OpenPartialHomeomorph S.Space (TotalH q)}, c ∈ Y.atlas →
      c.transHomeomorph μ'.base ∈ Yc.atlas := fun h => ⟨_, h, rfl⟩
  have embed : ∀ (ε : unitInterval) (R : Shift (M × ℝ))
      (τ : DiffStructure (lineModel q) (M × ℝ))
      (hτ : τ.Smooth τ R.toHomeomorph) (hτ' : τ.Smooth τ R.toHomeomorph.symm)
      (_ : ∀ x : M × ℝ, ∃ c ∈ Γ.total.atlas, ∃ d ∈ τ.atlas, x ∈ d.source ∧
        ∀ w ∈ d.source, (w, ε) ∈ c.source ∧ c (w, ε) = (d w, Collaring.atTime 0))
      (t : R.Space → S.Space) (_ : ∀ w, t (R.proj w) = S.proj (w, ε)),
      letI := ((R.smoothStructure τ hτ hτ').changeModel μ).chartedSpace
      Manifold.IsImmersion (manifoldModel (q + 1)) (SmoothCobordism.cobordismModel (q + 1)) ∞
        t := by
    intro ε R τ hτ hτ' data t ht
    have tc : Continuous t := by
      refine R.isQuotientMap_proj.continuous_iff.2 ?_
      have e : t ∘ R.proj = fun w => S.proj (w, ε) := funext ht
      rw [e]
      exact S.continuous_proj.comp (continuous_id.prodMk continuous_const)
    have up := sliceData_quotient (I := lineModel q) R S τ Γ.total hτ hτ' T.smooth T.smooth_symm
      (s := fun w => (w, ε)) (continuous_id.prodMk continuous_const) ht data
    refine isImmersion_of_sliceData ((R.smoothStructure τ hτ hτ').changeModel μ) Yc tc fun y => ?_
    obtain ⟨c, hc, d, hd, hy, h⟩ := up y
    refine ⟨c.transHomeomorph μ'.base, cm hc, d.transHomeomorph μ.base, ⟨d, hd, rfl⟩, hy,
      fun w hw => ?_⟩
    have m := h w hw
    refine ⟨m.1, ?_⟩
    change μ'.base (c (t w)) = (μ.base (d w), Collaring.atTime 0)
    rw [m.2]
    rfl
  have ℓemb : Manifold.IsSmoothEmbedding (manifoldModel (q + 1))
      (SmoothCobordism.cobordismModel (q + 1)) ∞ ℓ :=
    ⟨embed 0 S0 (stdLine q M) s0 s0' (exists_bottomData σ Γ hΓ) ℓ (fun _ => rfl),
      (ℓc.isClosedEmbedding ℓi).isEmbedding⟩
  have uemb : Manifold.IsSmoothEmbedding (manifoldModel (q + 1))
      (SmoothCobordism.cobordismModel (q + 1)) ∞ u := by
    have : CompactSpace S1.Space := S1.compactSpace
    exact ⟨embed 1 S1 σ s1 s1' (exists_topData q0 σ Γ hΓ) u (fun _ => rfl),
      (uc.isClosedEmbedding ui).isEmbedding⟩
  obtain ⟨B, ⟨β⟩⟩ := WallSurgery.Normal.exists_boundaryManifold (k := q) Vm
  let _ : ChartedSpace (ModelProd (ManifoldHalfSpace q) ℝ) (M × ℝ) := inferInstance
  have bd0 : ∀ w : M × ℝ, S0.proj w ∈ (manifoldModel (q + 1)).boundary S0.Space ↔
      w.1 ∈ (manifoldModel q).boundary M := fun w => by
    rw [quotient_mem_boundary (I := lineModel q) S0 μ w,
      ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have bd1 : ∀ w : M × ℝ, S1.proj w ∈ (manifoldModel (q + 1)).boundary S1.Space ↔
      w.1 ∈ (manifoldModel q).boundary M := fun w => by
    rw [quotient_mem_boundary (I := lineModel q) S1 μ w,
      ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have lift : ∀ b : B.carrier, ∃ w : M × ℝ, S0.proj w = β b ∧
      w.1 ∈ (manifoldModel q).boundary M := by
    intro b
    obtain ⟨w, hw⟩ := S0.surjective_proj (β b)
    refine ⟨w, hw, (bd0 w).1 ?_⟩
    rw [hw]
    change β b ∈ (manifoldModel (q + 1)).boundary Vm.carrier
    rw [← β.range_eq]
    exact mem_range_self b
  choose w wβ wbd using lift
  have βc : Continuous (β : B.carrier → S0.Space) := β.isSmoothEmbedding.isEmbedding.continuous
  set ι : B.carrier → S1.Space := fun b => S1.proj (w b) with hι
  set sd : B.carrier × unitInterval → S.Space := fun p => S.proj (w p.1, p.2) with hsd
  have related : ∀ (b : B.carrier) (v : M × ℝ), S0.proj v = β b →
      v.1 ∈ (manifoldModel q).boundary M ∧ S1.proj v = ι b ∧
        ∀ s : unitInterval, S.proj (v, s) = sd (b, s) := by
    intro b v hv
    obtain ⟨n, hn⟩ := S0.proj_eq_iff.1 (hv.trans (wβ b).symm)
    have vbd : v.1 ∈ (manifoldModel q).boundary M := by
      have := wbd b
      rwa [← hn, S0fst] at this
    refine ⟨vbd, S1.proj_eq_iff.2 ⟨n, ?_⟩, fun s => S.proj_eq_iff.2 ⟨n, ?_⟩⟩
    · rw [S1pow n v vbd, hn]
    · rw [sidepow n v vbd, hn]
  have κmem : ∀ (w0 : M × ℝ), w0.1 ∈ (manifoldModel q).boundary M →
      ∃ W : Opens (M × ℝ), w0 ∈ W ∧ σ.restrict W = (stdLine q M).restrict W := fun w0 h =>
    exists_std_near σ Γ hΓ w0 h
  obtain ⟨U, hEU, hU⟩ := hΓ
  have toStd : Γ.total.SmoothOn (stdTotal q M) id U := smoothOn_id_of_restrict_eq hU
  have ofStd : (stdTotal q M).SmoothOn Γ.total id U := smoothOn_id_of_restrict_eq hU.symm
  have V_of : V.Smooth Vc id ∧ Vc.Smooth V id := smooth_id_changeModel V μ
  have V'_of : V'.Smooth V'c id ∧ V'c.Smooth V' id := smooth_id_changeModel V' μ
  have Y_of : Y.Smooth Yc id ∧ Yc.Smooth Y id := smooth_id_changeModel Y μ'
  have p0 : ContMDiff (lineModel q) (manifoldModel (q + 1)) ∞ S0.proj := by
    have h : (stdLine q M).Smooth Vc S0.proj :=
      V_of.1.comp (S0.smooth_proj (stdLine q M) s0 s0')
    exact contMDiffOn_univ.1 (contMDiffOn_of_smoothOn_charted Vc isOpen_univ (h.smoothOn univ))
  have l0 : ∀ v : M × ℝ, ContMDiffOn (manifoldModel (q + 1)) (lineModel q) ∞
      (S0.localSection v).symm (S0.localSection v).target := by
    intro v
    have h : Vc.SmoothOn (stdLine q M) (S0.localSection v).symm (S0.localSection v).target :=
      smoothOn_comp_general (S0.smoothOn_section (stdLine q M) s0 s0' v)
        (V_of.2.smoothOn (S0.localSection v).target) (mapsTo_id _)
    exact contMDiffOn_of_smoothOn_charted_target Vc (S0.localSection v).open_target h
  have P1 : ∀ w0 : M × ℝ, w0.1 ∈ (manifoldModel q).boundary M →
      ∃ P : PartialDiffeomorph (manifoldModel (q + 1)) (manifoldModel (q + 1))
        S0.Space S1.Space ∞, S0.proj w0 ∈ P.source ∧
        ∀ y ∈ P.source, ∃ v : M × ℝ, S0.proj v = y ∧ P y = S1.proj v := by
    intro w0 h0
    obtain ⟨W, wW, hW⟩ := κmem w0 h0
    have a : (stdLine q M).SmoothOn σ id W := smoothOn_id_of_restrict_eq hW.symm
    have a' : σ.SmoothOn (stdLine q M) id W := smoothOn_id_of_restrict_eq hW
    set O1 : Set S0.Space := S0.proj '' (S0.window w0 ∩ W) with hO1
    set O2 : Set S1.Space := S1.proj '' (S1.window w0 ∩ W) with hO2
    have O1o : IsOpen O1 := S0.isOpenMap_proj _ ((S0.isOpen_window w0).inter W.isOpen)
    have O2o : IsOpen O2 := S1.isOpenMap_proj _ ((S1.isOpen_window w0).inter W.isOpen)
    set e := (S0.localSection w0).symm.trans (S1.localSection w0) with he
    have l1 : ∀ v ∈ S0.window w0, (S0.localSection w0).symm (S0.proj v) = v := fun v hv =>
      S0.localSection_symm_proj hv
    have l2 : ∀ v ∈ S1.window w0, (S1.localSection w0).symm (S1.proj v) = v := fun v hv =>
      S1.localSection_symm_proj hv
    have f1 : ∀ v ∈ S0.window w0, e (S0.proj v) = S1.proj v := fun v hv => by
      change S1.proj ((S0.localSection w0).symm (S0.proj v)) = _
      rw [l1 v hv]
    have f2 : ∀ v ∈ S1.window w0, e.symm (S1.proj v) = S0.proj v := fun v hv => by
      change S0.proj ((S1.localSection w0).symm (S1.proj v)) = _
      rw [l2 v hv]
    have m1 : O1 ⊆ e.source := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
      change (S0.localSection w0).symm (S0.proj v) ∈ S1.window w0
      rw [l1 v hv.1]
      exact hv.1
    have m2 : O2 ⊆ e.target := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
      change (S1.localSection w0).symm (S1.proj v) ∈ S0.window w0
      rw [l2 v hv.1]
      exact hv.1
    have sm1 : Vc.SmoothOn V'c e O1 := by
      have t1 : Vc.SmoothOn (stdLine q M) (S0.localSection w0).symm O1 := by
        refine smoothOn_comp_general (S0.smoothOn_section (stdLine q M) s0 s0' w0)
          (V_of.2.smoothOn O1) ?_
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨v, hv.1, rfl⟩
      have t2 : Vc.SmoothOn σ (S0.localSection w0).symm O1 := by
        refine (smoothOn_comp_general a t1 ?_).congr_fun fun _ _ => rfl
        rintro _ ⟨v, hv, rfl⟩
        rw [l1 v hv.1]
        exact hv.2
      have t3 := V'_of.1.comp (S1.smooth_proj σ s1 s1')
      have r := smoothOn_comp_general (t3.smoothOn univ) t2 (mapsTo_univ _ _)
      exact r.congr_fun fun _ _ => rfl
    have sm2 : V'c.SmoothOn Vc e.symm O2 := by
      have t1 : V'c.SmoothOn σ (S1.localSection w0).symm O2 := by
        refine smoothOn_comp_general (S1.smoothOn_section σ s1 s1' w0) (V'_of.2.smoothOn O2) ?_
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨v, hv.1, rfl⟩
      have t2 : V'c.SmoothOn (stdLine q M) (S1.localSection w0).symm O2 := by
        refine (smoothOn_comp_general a' t1 ?_).congr_fun fun _ _ => rfl
        rintro _ ⟨v, hv, rfl⟩
        rw [l2 v hv.1]
        exact hv.2
      have t3 := V_of.1.comp (S0.smooth_proj (stdLine q M) s0 s0')
      have r := smoothOn_comp_general (t3.smoothOn univ) t2 (mapsTo_univ _ _)
      exact r.congr_fun fun _ _ => rfl
    have src : (e.restr O1).source = O1 := by
      rw [OpenPartialHomeomorph.restr_source' _ _ O1o]
      exact inter_eq_right.2 m1
    have tgt : (e.restr O1).target ⊆ O2 := by
      intro y hy
      have h1 := (e.restr O1).map_target hy
      rw [src] at h1
      obtain ⟨v, hv, h2⟩ := h1
      have h3 := (e.restr O1).right_inv hy
      change e ((e.restr O1).symm y) = y at h3
      rw [← h2, f1 v hv.1] at h3
      exact ⟨v, hv, h3⟩
    refine ⟨{ toPartialEquiv := (e.restr O1).toPartialEquiv
              open_source := (e.restr O1).open_source
              open_target := (e.restr O1).open_target
              contMDiffOn_toFun := ?_
              contMDiffOn_invFun := ?_ }, ?_, ?_⟩
    · change ContMDiffOn (manifoldModel (q + 1)) (manifoldModel (q + 1)) ∞ e (e.restr O1).source
      rw [src]
      exact sm1
    · change ContMDiffOn (manifoldModel (q + 1)) (manifoldModel (q + 1)) ∞ e.symm
        (e.restr O1).target
      have h : ContMDiffOn (manifoldModel (q + 1)) (manifoldModel (q + 1)) ∞ e.symm O2 := sm2
      exact h.mono tgt
    · change S0.proj w0 ∈ (e.restr O1).source
      rw [src]
      exact ⟨w0, ⟨S0.mem_window w0, wW⟩, rfl⟩
    · intro y hy
      change y ∈ (e.restr O1).source at hy
      rw [src] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨v, rfl, f1 v hv.1⟩
  have P1b : ∀ b : B.carrier, ∃ P : PartialDiffeomorph (manifoldModel (q + 1))
      (manifoldModel (q + 1)) S0.Space S1.Space ∞, (β b : S0.Space) ∈ P.source ∧
      ι =ᶠ[𝓝 b] P ∘ β := by
    intro b
    obtain ⟨P, hP, h⟩ := P1 (w b) (wbd b)
    have m : (β b : S0.Space) ∈ P.source := by rwa [← wβ b]
    refine ⟨P, m, ?_⟩
    filter_upwards [(P.open_source.preimage βc).mem_nhds m] with b' hb'
    obtain ⟨v, hv, e⟩ := h _ hb'
    change ι b' = P (β b')
    rw [e]
    exact (related b' v hv).2.1.symm
  have ιc : Continuous ι := by
    refine continuous_iff_continuousAt.2 fun b => ?_
    obtain ⟨P, hP, h⟩ := P1b b
    have c : ContinuousAt P (β b) :=
      P.contMDiffOn_toFun.continuousOn.continuousAt (P.open_source.mem_nhds hP)
    exact (c.comp βc.continuousAt).congr h.symm
  have ιi : Injective ι := by
    intro b b' h
    obtain ⟨n, hn⟩ := S1.proj_eq_iff.1 h
    rw [S1pow n (w b) (wbd b)] at hn
    have : S0.proj (w b) = S0.proj (w b') := S0.proj_eq_iff.2 ⟨n, hn⟩
    rw [wβ, wβ] at this
    exact β.isSmoothEmbedding.isEmbedding.injective this
  have ιemb : Manifold.IsSmoothEmbedding (SmoothCobordism.closedModel q)
      (manifoldModel (q + 1)) ∞ (ι : B.carrier → V'm.carrier) := by
    refine ⟨?_, (ιc.isClosedEmbedding ιi).isEmbedding⟩
    exact isImmersion_comp_local (N := Vm.carrier) (N' := V'm.carrier)
      β.isSmoothEmbedding.isImmersion P1b
  have ιrange : range ι = (manifoldModel (q + 1)).boundary V'm.carrier := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨b, rfl⟩
      exact (bd1 (w b)).2 (wbd b)
    · obtain ⟨v, rfl⟩ := S1.surjective_proj y
      have vbd := (bd1 v).1 hy
      have : S0.proj v ∈ range β := by
        rw [β.range_eq]
        exact (bd0 v).2 vbd
      obtain ⟨b, hb⟩ := this
      exact ⟨b, (related b v hb.symm).2.1.symm⟩
  have prodV : (Vc.prod interval) = ofChartedSpace (SmoothCobordism.cobordismModel (q + 1))
      (S0.Space × unitInterval) := by
    refine eq_of_forall_mem_common _ _ fun x => ?_
    refine ⟨(chartAt (ManifoldHalfSpace (q + 1)) x.1).prod
      (chartAt (EuclideanHalfSpace 1) x.2), ?_, ?_, ?_⟩
    · exact prod_mem_atlas _ _ (Vc.mem_atlas_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x.1)) (IsManifold.chart_mem_maximalAtlas x.2)
    · exact IsManifold.chart_mem_maximalAtlas x
    · exact ⟨mem_chart_source _ x.1, mem_chart_source _ x.2⟩
  have P2 : ∀ (w0 : M × ℝ), w0.1 ∈ (manifoldModel q).boundary M → ∀ s0 : unitInterval,
      ∃ P : PartialDiffeomorph (SmoothCobordism.cobordismModel (q + 1))
        (SmoothCobordism.cobordismModel (q + 1)) (S0.Space × unitInterval) S.Space ∞,
        (S0.proj w0, s0) ∈ P.source ∧
        ∀ y ∈ P.source, ∃ v : M × ℝ, S0.proj v = y.1 ∧ P y = S.proj (v, y.2) := by
    intro w0 h0 s0'
    set A : Set S0.Space := S0.proj '' S0.window w0 with hA
    have Ao : IsOpen A := S0.isOpenMap_proj _ (S0.isOpen_window w0)
    set F : S0.Space × unitInterval → (M × ℝ) × unitInterval :=
      fun p => ((S0.localSection w0).symm p.1, p.2) with hF
    have Fc : ContinuousOn F (A ×ˢ univ) :=
      ((S0.localSection w0).continuousOn_symm.comp continuousOn_fst fun p hp => hp.1).prodMk
        continuousOn_snd
    set O1 : Set (S0.Space × unitInterval) := (A ×ˢ univ) ∩ F ⁻¹' U with hO1
    have O1o : IsOpen O1 := Fc.isOpen_inter_preimage (Ao.prod isOpen_univ) U.isOpen
    set c0 : (M × ℝ) × unitInterval := (w0, s0') with hc0
    set e := ((S0.localSection w0).symm.prod (OpenPartialHomeomorph.refl unitInterval)).trans
      (S.localSection c0) with he
    have l1 : ∀ v ∈ S0.window w0, (S0.localSection w0).symm (S0.proj v) = v := fun v hv =>
      S0.localSection_symm_proj hv
    have win : ∀ (v : M × ℝ) (t : unitInterval), v ∈ S0.window w0 → (v, t) ∈ S.window c0 :=
      fun v t hv => hv
    have m1 : O1 ⊆ e.source := by
      rintro ⟨y, t⟩ ⟨⟨⟨v, hv, rfl⟩, -⟩, -⟩
      refine ⟨⟨⟨v, hv, rfl⟩, mem_univ _⟩, ?_⟩
      change ((S0.localSection w0).symm (S0.proj v), t) ∈ S.window c0
      rw [l1 v hv]
      exact hv
    have f1 : ∀ v ∈ S0.window w0, ∀ t : unitInterval, e (S0.proj v, t) = S.proj (v, t) :=
      fun v hv t => by
        change S.proj ((S0.localSection w0).symm (S0.proj v), t) = _
        rw [l1 v hv]
    set Z : Set S.Space := S.proj '' (S.window c0 ∩ U) with hZ
    have Zo : IsOpen Z := S.isOpenMap_proj _ ((S.isOpen_window c0).inter U.isOpen)
    have l2 : ∀ z ∈ S.window c0, (S.localSection c0).symm (S.proj z) = z := fun z hz =>
      S.localSection_symm_proj hz
    have f2 : ∀ z ∈ S.window c0, e.symm (S.proj z) = (S0.proj z.1, z.2) := fun z hz => by
      change (S0.proj ((S.localSection c0).symm (S.proj z)).1,
        ((S.localSection c0).symm (S.proj z)).2) = _
      rw [l2 z hz]
    have sm1 : (Vc.prod interval).SmoothOn Yc e O1 := by
      have t1 : (Vc.prod interval).SmoothOn (stdTotal q M) F O1 := by
        rw [prodV, stdTotal_eq]
        refine smoothOn_ofChartedSpace_general ?_ O1o
        have h : ContMDiffOn (SmoothCobordism.cobordismModel (q + 1)) (totalModel q) ∞ F
            (A ×ˢ univ) :=
          ((l0 w0).comp contMDiffOn_fst fun p hp => hp.1).prodMk contMDiffOn_snd
        exact h.mono inter_subset_left
      have m : MapsTo F O1 U := fun p hp => hp.2
      have t2 : (Vc.prod interval).SmoothOn Γ.total F O1 :=
        (smoothOn_comp_general ofStd t1 m).congr_fun fun _ _ => rfl
      have t3 := Y_of.1.comp (S.smooth_proj Γ.total T.smooth T.smooth_symm)
      have r := smoothOn_comp_general (t3.smoothOn univ) t2 (mapsTo_univ _ _)
      exact r.congr_fun fun _ _ => rfl
    have sm2 : Yc.SmoothOn (Vc.prod interval) e.symm Z := by
      have t1 : Yc.SmoothOn Γ.total (S.localSection c0).symm Z := by
        refine smoothOn_comp_general (S.smoothOn_section Γ.total T.smooth T.smooth_symm c0)
          (Y_of.2.smoothOn Z) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, hz.1, rfl⟩
      have t2 : Yc.SmoothOn (stdTotal q M) (S.localSection c0).symm Z := by
        refine (smoothOn_comp_general toStd t1 ?_).congr_fun fun _ _ => rfl
        rintro _ ⟨z, hz, rfl⟩
        rw [l2 z hz.1]
        exact hz.2
      rw [stdTotal_eq] at t2
      have t3 : ContMDiffOn (SmoothCobordism.cobordismModel (q + 1)) (totalModel q) ∞
          (S.localSection c0).symm Z := contMDiffOn_of_smoothOn_charted_target Yc Zo t2
      have t4 : ContMDiff (totalModel q) (SmoothCobordism.cobordismModel (q + 1)) ∞
          (Prod.map S0.proj (id : unitInterval → unitInterval)) := p0.prodMap contMDiff_id
      have t5 := t4.comp_contMDiffOn t3
      rw [prodV]
      exact smoothOn_charted_of_contMDiffOn_model _ _ Zo t5
    have src : (e.restr O1).source = O1 := by
      rw [OpenPartialHomeomorph.restr_source' _ _ O1o]
      exact inter_eq_right.2 m1
    have tgt : (e.restr O1).target ⊆ Z := by
      intro y hy
      have h1 := (e.restr O1).map_target hy
      rw [src] at h1
      have h3 := (e.restr O1).right_inv hy
      change e ((e.restr O1).symm y) = y at h3
      obtain ⟨⟨⟨v, hv, h2⟩, -⟩, hU'⟩ := h1
      set x := (e.restr O1).symm y with hx
      have h4 : F x = (v, x.2) := by
        change ((S0.localSection w0).symm x.1, x.2) = _
        rw [← h2, l1 v hv]
      have h5 : x = (S0.proj v, x.2) := Prod.ext h2.symm rfl
      rw [h5, f1 v hv] at h3
      refine ⟨(v, x.2), ⟨win v x.2 hv, ?_⟩, h3⟩
      rw [← h4]
      exact hU'
    have hp : (S0.proj w0, s0') ∈ O1 := by
      refine ⟨⟨⟨w0, S0.mem_window w0, rfl⟩, mem_univ _⟩, ?_⟩
      change ((S0.localSection w0).symm (S0.proj w0), s0') ∈ U
      rw [l1 w0 (S0.mem_window w0)]
      exact hEU (Or.inl ⟨⟨h0, mem_univ _⟩, mem_univ _⟩)
    refine ⟨{ toPartialEquiv := (e.restr O1).toPartialEquiv
              open_source := (e.restr O1).open_source
              open_target := (e.restr O1).open_target
              contMDiffOn_toFun := ?_
              contMDiffOn_invFun := ?_ }, ?_, ?_⟩
    · change ContMDiffOn (SmoothCobordism.cobordismModel (q + 1))
        (SmoothCobordism.cobordismModel (q + 1)) ∞ e (e.restr O1).source
      rw [src]
      rw [prodV] at sm1
      exact contMDiffOn_of_smoothOn_charted Yc O1o sm1
    · change ContMDiffOn (SmoothCobordism.cobordismModel (q + 1))
        (SmoothCobordism.cobordismModel (q + 1)) ∞ e.symm (e.restr O1).target
      rw [prodV] at sm2
      exact (contMDiffOn_of_smoothOn_charted_target Yc Zo sm2).mono tgt
    · change (S0.proj w0, s0') ∈ (e.restr O1).source
      rw [src]
      exact hp
    · rintro ⟨y, t⟩ hy
      change (y, t) ∈ (e.restr O1).source at hy
      rw [src] at hy
      obtain ⟨⟨⟨v, hv, rfl⟩, -⟩, -⟩ := hy
      exact ⟨v, rfl, f1 v hv t⟩
  have P2b : ∀ p : B.carrier × unitInterval, ∃ P : PartialDiffeomorph
      (SmoothCobordism.cobordismModel (q + 1)) (SmoothCobordism.cobordismModel (q + 1))
      (S0.Space × unitInterval) S.Space ∞,
      Prod.map (β : B.carrier → S0.Space) id p ∈ P.source ∧
        sd =ᶠ[𝓝 p] P ∘ Prod.map (β : B.carrier → S0.Space) id := by
    intro p
    obtain ⟨P, hP, h⟩ := P2 (w p.1) (wbd p.1) p.2
    have m : Prod.map (β : B.carrier → S0.Space) id p ∈ P.source := by
      change (β p.1, p.2) ∈ P.source
      rwa [← wβ p.1]
    refine ⟨P, m, ?_⟩
    have c : Continuous (Prod.map (β : B.carrier → S0.Space) (id : unitInterval → _)) :=
      βc.prodMap continuous_id
    filter_upwards [(P.open_source.preimage c).mem_nhds m] with x hx
    obtain ⟨v, hv, e⟩ := h _ hx
    change sd x = P (Prod.map (β : B.carrier → S0.Space) id x)
    rw [e]
    exact ((related x.1 v hv).2.2 x.2).symm
  have sdc : Continuous sd := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨P, hP, h⟩ := P2b p
    have c : ContinuousAt P (Prod.map (β : B.carrier → S0.Space) id p) :=
      P.contMDiffOn_toFun.continuousOn.continuousAt (P.open_source.mem_nhds hP)
    exact (c.comp (βc.prodMap continuous_id).continuousAt).congr h.symm
  have sdi : Injective sd := by
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    obtain ⟨n, hn⟩ := S.proj_eq_iff.1 h
    rw [sidepow n (w b) (wbd b)] at hn
    have h1 : S0.proj (w b) = S0.proj (w b') := S0.proj_eq_iff.2 ⟨n, congrArg Prod.fst hn⟩
    have h2 : t = t' := congrArg Prod.snd hn
    rw [wβ, wβ] at h1
    rw [β.isSmoothEmbedding.isEmbedding.injective h1, h2]
  have sdemb : Manifold.IsSmoothEmbedding ((SmoothCobordism.closedModel q).prod (𝓡∂ 1))
      (SmoothCobordism.cobordismModel (q + 1)) ∞
      (sd : B.carrier × unitInterval → Ym.carrier) := by
    refine ⟨?_, (sdc.isClosedEmbedding sdi).isEmbedding⟩
    have prd : Manifold.IsImmersion ((SmoothCobordism.closedModel q).prod (𝓡∂ 1))
        (SmoothCobordism.cobordismModel (q + 1)) ∞
        (Prod.map (β : B.carrier → Vm.carrier) (id : unitInterval → unitInterval)) :=
      β.isSmoothEmbedding.isImmersion.prodMap Manifold.IsImmersion.id
    exact isImmersion_comp_local (N' := Ym.carrier) prd P2b
  have corner : ∀ (v : M × ℝ), v.1 ∈ (manifoldModel q).boundary M → ∀ t : unitInterval,
      t ∈ ({⊥, ⊤} : Set unitInterval) →
      SmoothCobordism.IsCorner (n := q + 1) (W := Ym.carrier) (S.proj (v, t)) := by
    intro v hv t ht
    set x : S.Space := S.proj (v, t) with hx
    have h1 := chart_mem_atlas (ModelProd (ManifoldHalfSpace (q + 1)) (EuclideanHalfSpace 1)) x
    have h2 := mem_chart_source (ModelProd (ManifoldHalfSpace (q + 1)) (EuclideanHalfSpace 1)) x
    set c := chartAt (ModelProd (ManifoldHalfSpace (q + 1)) (EuclideanHalfSpace 1)) x with hc
    have h3 : c ∈ Yc.atlas := h1
    obtain ⟨e, he, ec⟩ := h3
    set e' := (S.localSection (v, t)).trans e with he'
    have e'mem : e' ∈ Γ.total.atlas := by
      refine Γ.total.maximal _ fun d hd => ?_
      have m := S.mem_atlas_smoothStructure Γ.total T.smooth T.smooth_symm (v, t) hd
      have h := Y.compatible e he _ m
      have r : e'.symm.trans d = e.symm.trans ((S.localSection (v, t)).symm.trans d) := by
        rw [he', OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.trans_assoc]
      rw [r]
      exact h
    have xe : x ∈ e.source := by
      rw [← ec] at h2
      exact h2
    have zs : (v, t) ∈ e'.source := ⟨S.mem_window (v, t), xe⟩
    have k := Γ.corners e' e'mem (v, t) zs
    have vb : v ∈ (stdLine q M).boundary := by
      rw [boundary_stdLine]
      exact ⟨hv, mem_univ _⟩
    have tb : t ∈ interval.boundary := by
      rw [boundary_eq (I := 𝓡∂ 1), boundary_Icc]
      exact ht
    have k' := k.2 ⟨vb, tb⟩
    have ev : c x = μ'.base (e x) := by
      rw [← ec]
      rfl
    change manifoldModel (q + 1) (c x).1 ∈ frontier (range (manifoldModel (q + 1))) ∧
      (𝓡∂ 1) (c x).2 ∈ frontier (range (𝓡∂ 1))
    rw [ev]
    exact ⟨(frontier_modelEquiv μ (e x).1).2 k'.1, k'.2⟩
  have bdY : (SmoothCobordism.cobordismModel (q + 1)).boundary Ym.carrier
      = range ℓ ∪ range sd ∪ range u := by
    have key : ∀ z : (M × ℝ) × unitInterval,
        S.proj z ∈ (SmoothCobordism.cobordismModel (q + 1)).boundary S.Space ↔
          z ∈ edge q M ∪ univ ×ˢ {1} := fun z => by
      rw [quotient_mem_boundary (I := totalModel q) S μ' z, ← boundary_total Γ.total,
        boundary_eq (I := totalModel q) Γ.total]
    ext y
    obtain ⟨z, rfl⟩ := S.surjective_proj y
    refine (key z).trans ⟨?_, ?_⟩
    · rintro ((h | h) | h)
      · have zb : z.1.1 ∈ (manifoldModel q).boundary M := h.1.1
        have : S0.proj z.1 ∈ range β := by
          rw [β.range_eq]
          exact (bd0 z.1).2 zb
        obtain ⟨b, hb⟩ := this
        exact Or.inl (Or.inr ⟨(b, z.2), ((related b z.1 hb.symm).2.2 z.2).symm⟩)
      · refine Or.inl (Or.inl ⟨S0.proj z.1, ?_⟩)
        change S.proj (z.1, 0) = S.proj z
        rw [show (z.1, (0 : unitInterval)) = z from Prod.ext rfl h.2.symm]
      · refine Or.inr ⟨S1.proj z.1, ?_⟩
        change S.proj (z.1, 1) = S.proj z
        rw [show (z.1, (1 : unitInterval)) = z from Prod.ext rfl h.2.symm]
    · intro h
      have back : ∀ z' : (M × ℝ) × unitInterval, S.proj z' = S.proj z →
          S.proj z' ∈ (SmoothCobordism.cobordismModel (q + 1)).boundary S.Space →
          z ∈ edge q M ∪ univ ×ˢ {1} := fun z' e h => (key z).1 (e ▸ h)
      rcases h with (⟨a, ha⟩ | ⟨p, hp⟩) | ⟨a, ha⟩
      · obtain ⟨v, rfl⟩ := S0.surjective_proj a
        exact back (v, 0) ha ((key _).2 (Or.inl (Or.inr ⟨mem_univ _, rfl⟩)))
      · exact back (w p.1, p.2) hp
          ((key _).2 (Or.inl (Or.inl ⟨⟨wbd p.1, mem_univ _⟩, mem_univ _⟩)))
      · obtain ⟨v, rfl⟩ := S1.surjective_proj a
        exact back (v, 1) ha ((key _).2 (Or.inr ⟨mem_univ _, rfl⟩))
  have ℓβ : ∀ b, sd (b, 0) = ℓ (β b) := fun b => by
    rw [← wβ b]
    rfl
  let β1 : SmoothCobordism.BoundaryParametrization B V'm :=
    { toFun := ι
      isSmoothEmbedding := ιemb
      range_eq := ιrange }
  let cob : SmoothCobordism.RelativeCobordism Vm V'm B :=
    { boundary₀ := β
      boundary₁ := β1
      total := Ym
      lower := ℓ
      upper := u
      side := sd
      lower_isSmoothEmbedding := ℓemb
      upper_isSmoothEmbedding := uemb
      side_isSmoothEmbedding := sdemb
      disjoint_lower_upper := by
        refine disjoint_left.2 ?_
        rintro _ ⟨a, rfl⟩ ⟨a', h⟩
        obtain ⟨a, rfl⟩ := S0.surjective_proj a
        obtain ⟨a', rfl⟩ := S1.surjective_proj a'
        exact one_ne_zero (level_inj 1 0 S1 lv1 a' a h).1
      side_zero := ℓβ
      side_one := fun _ => rfl
      eq_zero_of_side_mem_lower := by
        rintro ⟨b, t⟩ ⟨a, h⟩
        obtain ⟨a, rfl⟩ := S0.surjective_proj a
        obtain ⟨n, hn⟩ := S.proj_eq_iff.1 (h.symm : S.proj (w b, t) = S.proj (a, 0))
        rw [sidepow n (w b) (wbd b)] at hn
        exact congrArg Prod.snd hn
      eq_one_of_side_mem_upper := by
        rintro ⟨b, t⟩ ⟨a, h⟩
        obtain ⟨a, rfl⟩ := S1.surjective_proj a
        obtain ⟨n, hn⟩ := S.proj_eq_iff.1 (h.symm : S.proj (w b, t) = S.proj (a, 1))
        rw [sidepow n (w b) (wbd b)] at hn
        exact congrArg Prod.snd hn
      boundary_total := bdY
      isCorner_side_zero := fun b => corner (w b) (wbd b) 0 (Or.inl rfl)
      isCorner_side_one := fun b => corner (w b) (wbd b) 1 (Or.inr rfl) }
  obtain ⟨e0, he0⟩ := exists_homotopyEquiv_of_level S S0 0 (Or.inl rfl) lv0
  obtain ⟨e1, he1⟩ := exists_homotopyEquiv_of_level S S1 1 (Or.inr rfl) lv1
  have hcob : cob.IsHCobordism := by
    refine ⟨⟨e0, funext fun y => ?_⟩, ⟨e1, funext fun y => ?_⟩⟩
    · obtain ⟨v, rfl⟩ := S0.surjective_proj y
      exact he0 v
    · obtain ⟨v, rfl⟩ := S1.surjective_proj y
      exact he1 v
  have : ConnectedSpace S.Space := S.surjective_proj.connectedSpace S.continuous_proj
  have : ConnectedSpace cob.total.carrier := this
  have : PathConnectedSpace S.Space :=
    SmoothCobordism.RelativeCobordism.pathConnectedSpace_total (c := cob)
  set x0 : S.Space := S.proj ((m0, 0), 0) with hx0
  set Sφ : Shift ℝ :=
    { toHomeomorph := φ
      height := id
      continuous_height := continuous_id
      lower := fun t => (φb t).1
      upper := fun t => (φb t).2
      proper := fun _ _ => isCompact_Icc } with hSφ
  have S0pow : ∀ (n : ℤ) (m : M) (t : ℝ), S0.pow n (m, t) = (m, Sφ.pow n t) := fun n m t =>
    pow_equivariant Sφ S0 (s := fun t => (m, t)) (fun _ => rfl) n t
  have split : Nonempty (S0.Space ≃ₜ M × Sφ.Space) := by
    have w1 : ∀ a b : M × ℝ, S0.setoid a b → (a.1, Sφ.proj a.2) = (b.1, Sφ.proj b.2) := by
      rintro ⟨m, t⟩ b h
      obtain ⟨n, hn⟩ := (show ∃ n : ℤ, S0.pow n (m, t) = b from h)
      rw [S0pow] at hn
      rw [← hn]
      exact Prod.ext rfl (Sφ.proj_pow n t).symm
    have w2 : ∀ (m : M) (a b : ℝ), Sφ.setoid a b → S0.proj (m, a) = S0.proj (m, b) := by
      intro m a b h
      obtain ⟨n, hn⟩ := (show ∃ n : ℤ, Sφ.pow n a = b from h)
      exact S0.proj_eq_iff.2 ⟨n, by rw [S0pow, hn]⟩
    set f : S0.Space → M × Sφ.Space :=
      Quotient.lift (s := S0.setoid) (fun a => (a.1, Sφ.proj a.2)) w1 with hf
    set g : M × Sφ.Space → S0.Space := fun p =>
      Quotient.lift (s := Sφ.setoid) (fun t => S0.proj (p.1, t)) (w2 p.1) p.2 with hg
    have fc : Continuous f := continuous_quot_lift _
      (continuous_fst.prodMk (Sφ.continuous_proj.comp continuous_snd))
    have gc : Continuous g := by
      have qm : IsQuotientMap (Prod.map (id : M → M) Sφ.proj) :=
        (IsOpenQuotientMap.id.prodMap Sφ.isOpenQuotientMap_proj).isQuotientMap
      refine qm.continuous_iff.2 ?_
      change Continuous fun p : M × ℝ => S0.proj p
      exact S0.continuous_proj
    refine ⟨{ toFun := f, invFun := g, left_inv := fun y => ?_, right_inv := fun p => ?_,
              continuous_toFun := fc, continuous_invFun := gc }⟩
    · obtain ⟨a, rfl⟩ := S0.surjective_proj y
      rfl
    · obtain ⟨m, c⟩ := p
      obtain ⟨t, rfl⟩ := Sφ.surjective_proj c
      rfl
  obtain ⟨split⟩ := split
  have πC : ∀ c : Sφ.Space, Nonempty (FundamentalGroup Sφ.Space c ≃* Multiplicative ℤ) := by
    intro c
    obtain ⟨t, rfl⟩ := Sφ.surjective_proj c
    let _ := Sφ.action
    have h := Sφ.isQuotientCoveringMap
    exact ⟨(h.fundamentalGroupEquiv (x := Sφ.proj t) ⟨t, rfl⟩).trans
      MulOpposite.opMulEquiv.symm⟩
  have πY : ∀ y : S.Space, ∃ r : ℕ,
      Nonempty (Multiplicative (Fin r → ℤ) ≃* FundamentalGroup S.Space y) := by
    intro y
    set v0 := e0.symm.toFun y with hv0
    have a : FundamentalGroup S.Space y ≃* FundamentalGroup S0.Space v0 :=
      MulEquiv.ofBijective (FundamentalGroup.map e0.symm.toFun y)
        (SmoothCobordism.Slide.bijective_fundamentalGroup_map_of_homotopyEquiv e0.symm y)
    have b : FundamentalGroup S0.Space v0 ≃* FundamentalGroup (M × Sφ.Space) (split v0) :=
      MulEquiv.ofBijective (FundamentalGroup.map (split : C(S0.Space, M × Sφ.Space)) v0)
        (SmoothCobordism.Slide.bijective_fundamentalGroup_map_of_homotopyEquiv
          split.toHomotopyEquiv v0)
    obtain ⟨c⟩ := nonempty_mulEquiv_prod (split v0).1 (split v0).2
    obtain ⟨r, ⟨d⟩⟩ := hπ (split v0).1
    obtain ⟨d'⟩ := πC (split v0).2
    have f : Multiplicative (Fin (r + 1) → ℤ) ≃*
        Multiplicative (Fin r → ℤ) × Multiplicative ℤ :=
      (AddEquiv.toMultiplicative
        ((Fin.consLinearEquiv ℤ fun _ : Fin (r + 1) => ℤ).symm.toAddEquiv.trans
          AddEquiv.prodComm)).trans (MulEquiv.prodMultiplicative _ _)
    exact ⟨r + 1, ⟨f.trans ((d.symm.prodCongr d'.symm).trans
      (c.symm.trans (b.symm.trans a.symm)))⟩⟩
  obtain ⟨r, ⟨er⟩⟩ := πY x0
  have wh : Subsingleton (WhiteheadGroup (FundamentalGroup cob.total x0)) :=
    subsingleton_whiteheadGroup er
  obtain ⟨Φ, Φ0, Φs, -⟩ := SmoothCobordism.sCobordism (k := q) hq cob hcob x0 wh
  have cov : IsCoveringMap S.proj := by
    let _ := S.action
    exact S.isQuotientCoveringMap.isCoveringMap
  have cov0 : IsCoveringMap S0.proj := by
    let _ := S0.action
    exact S0.isQuotientCoveringMap.isCoveringMap
  have Φc : Continuous fun p : S0.Space × unitInterval => (Φ p : S.Space) := Φ.continuous
  have Φic : Continuous fun y : S.Space => (Φ.symm y : S0.Space × unitInterval) :=
    Φ.symm.continuous
  set Hm : C(unitInterval × (M × ℝ), S.Space) :=
    ⟨fun p => Φ (S0.proj p.2, p.1), Φc.comp ((S0.continuous_proj.comp continuous_snd).prodMk
      continuous_fst)⟩ with hHm
  set f00 : C(M × ℝ, (M × ℝ) × unitInterval) :=
    ⟨fun v => (v, 0), continuous_id.prodMk continuous_const⟩ with hf00
  have H0 : ∀ v, Hm (0, v) = S.proj (f00 v) := fun v => Φ0 _
  set L := cov.liftHomotopy Hm f00 H0 with hL
  set F : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval := fun z => L (z.2, z.1) with hF
  have Fp : ∀ z, S.proj (F z) = Φ (S0.proj z.1, z.2) := fun z =>
    congrFun (cov.liftHomotopy_lifts Hm f00 H0) (z.2, z.1)
  have F0 : ∀ v, F (v, 0) = (v, 0) := fun v => cov.liftHomotopy_zero Hm f00 H0 v
  have Fc : Continuous F := L.continuous.comp (continuous_snd.prodMk continuous_fst)
  set Km : C(unitInterval × (M × ℝ), S0.Space) :=
    ⟨fun p => (Φ.symm (S.proj (p.2, p.1) : S.Space)).1, continuous_fst.comp
      (Φic.comp (S.continuous_proj.comp (continuous_snd.prodMk continuous_fst)))⟩ with hKm
  set g00 : C(M × ℝ, M × ℝ) := ContinuousMap.id _ with hg00
  have ΦiL : ∀ v : M × ℝ, Φ.symm (S.proj (v, 0) : S.Space) = (S0.proj v, 0) := fun v => by
    have : (Φ (S0.proj v, 0) : S.Space) = S.proj (v, 0) := Φ0 _
    rw [← this]
    exact Φ.symm_apply_apply _
  have K0 : ∀ v, Km (0, v) = S0.proj (g00 v) := fun v => by
    change (Φ.symm (S.proj (v, 0) : S.Space)).1 = S0.proj v
    rw [ΦiL]
  set L' := cov0.liftHomotopy Km g00 K0 with hL'
  set G : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval :=
    fun z => (L' (z.2, z.1), (Φ.symm (S.proj z : S.Space)).2) with hG
  have Gp : ∀ z, S0.proj (G z).1 = (Φ.symm (S.proj z : S.Space)).1 := fun z =>
    congrFun (cov0.liftHomotopy_lifts Km g00 K0) (z.2, z.1)
  have G0 : ∀ v, G (v, 0) = (v, 0) := fun v => by
    refine Prod.ext (cov0.liftHomotopy_zero Km g00 K0 v) ?_
    change (Φ.symm (S.proj (v, 0) : S.Space)).2 = 0
    rw [ΦiL]
  have Gc : Continuous G := (L'.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk
    (continuous_snd.comp (Φic.comp S.continuous_proj))
  have FG : ∀ z, F (G z) = z := by
    have key : ∀ z, S.proj (F (G z)) = S.proj z := fun z => by
      rw [Fp, Gp]
      exact Φ.apply_symm_apply (S.proj z : S.Space)
    have : F ∘ G = id := cov.eq_of_comp_eq (Fc.comp Gc) continuous_id (funext key)
      ((m0, 0), 0) (by
        change F (G ((m0, 0), 0)) = ((m0, 0), 0)
        rw [G0, F0])
    exact congrFun this
  have GF : ∀ z, G (F z) = z := by
    have key : ∀ z, (Φ.symm (S.proj (F z) : S.Space)) = (S0.proj z.1, z.2) := fun z => by
      rw [Fp]
      exact Φ.symm_apply_apply _
    have a : (fun z => (G (F z)).1) = fun z => z.1 := by
      refine cov0.eq_of_comp_eq (continuous_fst.comp (Gc.comp Fc)) continuous_fst
        (funext fun z => ?_) ((m0, 0), 0) ?_
      · change S0.proj (G (F z)).1 = S0.proj z.1
        rw [Gp, key]
      · change (G (F ((m0, 0), 0))).1 = (m0, 0)
        rw [F0, G0]
    intro z
    refine Prod.ext (congrFun a z) ?_
    change (Φ.symm (S.proj (F z) : S.Space)).2 = z.2
    rw [key]
  have Fside : ∀ (v : M × ℝ), v.1 ∈ (manifoldModel q).boundary M → ∀ t, F (v, t) = (v, t) := by
    intro v hv t
    have : S0.proj v ∈ range β := by
      rw [β.range_eq]
      exact (bd0 v).2 hv
    obtain ⟨b, hb⟩ := this
    have key : (fun t => F (v, t)) = fun t => (v, t) := by
      refine cov.eq_of_comp_eq (Fc.comp (continuous_const.prodMk continuous_id))
        (continuous_const.prodMk continuous_id) (funext fun t => ?_) 0 (F0 v)
      change S.proj (F (v, t)) = S.proj (v, t)
      rw [Fp]
      change (Φ (S0.proj v, t) : S.Space) = S.proj (v, t)
      have s := Φs b t
      rw [← hb]
      exact s.trans ((related b v hb.symm).2.2 t).symm
    exact congrFun key t
  have Fsm : (stdTotal q M).Smooth Γ.total F := by
    refine smooth_of_locally fun z => ?_
    set y := F z with hy
    refine ⟨F ⁻¹' S.window y, (S.isOpen_window y).preimage Fc, S.mem_window y, ?_⟩
    have o : IsOpen (F ⁻¹' S.window y) := (S.isOpen_window y).preimage Fc
    have t1 : ContMDiff (totalModel q) (SmoothCobordism.cobordismModel (q + 1)) ∞
        (Prod.map S0.proj (id : unitInterval → unitInterval)) := p0.prodMap contMDiff_id
    have t2 : ContMDiff (SmoothCobordism.cobordismModel (q + 1))
        (SmoothCobordism.cobordismModel (q + 1)) ∞
        (fun p : S0.Space × unitInterval => (Φ p : S.Space)) := Φ.contMDiff
    have t3 : (stdTotal q M).SmoothOn Yc (fun z => (Φ (S0.proj z.1, z.2) : S.Space))
        (F ⁻¹' S.window y) := by
      rw [stdTotal_eq]
      exact smoothOn_charted_of_contMDiffOn Yc o (t2.comp t1).contMDiffOn
    have t4 := smoothOn_comp_general (Y_of.2.smoothOn univ) t3 (mapsTo_univ _ _)
    have t5 : (stdTotal q M).SmoothOn Γ.total
        ((S.localSection y).symm ∘ (id ∘ fun z => (Φ (S0.proj z.1, z.2) : S.Space)))
        (F ⁻¹' S.window y) := by
      refine smoothOn_comp_general (S.smoothOn_section Γ.total T.smooth T.smooth_symm y) t4
        fun a ha => ?_
      change (Φ (S0.proj a.1, a.2) : S.Space) ∈ (S.localSection y).target
      rw [← Fp]
      exact ⟨F a, ha, rfl⟩
    refine t5.congr_fun fun a ha => ?_
    change F a = (S.localSection y).symm (Φ (S0.proj a.1, a.2) : S.Space)
    rw [← Fp]
    exact (S.localSection_symm_proj ha).symm
  have Gsm : Γ.total.Smooth (stdTotal q M) G := by
    refine smooth_of_locally fun z => ?_
    set y := (G z).1 with hy
    set O : Set ((M × ℝ) × unitInterval) := G ⁻¹' (S0.window y ×ˢ univ) with hO
    have o : IsOpen O := ((S0.isOpen_window y).prod isOpen_univ).preimage Gc
    refine ⟨O, o, ⟨S0.mem_window y, mem_univ _⟩, ?_⟩
    have t1 : Γ.total.SmoothOn Yc S.proj O :=
      (Y_of.1.comp (S.smooth_proj Γ.total T.smooth T.smooth_symm)).smoothOn O
    have t2 : ContMDiff (SmoothCobordism.cobordismModel (q + 1))
        (SmoothCobordism.cobordismModel (q + 1)) ∞
        (fun y : S.Space => (Φ.symm y : S0.Space × unitInterval)) := Φ.symm.contMDiff
    have t3 : Yc.SmoothOn (Vc.prod interval)
        (fun y : S.Space => (Φ.symm y : S0.Space × unitInterval)) univ := by
      rw [prodV]
      exact smoothOn_charted_of_contMDiffOn_model _ _ isOpen_univ t2.contMDiffOn
    have t4 := smoothOn_comp_general t3 t1 (mapsTo_univ _ _)
    have m : MapsTo (fun a => (Φ.symm (S.proj a : S.Space) : S0.Space × unitInterval)) O
        ((S0.localSection y).target ×ˢ univ) := by
      intro a ha
      refine ⟨?_, mem_univ _⟩
      rw [← Gp]
      exact ⟨(G a).1, ha.1, rfl⟩
    have t5 : (Vc.prod interval).SmoothOn (stdTotal q M)
        (fun p => ((S0.localSection y).symm p.1, p.2)) ((S0.localSection y).target ×ˢ univ) := by
      rw [prodV, stdTotal_eq]
      refine smoothOn_ofChartedSpace_general ?_
        ((S0.localSection y).open_target.prod isOpen_univ)
      exact ((l0 y).comp contMDiffOn_fst fun p hp => hp.1).prodMk contMDiffOn_snd
    have t6 := smoothOn_comp_general t5 t4 m
    refine t6.congr_fun fun a ha => ?_
    refine Prod.ext ?_ rfl
    change (G a).1 = (S0.localSection y).symm (Φ.symm (S.proj a : S.Space)).1
    rw [← Gp]
    exact (S0.localSection_symm_proj ha.1).symm
  refine ⟨{ toFun := F, invFun := G, left_inv := GF, right_inv := FG,
            continuous_toFun := Fc, continuous_invFun := Gc }, Fsm, Gsm, fun z hz => ?_⟩
  change F z = z
  rcases hz with h | h
  · exact Fside z.1 h.1.1 z.2
  · have e : z = (z.1, 0) := Prod.ext rfl h.2
    rw [e, F0]

end Novikov.EndCobordism
