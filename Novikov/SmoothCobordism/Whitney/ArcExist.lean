module

public import OAI.Geometry.WeakMTW.Geodesics.HopfRinow
public import OAI.Geometry.WeakMTW.Geodesics.GeodesicDistance
public import Novikov.SmoothCobordism.Whitney.Ambient
public import Novikov.SmoothCobordism.Whitney.Defs

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module TopologicalSpace Bundle MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

namespace Novikov.SmoothCobordism.Whitney

theorem isPreconnected_diff_singleton {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [T1Space X] [ChartedSpace E X] (h2 : 1 < Module.rank ℝ E) {U : Set X}
    (hU : IsOpen U) (hc : IsPreconnected U) {s : X} (hs : s ∈ U) :
    IsPreconnected (U \ {s}) := by
  set ch := chartAt E s with hch
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp
    (ch.isOpen_inter_preimage_symm hU) (ch s)
    ⟨mem_chart_target E s, by
      rw [mem_preimage, ch.left_inv (mem_chart_source E s)]
      exact hs⟩
  set B : Set X := ch.symm '' ball (ch s) ε with hB
  have hBt : ball (ch s) ε ⊆ ch.target := fun y hy => (hsub hy).1
  have hBo : IsOpen B := ch.symm.isOpen_image_of_subset_source isOpen_ball hBt
  have hBU : B ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hsub hy).2
  have hsB : s ∈ B := ⟨ch s, mem_ball_self hε, ch.left_inv (mem_chart_source E s)⟩
  have hBs : B \ {s} = ch.symm '' (ball (ch s) ε \ {ch s}) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      refine ⟨y, ⟨hy, fun h => hx ?_⟩, rfl⟩
      rw [show y = ch s from h]
      exact ch.left_inv (mem_chart_source E s)
    · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun h => hys ?_⟩
      have h1 := congrArg ch (show ch.symm y = s from h)
      rwa [ch.right_inv (hBt hy)] at h1
  have hpunct : IsConnected (ball (ch s) ε \ {ch s}) := by
    have h0 : IsConnected ({(0 : E)}ᶜ : Set E) :=
      (isPathConnected_compl_singleton_of_one_lt_rank h2 0).isConnected
    set e := OpenPartialHomeomorph.univBall (ch s) ε with he
    have hec : Continuous e := OpenPartialHomeomorph.continuous_univBall _ _
    have he0 : e 0 = ch s := OpenPartialHomeomorph.univBall_apply_zero _ _
    have hsource : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have htarget : e.target = ball (ch s) ε := OpenPartialHomeomorph.univBall_target _ hε
    have hinj : Injective e := fun a b h =>
      e.injOn (hsource ▸ mem_univ a) (hsource ▸ mem_univ b) h
    have himg : e '' {(0 : E)}ᶜ = ball (ch s) ε \ {ch s} := by
      rw [compl_eq_univ_sdiff, image_sdiff hinj, image_singleton, he0, ← hsource,
        e.image_source_eq_target, htarget]
    rw [← himg]
    exact h0.image e hec.continuousOn
  have hBsc : IsConnected (B \ {s}) := by
    rw [hBs]
    exact hpunct.image ch.symm (ch.continuousOn_symm.mono (sdiff_subset.trans hBt))
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hdisj
  have hUso : IsOpen (U \ {s}) := hU.sdiff isClosed_singleton
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → U \ {s} ⊆ u ∪ v → (U \ {s}) ∩ (u ∩ v) = ∅ →
      B \ {s} ⊆ u → U \ {s} ⊆ u := by
    intro u v hu hv huv hdisj hBu
    set P : Set X := (U \ {s}) ∩ u ∪ B with hP
    set Q : Set X := (U \ {s}) ∩ v with hQ
    have hPo : IsOpen P := (hUso.inter hu).union hBo
    have hQo : IsOpen Q := hUso.inter hv
    have hUPQ : U ⊆ P ∪ Q := by
      intro x hx
      by_cases h : x = s
      · exact Or.inl (Or.inr (h ▸ hsB))
      rcases huv ⟨hx, h⟩ with h' | h'
      · exact Or.inl (Or.inl ⟨⟨hx, h⟩, h'⟩)
      · exact Or.inr ⟨⟨hx, h⟩, h'⟩
    have hPQ : U ∩ (P ∩ Q) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hxU, hxP, hxQs, hxv⟩
      have hxu : x ∈ u := by
        rcases hxP with h | h
        · exact h.2
        · exact hBu ⟨h, hxQs.2⟩
      exact (eq_empty_iff_forall_notMem.mp hdisj) x ⟨hxQs, hxu, hxv⟩
    rcases (isPreconnected_iff_subset_of_disjoint.mp hc) P Q hPo hQo hUPQ hPQ with h | h
    · intro x hx
      rcases h hx.1 with h' | h'
      · exact h'.2
      · exact hBu ⟨h', hx.2⟩
    · have h1 := h hs
      exact absurd rfl h1.1.2
  have hBuv : (B \ {s}) ⊆ u ∨ (B \ {s}) ⊆ v := by
    refine (isPreconnected_iff_subset_of_disjoint.mp hBsc.isPreconnected) u v hu hv
      ((sdiff_subset_sdiff_left hBU).trans huv) ?_
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx, h⟩
    exact (eq_empty_iff_forall_notMem.mp hdisj) x ⟨sdiff_subset_sdiff_left hBU hx, h⟩
  rcases hBuv with h | h
  · exact Or.inl (key u v hu hv huv hdisj h)
  · exact Or.inr (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hdisj) h)

theorem isPreconnected_compl_finite {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [T1Space X] [ChartedSpace E X] [PreconnectedSpace X]
    (h2 : 1 < Module.rank ℝ E) {S : Set X} (hS : S.Finite) : IsPreconnected Sᶜ := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    rw [compl_empty]
    exact isPreconnected_univ
  | @insert a S ha hS ih =>
    have h : (insert a S)ᶜ = Sᶜ \ {a} := by
      rw [← union_singleton, compl_union, sdiff_eq]
    rw [h]
    exact isPreconnected_diff_singleton h2 hS.isClosed.isOpen_compl ih ha

def Remodel (X : Type*) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (_ : E ≃L[ℝ] F) := X

namespace Remodel

variable {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E ≃L[ℝ] F)

instance [TopologicalSpace X] : TopologicalSpace (Remodel X L) := ‹TopologicalSpace X›

instance [TopologicalSpace X] [T2Space X] : T2Space (Remodel X L) := ‹T2Space X›

instance [TopologicalSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (Remodel X L) := ‹SecondCountableTopology X›

instance [TopologicalSpace X] [ConnectedSpace X] : ConnectedSpace (Remodel X L) :=
  ‹ConnectedSpace X›

instance [TopologicalSpace X] [ChartedSpace E X] : ChartedSpace F (Remodel X L) where
  atlas := (fun e : OpenPartialHomeomorph X E =>
    (e.transHomeomorph L.toHomeomorph : OpenPartialHomeomorph X F)) '' atlas E X
  chartAt x := (chartAt E (show X from x)).transHomeomorph L.toHomeomorph
  mem_chart_source x := mem_chart_source E (show X from x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas E (show X from x), rfl⟩

instance [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] :
    IsManifold 𝓘(ℝ, F) ∞ (Remodel X L) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  have h : e.symm.trans e' ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) :=
    HasGroupoid.compatible he he'
  have h1 : ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.symm.trans e').source := by
    have h2 := (contMDiffOn_of_mem_contDiffGroupoid h)
    exact contMDiffOn_iff_contDiffOn.mp h2
  have h3 : ContDiffOn ℝ ∞ (L ∘ (e' ∘ e.symm) ∘ L.symm)
      (L.symm ⁻¹' (e.symm.trans e').source) :=
    L.contDiff.comp_contDiffOn (h1.comp L.symm.contDiff.contDiffOn fun _ hz => hz)
  exact h3.mono fun z hz => hz

end Remodel

theorem exists_minimizing_arc {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y] {p q : Y} (hpq : p ≠ q) :
    ∃ γ : ℝ → Y, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ γ ∧ InjOn γ (Icc 0 1) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t ≠ 0) ∧ γ 0 = p ∧
      γ 1 = q := by
  classical
  have : Nonempty Y := ⟨p⟩
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) Y
  obtain ⟨A⟩ := nonempty_ambient (EuclideanSpace ℝ (Fin n)) Y
  set D : Y → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun b =>
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e b with hD
  have hDinj : ∀ b, Injective (D b) := A.injective_mfderiv
  set ip : EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin A.N))).toContinuousLinearMap with hip
  have hipv : ∀ a b : EuclideanSpace ℝ (Fin A.N), ip a b = ⟪a, b⟫ := fun a b => rfl
  set ι : Y → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun b =>
    ip.bilinearComp (D b) (D b) with hι
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun b => TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun b : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) b →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) b →L[ℝ] ℝ) b (ι b)) := by
    intro x0
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hDt := (A.contMDiff.contMDiffAt (x := x0)).mfderiv_const (m := ∞) (by simp)
    set Dt := inTangentCoordinates 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) id A.e D x0 with hDtdef
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∞
        (fun b => ip.bilinearComp (Dt b) (Dt b)) x0 := by
      have h2 : ContDiff ℝ ∞ fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin A.N) =>
          ip.bilinearComp T T := by
        have h3 : (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin A.N) =>
            ip.bilinearComp T T) = fun T =>
            ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin A.N)) ℝ).flip T).comp (ip.comp T) := by
          funext T
          rfl
        rw [h3]
        exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin A.N)) ℝ).flip.contDiff).clm_comp
          (contDiff_const.clm_comp contDiff_id)
      exact h2.contMDiff.contMDiffAt.comp x0 hDt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x0).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ x0)] with b hb
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    refine Eq.trans (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := Bundle.Trivial Y ℝ) hb hb
      (by simp)) ?_
    have hDtv : ∀ w, Dt b w = D b ((trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x0).symm b w) := by
      intro w
      change ((trivializationAt (EuclideanSpace ℝ (Fin A.N))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) (A.e x0)).continuousLinearMapAt ℝ
          (A.e b)) (D b ((trivializationAt (EuclideanSpace ℝ (Fin n))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x0).symmL ℝ b w)) = _
      rw [TangentBundle.continuousLinearMapAt_model_space, Trivialization.symmL_apply _ hb]
      rfl
    rw [Trivialization.coe_linearMapAt_of_mem _
      (by simp : b ∈ (trivializationAt ℝ (Trivial Y ℝ) x0).baseSet)]
    change ip (D b ((trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x0).symm b u))
      (D b ((trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x0).symm b v)) = ip (Dt b u) (Dt b v)
    rw [hDtv, hDtv]
  set g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (EuclideanSpace ℝ (Fin n))
      (fun b : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) b) :=
    { inner := ι
      symm := fun b u v => by
        change ⟪D b u, D b v⟫ = ⟪D b v, D b u⟫
        exact real_inner_comm _ _
      pos := fun b v hv => by
        change 0 < ⟪D b v, D b v⟫
        refine real_inner_self_pos.mpr fun h => hv (hDinj b ?_)
        exact h.trans (map_zero (D b)).symm
      isVonNBounded := fun b => by
        set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := D b with hT
        obtain ⟨K, -, hK⟩ := (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin A.N)).exists_antilipschitzWith
          (LinearMap.ker_eq_bot.mpr (hDinj b))
        have h : Bornology.IsVonNBounded ℝ
            {v : EuclideanSpace ℝ (Fin n) | ⟪T v, T v⟫ < 1} := by
          rw [NormedSpace.isVonNBounded_iff ℝ]
          refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := K)).subset
            fun v hv => ?_
          rw [mem_closedBall_zero_iff]
          have h1 : ‖T v‖ ≤ 1 := by
            have h2 : ‖T v‖ ^ 2 < 1 := by
              rw [← real_inner_self_eq_norm_sq]
              exact hv
            nlinarith [norm_nonneg (T v)]
          have h3 := hK.le_mul_dist v 0
          rw [dist_zero_right, map_zero, dist_zero_right] at h3
          exact h3.trans (mul_le_of_le_one_right K.2 h1)
        exact h
      contMDiff := hsm } with hg
  let : RiemannianBundle (fun b : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) b) :=
    ⟨g.toRiemannianMetric⟩
  have hcont : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n))
      (fun b : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) b) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hcont0 : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun b : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) b) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace Y := .ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Y
  have hR : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Y := ⟨fun _ _ => rfl⟩
  have hfin : ∀ x y : Y, edist x y ≠ ⊤ := by
    intro x y
    have hclopen : IsClopen {z : Y | edist x z ≠ ⊤} := by
      have hnear : ∀ z : Y, ∀ᶠ w in 𝓝 z, edist z w < 1 := by
        intro z
        exact eventually_riemannianEDist_lt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z one_pos
      refine ⟨⟨isOpen_iff_mem_nhds.mpr fun z hz => ?_⟩, isOpen_iff_mem_nhds.mpr fun z hz => ?_⟩
      · filter_upwards [hnear z] with w hw
        intro h
        refine hz fun h' => ?_
        have h1 := edist_triangle x z w
        have h2 := edist_triangle x w z
        rw [edist_comm w z] at h2
        rw [h'] at h2
        exact (ENNReal.add_ne_top.mpr ⟨h, (hw.trans ENNReal.one_lt_top).ne⟩) (top_le_iff.mp h2)
      · filter_upwards [hnear z] with w hw
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hz, (hw.trans ENNReal.one_lt_top).ne⟩)
          (edist_triangle x z w)
    have h := hclopen.eq_univ ⟨x, by
      change edist x x ≠ ⊤
      rw [edist_self]
      exact ENNReal.zero_ne_top⟩
    exact (h ▸ mem_univ y : y ∈ {z : Y | edist x z ≠ ⊤})
  let : MetricSpace Y :=
    @EMetricSpace.toMetricSpace Y (EMetricSpace.ofT0PseudoEMetricSpace Y) hfin
  have hR' : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Y := ⟨fun _ _ => rfl⟩
  have hchord : ∀ x y : Y, ‖A.e y - A.e x‖ ≤ dist x y := by
    intro x y
    have h1 : ENNReal.ofReal ‖A.e y - A.e x‖ ≤ edist x y := by
      rw [hR'.out]
      refine le_of_forall_gt fun r hr => ?_
      obtain ⟨c, hc0, hc1, hc, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
      refine lt_of_le_of_lt ?_ hlen
      have he : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 1 (A.e ∘ c) (Icc 0 1) :=
        (A.contMDiff.of_le (by simp)).comp_contMDiffOn hc
      have h2 := Manifold.riemannianEDist_le_pathELength (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)))
        (γ := A.e ∘ c) he (x := A.e x) (y := A.e y) (congrArg A.e hc0) (congrArg A.e hc1)
        zero_le_one
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))), edist_dist,
        dist_comm, dist_eq_norm] at h2
      refine h2.trans (le_of_eq ?_)
      rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
        Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
        (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
      have hcd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c (Icc 0 1) t :=
        (hc t ht).mdifferentiableWithinAt one_ne_zero
      have h3 := mfderiv_comp_mfderivWithin t (g := A.e) (f := c) (s := Icc (0 : ℝ) 1)
        (A.contMDiff.mdifferentiableAt (x := c t) (by simp)) hcd hu
      have h4 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ c) (Icc 0 1) t 1 =
          D (c t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c (Icc 0 1) t 1) :=
        DFunLike.congr_fun h3 (1 : ℝ)
      have h5 : ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (c t),
          ‖w‖ₑ = ‖(show EuclideanSpace ℝ (Fin A.N) from D (c t) w)‖ₑ := by
        intro w
        rw [← ofReal_norm, ← ofReal_norm]
        congr 1
        have h6 : ‖w‖ ^ 2 = ‖(show EuclideanSpace ℝ (Fin A.N) from D (c t) w)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          rfl
        exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg _)).mp h6
      change ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ c) (Icc 0 1) t 1‖ₑ =
        ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c (Icc 0 1) t 1‖ₑ
      rw [h4]
      exact enorm_tangentSpace_vectorSpace.trans (h5 _).symm
    rw [edist_dist] at h1
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h1
  have : ProperSpace Y := by
    refine ⟨fun x r => ?_⟩
    have h1 : IsCompact (A.e ⁻¹' closedBall (A.e x) r) :=
      A.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
    refine h1.of_isClosed_subset isClosed_closedBall fun y hy => ?_
    rw [mem_preimage, mem_closedBall, dist_eq_norm]
    exact (hchord x y).trans (by rw [dist_comm]; exact hy)
  obtain ⟨v, hv1, hv, hend⟩ := OAI.WeakMTWGlobalSupport.WeakMTW.exists_minimizing_unit_geodesic
    (n := n) (M := Y) hpq
  set d := dist p q with hd
  have hd0 : 0 < d := dist_pos.mpr hpq
  set c := OAI.WeakMTWGlobalSupport.WeakMTW.geodesic v with hc
  have hcs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ c :=
    OAI.WeakMTWGlobalSupport.WeakMTW.geodesic_smooth v
  have hc0 : c 0 = p := by
    have h := congrArg TotalSpace.proj
      (OAI.WeakMTWGlobalSupport.WeakMTW.geodesic_state_zero v)
    exact h.trans hv1
  have hcd : ∀ a b : ℝ, dist (c a) (c b) ≤ |b - a| := by
    intro a b
    have h := OAI.WeakMTWGlobalSupport.WeakMTW.geodesic_dist_le v a b
    rwa [hv, one_mul] at h
  set γ : ℝ → Y := fun t => c (d * t) with hγ
  have haff : ContDiff ℝ ∞ fun t : ℝ => d * t := contDiff_const.mul contDiff_id
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, dist p (γ t) = d * t := by
    intro t ht
    have h1 : dist p (γ t) ≤ d * t := by
      have h := hcd 0 (d * t)
      rwa [hc0, sub_zero, abs_of_nonneg (mul_nonneg hd0.le ht.1)] at h
    have h2 : dist (γ t) q ≤ d - d * t := by
      have h := hcd (d * t) d
      rw [hend, abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hd0.le ht.2))] at h
      exact h
    have h3 := dist_triangle p (γ t) q
    linarith
  refine ⟨γ, hcs.comp haff.contMDiff, fun a ha b hb h => ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := hγd a ha
    rw [h, hγd b hb] at h1
    exact (mul_left_cancel₀ hd0.ne' h1).symm
  · have h1 := mfderiv_comp t (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (g := c) (f := fun t : ℝ => d * t)
      (hcs.mdifferentiableAt (by simp)) (haff.contMDiff.mdifferentiableAt (by simp))
    have h2 : (show ℝ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => d * t) t) d⁻¹ =
        (1 : ℝ) := by
      have h3 : HasFDerivAt (fun t : ℝ => d * t) (d • ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).const_mul d
      rw [mfderiv_eq_fderiv, h3.fderiv]
      exact mul_inv_cancel₀ hd0.ne'
    set Lc : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c (d * t) with hLc
    have h4 : Lc 1 = 0 := by
      have h5 := DFunLike.congr_fun (h1.symm.trans ht) d⁻¹
      change Lc ((show ℝ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => d * t) t)
        d⁻¹) = 0 at h5
      rwa [h2] at h5
    have h6 := OAI.WeakMTWGlobalSupport.WeakMTW.geodesicFlow_norm (d * t) v
    have h7 : (OAI.WeakMTWGlobalSupport.WeakMTW.geodesicFlow (d * t) v).2 = 0 := h4
    rw [h7, norm_zero, hv] at h6
    exact zero_ne_one h6
  · change c (d * 0) = p
    rw [mul_zero, hc0]
  · change c (d * 1) = q
    rw [mul_one, hend]

theorem exists_embedded_arc {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] (h2 : 2 ≤ finrank ℝ EM)
    {S : Set M} (hS : S.Finite) {p q : M} (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q) :
    ∃ γ : ℝ → M, IsEmbeddedArc EM γ ∧ γ 0 = p ∧ γ 1 = q ∧ ∀ t, γ t ∉ S := by
  have hrank : 1 < Module.rank ℝ EM := by
    rw [← finrank_eq_rank]
    exact_mod_cast h2
  set U : Opens M := ⟨Sᶜ, hS.isClosed.isOpen_compl⟩ with hU
  have : ConnectedSpace U := by
    have h : IsConnected (U : Set M) := ⟨⟨p, hp⟩, isPreconnected_compl_finite hrank hS⟩
    exact isConnected_iff_connectedSpace.mp h
  set n := finrank ℝ EM with hn
  set L : EM ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin]) with hL
  have hpq' : (show Remodel U L from ⟨p, hp⟩) ≠ (show Remodel U L from ⟨q, hq⟩) := fun h =>
    hpq (congrArg Subtype.val (show (⟨p, hp⟩ : U) = ⟨q, hq⟩ from h))
  obtain ⟨γ, hγs, hγi, hγd, hγ0, hγ1⟩ := exists_minimizing_arc (n := n) (Y := Remodel U L) hpq'
  set back : Remodel U L → M := fun x => (show U from x).val with hback
  have hchart : ∀ x : Remodel U L, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EM) ∞ back y := by
    intro x
    have hid : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EM) ∞
        (fun y : Remodel U L => (show U from y)) := by
      intro y
      set x0 : U := y with hx0
      refine contMDiffAt_iff.mpr ⟨continuousAt_id, ?_⟩
      have h1 : (extChartAt 𝓘(ℝ, EM) x0 ∘ (fun y : Remodel U L => (show U from y)) ∘
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y).symm) =ᶠ[𝓝
            (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y y)] L.symm := by
        have h2 := (extChartAt_target_mem_nhds (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) y)
        filter_upwards [h2] with z hz
        have h3 : L.symm z ∈ (chartAt EM x0).target := by
          have h4 : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).target := by
            simpa using hz
          exact h4
        change chartAt EM x0 ((chartAt EM x0).symm (L.symm z)) = L.symm z
        exact (chartAt EM x0).right_inv h3
      have h5 : ContDiffAt ℝ ∞ (L.symm : EuclideanSpace ℝ (Fin n) → EM)
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y y) := L.symm.contDiff.contDiffAt
      have h6 := h5.congr_of_eventuallyEq h1
      exact h6.contDiffWithinAt
    exact Eventually.of_forall fun y => contMDiff_subtype_val.contMDiffAt.comp y hid.contMDiffAt
  have hbs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EM) ∞ back := fun x =>
    (hchart x).self_of_nhds
  refine ⟨back ∘ γ, ⟨hbs.comp hγs, fun a ha b hb h => ?_, fun t _ h => ?_⟩, ?_, ?_, fun t => ?_⟩
  · exact hγi ha hb (Subtype.val_injective h)
  · refine hγd t ?_
    have h1 := mfderiv_comp t (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (I'' := 𝓘(ℝ, EM)) (g := back) (f := γ) (hbs.mdifferentiableAt (by simp))
      (hγs.mdifferentiableAt (by simp))
    have hinj : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EM) back (γ t)) := by
      set x := γ t with hx
      classical
      set fwd : M → Remodel U L := fun m => if hm : m ∈ U then (show Remodel U L from ⟨m, hm⟩)
        else x with hfwd
      have hfb : ∀ y : Remodel U L, fwd (back y) = y := by
        intro y
        change (if hm : (show U from y).val ∈ U then (show Remodel U L from
          ⟨(show U from y).val, hm⟩) else x) = y
        rw [dite_eq_left (show U from y).2]
        rfl
      have hfwds : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ fwd (back x) := by
        have hid : ∀ x0 : U, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
            (fun y : U => (show Remodel U L from y)) x0 := by
          intro x0
          refine contMDiffAt_iff.mpr ⟨continuousAt_id, ?_⟩
          have h1' : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (show Remodel U L from x0) ∘
              (fun y : U => (show Remodel U L from y)) ∘ (extChartAt 𝓘(ℝ, EM) x0).symm) =ᶠ[𝓝
                (extChartAt 𝓘(ℝ, EM) x0 x0)] L := by
            have h2' := extChartAt_target_mem_nhds (I := 𝓘(ℝ, EM)) x0
            filter_upwards [h2'] with z hz
            have h3' : z ∈ (chartAt EM x0).target := by
              simpa using hz
            change L (chartAt EM x0 ((chartAt EM x0).symm z)) = L z
            rw [(chartAt EM x0).right_inv h3']
          have h5 : ContDiffAt ℝ ∞ (L : EM → EuclideanSpace ℝ (Fin n))
              (extChartAt 𝓘(ℝ, EM) x0 x0) := L.contDiff.contDiffAt
          exact (h5.congr_of_eventuallyEq h1').contDiffWithinAt
        set x0 : U := x with hx0
        refine (contMDiffAt_subtype_iff (U := U) (x := x0) (f := fwd)).mp ?_
        have h : (fun y : U => fwd y.val) = fun y : U => (show Remodel U L from y) := by
          funext y
          exact hfb y
        rw [h]
        exact hid x0
      have h2' := mfderiv_comp x (g := fwd) (f := back)
        (hfwds.mdifferentiableAt (by simp)) (hbs.mdifferentiableAt (by simp))
      have h3' : fwd ∘ back = id := funext hfb
      rw [h3', mfderiv_id] at h2'
      intro a b hab
      have h4 := DFunLike.congr_fun h2' a
      have h5 := DFunLike.congr_fun h2' b
      exact h4.trans ((congrArg _ hab).trans h5.symm)
    refine ContinuousLinearMap.ext fun a => hinj (Eq.trans ?_ (map_zero _).symm)
    exact (DFunLike.congr_fun h1 a).symm.trans (DFunLike.congr_fun h a)
  · change back (γ 0) = p
    rw [hγ0]
  · change back (γ 1) = q
    rw [hγ1]
  · exact (show U from γ t).2

end Novikov.SmoothCobordism.Whitney
