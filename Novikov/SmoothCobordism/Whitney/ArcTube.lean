module

public import Novikov.SmoothCobordism.Whitney.Ambient
public import Novikov.SmoothCobordism.Whitney.Transport
public import Novikov.SmoothCobordism.Whitney.LocalEmbedding

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

theorem exists_smooth_clamp {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ x ∈ Icc (-1 - δ) (1 + δ), c x = x) ∧
      ∀ x, c x ∈ Icc (-1 - 2 * δ) (1 + 2 * δ) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 + δ, 1 + 2 * δ, by linarith, by linarith⟩
  refine ⟨fun x => β x * x, β.contDiff.mul contDiff_id, fun x hx => ?_, fun x => ?_⟩
  · have h : β x = 1 := by
      refine β.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      change -(1 + δ) ≤ x ∧ x ≤ 1 + δ
      exact ⟨by linarith [hx.1], hx.2⟩
    change β x * x = x
    rw [h, one_mul]
  · have h : |β x * x| ≤ 1 + 2 * δ := by
      by_cases hx : β x = 0
      · rw [hx, zero_mul, abs_zero]
        linarith
      · have hm : x ∈ support β := hx
        rw [β.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at hm
        rw [abs_mul, abs_of_nonneg β.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg x) β.le_one).trans hm.le
    have h' := abs_le.mp h
    exact ⟨by linarith [h'.1], h'.2⟩

theorem exists_frame_of_projections {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Q : P → F →L[ℝ] F} (hQ : ContDiff ℝ ∞ Q) {O : Set P} (hO : IsOpen O)
    (hstar : StarConvex ℝ 0 O) (hidem : ∀ u ∈ O, Q u ∘L Q u = Q u) {k : ℕ}
    (hk : finrank ℝ (LinearMap.range (Q 0).toLinearMap) = k) :
    ∃ f : P → EuclideanSpace ℝ (Fin k) →L[ℝ] F, ContDiff ℝ ∞ f ∧
      ∀ u ∈ O, Injective (f u) ∧
        LinearMap.range (f u).toLinearMap = LinearMap.range (Q u).toLinearMap := by
  obtain ⟨T, S, hT, hS, hTS, hST, hT0, hQT⟩ := exists_smooth_transport hQ
  set R : Submodule ℝ F := LinearMap.range (Q 0).toLinearMap with hR
  let b : EuclideanSpace ℝ (Fin k) ≃L[ℝ] R :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hk])
  set f0 : EuclideanSpace ℝ (Fin k) →L[ℝ] F := R.subtypeL.comp (b : EuclideanSpace ℝ (Fin k) →L[ℝ] R)
    with hf0
  have hf0r : LinearMap.range f0.toLinearMap = R := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact (b w).2
    · intro hx
      refine ⟨b.symm ⟨x, hx⟩, ?_⟩
      change ((b (b.symm ⟨x, hx⟩) : R) : F) = x
      rw [b.apply_symm_apply]
  have hf0i : Injective f0 := fun x y h => b.injective (Subtype.ext h)
  refine ⟨fun u => (T u).comp f0, hT.clm_comp contDiff_const, fun u hu => ⟨?_, ?_⟩⟩
  · have hTi : Injective (T u) := fun x y h => by
      have := congrArg (S u) h
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hST,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at this
    exact hTi.comp hf0i
  · have h := hQT O hO hstar hidem u hu
    have h1 : LinearMap.range ((T u).comp f0).toLinearMap = Submodule.map (T u).toLinearMap R := by
      rw [← hf0r, ← LinearMap.range_comp]
      rfl
    have h2 : LinearMap.range ((Q u).comp (T u)).toLinearMap = LinearMap.range (Q u).toLinearMap := by
      refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr fun y => ?_)
      refine ⟨S u y, ?_⟩
      change T u (S u y) = y
      rw [← ContinuousLinearMap.comp_apply, hTS, ContinuousLinearMap.id_apply]
    change LinearMap.range ((T u).comp f0).toLinearMap = _
    rw [h1, ← h2, h, hR, ← LinearMap.range_comp]
    rfl

namespace Ambient

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] (A : Ambient EV V)

def smoothSet : Set (EuclideanSpace ℝ (Fin A.N)) :=
  interior {w | ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) ∞ A.retract w}

omit [FiniteDimensional ℝ EV] in
theorem isOpen_smoothSet : IsOpen A.smoothSet := isOpen_interior

omit [FiniteDimensional ℝ EV] in
theorem e_mem_smoothSet (x : V) : A.e x ∈ A.smoothSet :=
  mem_interior_iff_mem_nhds.mpr (A.contMDiffAt_retract x)

omit [FiniteDimensional ℝ EV] in
theorem contMDiffOn_retract :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) ∞ A.retract A.smoothSet :=
  fun _ hw => (interior_subset (s := {w | ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) ∞
    A.retract w}) hw).contMDiffWithinAt

omit [FiniteDimensional ℝ EV] in
theorem mfderiv_retract_e (x : V) (v : EV) :
    (show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) A.retract (A.e x))
      ((show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
        mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e x) v) = v := by
  have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) A.retract (A.e x) :=
    ((A.contMDiffAt_retract x).self_of_nhds).mdifferentiableAt (by simp)
  have h := mfderiv_comp (I := 𝓘(ℝ, EV)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)))
    (I'' := 𝓘(ℝ, EV)) x (g := A.retract) (f := A.e) hr (A.contMDiff.mdifferentiableAt (by simp))
  have he : A.retract ∘ A.e = _root_.id := funext A.retract_e
  rw [he, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

end Ambient

theorem exists_arcTube {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] {α : ℝ → M}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ α) (hinj : InjOn α (Icc (-1) 1))
    (hd : ∀ x ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) α x ≠ 0) {r : ℕ}
    (hr : finrank ℝ EM = r + 1) :
    ∃ (κ : ℝ × EuclideanSpace ℝ (Fin r) → M) (g : M → ℝ × EuclideanSpace ℝ (Fin r))
      (W : Set (ℝ × EuclideanSpace ℝ (Fin r))), IsChartEmbedding (EV := EM) κ g W ∧
      Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ W ∧ ∀ x, κ (x, 0) = α x := by
  have : Nonempty M := ⟨α 0⟩
  obtain ⟨A⟩ := nonempty_ambient EM M
  set a : ℝ → EuclideanSpace ℝ (Fin A.N) := A.e ∘ α with ha
  have hac : ContDiff ℝ ∞ a := (A.contMDiff.comp hα).contDiff
  set v : ℝ → EuclideanSpace ℝ (Fin A.N) := deriv a with hv
  have hvc : ContDiff ℝ ∞ v := (contDiff_infty_iff_deriv.mp hac).2
  have hvm : ∀ x, v x = (show EM →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (α x))
        ((show ℝ →L[ℝ] EM from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) α x) 1) := by
    intro x
    have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EM))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := A.e) (f := α)
      (A.contMDiff.mdifferentiableAt (by simp)) (hα.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    have h1 := DFunLike.congr_fun h (1 : ℝ)
    change (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin A.N) from fderiv ℝ a x) 1 = _ at h1
    rw [hv, ← fderiv_apply_one_eq_deriv]
    exact h1
  have hvT : ∀ x, v x ∈ A.tangent (α x) := by
    intro x
    rw [hvm x]
    exact ⟨_, rfl⟩
  have hv0 : ∀ x ∈ Icc (-1 : ℝ) 1, v x ≠ 0 := by
    intro x hx h
    refine hd x hx (ContinuousLinearMap.ext_ring ?_)
    change (show ℝ →L[ℝ] EM from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) α x) 1 = 0
    refine A.injective_mfderiv (α x) ?_
    exact (((hvm x).symm.trans h).trans (ContinuousLinearMap.map_zero
      (show EM →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (α x))).symm :)
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (-1 - 2 * δ) (1 + 2 * δ), v x ≠ 0 := by
    have hopen : IsOpen {x | v x ≠ 0} := isOpen_ne.preimage hvc.continuous
    obtain ⟨ε, hε, h⟩ := isCompact_Icc.exists_cthickening_subset_open hopen hv0
    refine ⟨ε / 2, half_pos hε, fun x hx => h ?_⟩
    rw [mul_div_cancel₀ ε two_ne_zero] at hx
    refine mem_cthickening_of_dist_le x (max (-1) (min x 1)) ε _
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases le_total x (-1) with h1 | h1
    · rw [min_eq_left (h1.trans (by norm_num)), max_eq_left h1]
      exact ⟨by linarith [hx.1], by linarith⟩
    rcases le_total x 1 with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self]
      exact ⟨neg_nonpos.mpr hε.le, hε.le⟩
    · rw [min_eq_right h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ⟨by linarith, by linarith [hx.2]⟩
  obtain ⟨c, hcc, hcid, hcr⟩ := exists_smooth_clamp hδ
  have hvc0 : ∀ x, v (c x) ≠ 0 := fun x => hsub _ (hcr x)
  set Pv : ℝ → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
    fun x => (‖v x‖ ^ 2)⁻¹ • (innerSL ℝ (v x)).smulRight (v x) with hPv
  set Q : ℝ → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
    fun x => A.proj (α (c x)) - Pv (c x) with hQ
  have hPvapp : ∀ x ξ, Pv x ξ = ((‖v x‖ ^ 2)⁻¹ * ⟪v x, ξ⟫) • v x := by
    intro x ξ
    change (‖v x‖ ^ 2)⁻¹ • (⟪v x, ξ⟫ • v x) = _
    rw [smul_smul]
  have hQc : ContDiff ℝ ∞ Q := by
    have h1 : ContDiff ℝ ∞ fun x => A.proj (α (c x)) :=
      (A.contMDiff_proj.comp (hα.comp hcc.contMDiff)).contDiff
    have hw : ContDiff ℝ ∞ fun x => v (c x) := hvc.comp hcc
    have h2 : ContDiff ℝ ∞ fun x => Pv (c x) := by
      refine (((hw.norm_sq ℝ).inv fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hvc0 x))).smul ?_)
      exact ((innerSL ℝ).contDiff.comp hw).smulRight hw
    exact h1.sub h2
  have hPvv : ∀ x, v x ≠ 0 → Pv x (v x) = v x := by
    intro x hx
    rw [hPvapp, real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul]
  have hprojv : ∀ x, A.proj (α x) (v x) = v x := fun x =>
    Submodule.starProjection_eq_self_iff.mpr (hvT x)
  have hprojsym : ∀ x (ξ : EuclideanSpace ℝ (Fin A.N)), ⟪v x, A.proj (α x) ξ⟫ = ⟪v x, ξ⟫ := by
    intro x ξ
    change ⟪v x, (A.tangent (α x)).starProjection ξ⟫ = _
    rw [← Submodule.inner_starProjection_left_eq_right]
    rw [Submodule.starProjection_eq_self_iff.mpr (hvT x)]
  have hQQ : ∀ x, v (c x) ≠ 0 → Q x ∘L Q x = Q x := by
    intro x hx
    refine ContinuousLinearMap.ext fun ξ => ?_
    set y := c x with hy
    have h1 : A.proj (α y) (Pv y ξ) = Pv y ξ := by
      rw [hPvapp, map_smul, hprojv]
    have h2 : Pv y (A.proj (α y) ξ) = Pv y ξ := by
      rw [hPvapp, hPvapp, hprojsym]
    have h3 : Pv y (Pv y ξ) = Pv y ξ := by
      conv_lhs => rw [hPvapp y ξ, map_smul, hPvv y hx]
      rw [← hPvapp]
    have h4 : A.proj (α y) (A.proj (α y) ξ) = A.proj (α y) ξ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    change (A.proj (α y) - Pv y) ((A.proj (α y) - Pv y) ξ) = (A.proj (α y) - Pv y) ξ
    simp only [sub_apply, map_sub, h1, h2, h3, h4]
    abel
  have hrange : ∀ x, v (c x) ≠ 0 → LinearMap.range (Q x).toLinearMap =
      (ℝ ∙ v (c x))ᗮ ⊓ A.tangent (α (c x)) := by
    intro x hx
    set y := c x with hy
    refine le_antisymm ?_ fun ξ hξ => ?_
    · rintro _ ⟨ξ, rfl⟩
      change (A.proj (α y) - Pv y) ξ ∈ _
      rw [sub_apply]
      refine ⟨?_, Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) ?_⟩
      · rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          hprojsym, hPvapp, real_inner_smul_right, real_inner_self_eq_norm_sq,
          mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_mul,
          sub_self]
      · rw [hPvapp]
        exact Submodule.smul_mem _ _ (hvT y)
    · refine ⟨ξ, ?_⟩
      change (A.proj (α y) - Pv y) ξ = ξ
      have h1 : A.proj (α y) ξ = ξ := Submodule.starProjection_eq_self_iff.mpr hξ.2
      have h2 : Pv y ξ = 0 := by
        rw [hPvapp, (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hξ.1), mul_zero,
          zero_smul]
      rw [sub_apply, h1, h2, sub_zero]
  have hdimT : ∀ y, finrank ℝ (A.tangent y) = r + 1 := by
    intro y
    rw [← hr]
    exact LinearMap.finrank_range_of_inj (A.injective_mfderiv y)
  have hfin : ∀ x, v (c x) ≠ 0 → finrank ℝ (LinearMap.range (Q x).toLinearMap) = r := by
    intro x hx
    rw [hrange x hx]
    have h := Submodule.finrank_add_inf_finrank_orthogonal
      (show (ℝ ∙ v (c x)) ≤ A.tangent (α (c x)) from
        (Submodule.span_singleton_le_iff_mem _ _).mpr (hvT _))
    rw [finrank_span_singleton hx, hdimT] at h
    omega
  have h0I : (0 : ℝ) ∈ Icc (-1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
  set O : Set ℝ := Ioo (-1 - δ) (1 + δ) with hO
  have hstar : StarConvex ℝ 0 O :=
    (convex_Ioo _ _).starConvex (show (0 : ℝ) ∈ O from ⟨by linarith, by linarith⟩)
  obtain ⟨f, hf, hfr⟩ := exists_frame_of_projections hQc isOpen_Ioo hstar
    (fun x _ => hQQ x (hvc0 x)) (hfin 0 (hvc0 0))
  set F : ℝ × EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin A.N) :=
    fun p => a p.1 + f p.1 p.2 with hF
  have hFc : ContDiff ℝ ∞ F := (hac.comp contDiff_fst).add ((hf.comp contDiff_fst).clm_apply
    contDiff_snd)
  set κ : ℝ × EuclideanSpace ℝ (Fin r) → M := A.retract ∘ F with hκ
  have hκ0 : ∀ x, κ (x, 0) = α x := by
    intro x
    change A.retract (a x + f x 0) = α x
    rw [map_zero, add_zero]
    exact A.retract_e _
  set U : Set (ℝ × EuclideanSpace ℝ (Fin r)) := F ⁻¹' A.smoothSet with hU
  have hUo : IsOpen U := A.isOpen_smoothSet.preimage hFc.continuous
  have hκc : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EM) ∞ κ U :=
    A.contMDiffOn_retract.comp hFc.contMDiff.contMDiffOn fun p hp => hp
  have hKU : Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ U := by
    rintro ⟨x, w⟩ ⟨-, hw⟩
    obtain rfl : w = 0 := hw
    change a x + f x 0 ∈ A.smoothSet
    rw [map_zero, add_zero]
    exact A.e_mem_smoothSet _
  have hder : ∀ x ∈ Icc (-1 : ℝ) 1, Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EM) κ (x, 0)) := by
    intro x hx
    have hxI : x ∈ Icc (-1 - δ) (1 + δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxO : x ∈ O := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcx : c x = x := hcid x hxI
    have hFx : F (x, 0) = A.e (α x) := by
      change a x + f x 0 = _
      rw [map_zero, add_zero]
      rfl
    have ha' : HasDerivAt a (v x) x := (hac.differentiable (by simp) x).hasDerivAt
    have h1 := HasFDerivAt.comp (x, (0 : EuclideanSpace ℝ (Fin r))) (g := a)
      (f := Prod.fst) ha'.hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ))
    have hf' : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin r) => f p.1)
        (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin r) => f p.1) (x, 0)) (x, 0) :=
      (((hf.comp contDiff_fst).differentiable (by simp)) (x, 0)).hasFDerivAt
    have h2 := hf'.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : EuclideanSpace ℝ (Fin r)))))
    have hFd := h1.add h2
    have hrd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EM) A.retract
        (F (x, 0)) := by
      rw [hFx]
      exact ((A.contMDiffAt_retract (α x)).self_of_nhds).mdifferentiableAt (by simp)
    have hm := HasMFDerivAt.comp (x, (0 : EuclideanSpace ℝ (Fin r))) hrd.hasMFDerivAt
      (show HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) F
        (x, 0) _ from hFd.hasMFDerivAt)
    change Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EM) (A.retract ∘ F) (x, 0))
    rw [hm.mfderiv]
    refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
    have hfx : f x h.2 ∈ (ℝ ∙ v x)ᗮ ⊓ A.tangent (α x) := by
      have h3 := (hfr x hxO).2
      have h4 := hrange x (hvc0 x)
      rw [hcx] at h4
      rw [← h4, ← h3]
      exact ⟨h.2, rfl⟩
    have hsum : h.1 • v x + f x h.2 ∈ A.tangent (α x) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (hvT x)) hfx.2
    obtain ⟨b, hb⟩ := hsum
    change (show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EM from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EM) A.retract (F (x, 0)))
        (h.1 • v x + (f x h.2 + (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin r) => f p.1) (x, 0) h)
          0)) = 0 at hh
    rw [map_zero, add_zero, hFx, ← hb] at hh
    have hb0 : b = 0 := (A.mfderiv_retract_e (α x) b).symm.trans hh
    have hz : h.1 • v x + f x h.2 = 0 := by
      rw [← hb, hb0]
      exact map_zero _
    have h1z : h.1 = 0 := by
      have h3 := congrArg (fun z => ⟪v x, z⟫) hz
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h3
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hfx.1, add_zero,
        real_inner_self_eq_norm_sq] at h3
      have hv' : v x ≠ 0 := hv0 x hx
      exact (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv'))
    have h2z : h.2 = 0 := by
      rw [h1z, zero_smul, zero_add] at hz
      exact (hfr x hxO).1 (hz.trans (map_zero _).symm)
    exact Prod.ext h1z h2z
  obtain ⟨W, g, hKW, -, hW⟩ := exists_chartEmbedding hUo hκc
    (by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, hr, add_comm])
    (isCompact_Icc.prod isCompact_singleton) hKU
    (fun p hp q hq h => by
      obtain ⟨x, w⟩ := p
      obtain ⟨y, w'⟩ := q
      obtain rfl : w = 0 := hp.2
      obtain rfl : w' = 0 := hq.2
      rw [hκ0, hκ0] at h
      exact Prod.ext (hinj hp.1 hq.1 h) rfl)
    (fun p hp => by
      obtain ⟨x, w⟩ := p
      obtain rfl : w = 0 := hp.2
      exact hder x hp.1)
  exact ⟨κ, g, W, hW, hKW, hκ0⟩

end Novikov.SmoothCobordism.Whitney
