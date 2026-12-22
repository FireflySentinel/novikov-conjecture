module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Novikov.PositiveDeterminantPath

@[expose] public section

noncomputable section

open Set Function Filter Metric Module Topology
open scoped ContDiff

namespace Novikov.WallSurgery

section Perturbation

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem injective_convex_of_norm_sub_lt {A B : E →L[ℝ] V}
    (h : ∀ X, X ≠ 0 → ‖B X - A X‖ < ‖A X‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Injective ((1 - t) • A + t • B) := by
  refine (injective_iff_map_eq_zero _).2 fun X hX => by_contra fun hX0 => ?_
  have hsum : A X + t • (B X - A X) = 0 := by
    rw [← hX, add_apply, smul_apply,
      smul_apply, sub_smul, one_smul, smul_sub]
    abel
  have hnorm : ‖A X‖ = t * ‖B X - A X‖ := by
    rw [← Real.norm_of_nonneg ht.1, ← norm_smul, ← norm_neg (t • _)]
    exact congrArg norm (eq_neg_of_add_eq_zero_left hsum)
  have hle : t * ‖B X - A X‖ ≤ ‖B X - A X‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
  linarith [h X hX0]

structure ImmersionFamily {C : Type*} [TopologicalSpace C] (r : ℕ∞) (F : C → E → V)
    (Ω : Set E) : Prop where
  contDiffOn : ∀ c, ContDiffOn ℝ r (F c) Ω
  injective_fderiv : ∀ c, ∀ x ∈ Ω, Injective (fderiv ℝ (F c) x)
  continuousOn : ContinuousOn (fun q : C × E => F q.1 q.2) (univ ×ˢ Ω)
  continuousOn_fderiv : ContinuousOn (fun q : C × E => fderiv ℝ (F q.1) q.2) (univ ×ˢ Ω)

variable {C : Type*} [TopologicalSpace C] {r : ℕ∞} {F G : C → E → V} {Ω : Set E} {p : E}

theorem ImmersionFamily.differentiableAt (hF : ImmersionFamily r F Ω) (hr : 1 ≤ r)
    (hΩ : IsOpen Ω) (c : C) {x : E} (hx : x ∈ Ω) : DifferentiableAt ℝ (F c) x :=
  ((hF.contDiffOn c).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
    (by exact_mod_cast (zero_lt_one.trans_le hr).ne')

theorem ImmersionFamily.continuousAt_fderiv (hF : ImmersionFamily r F Ω) (hΩ : IsOpen Ω)
    (c : C) {x : E} (hx : x ∈ Ω) :
    ContinuousAt (fun q : C × E => fderiv ℝ (F q.1) q.2) (c, x) :=
  hF.continuousOn_fderiv.continuousAt
    ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ c, hx⟩)

variable [CompactSpace C]

theorem eventually_norm_fderiv_sub_lt (hF : ImmersionFamily r F Ω)
    (hG : ImmersionFamily r G Ω) (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (hd : ∀ c, fderiv ℝ (F c) p = fderiv ℝ (G c) p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 p, ∀ c, ‖fderiv ℝ (F c) x - fderiv ℝ (G c) x‖ < ε := by
  have h : ∀ᶠ x in 𝓝 p, ∀ c ∈ (univ : Set C), ‖fderiv ℝ (F c) x - fderiv ℝ (G c) x‖ < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun c _ => ?_
    have hswap : ContinuousAt (fun z : E × C => (z.2, z.1)) (p, c) := by fun_prop
    have hc : ContinuousAt
        (fun z : E × C => ‖fderiv ℝ (F z.2) z.1 - fderiv ℝ (G z.2) z.1‖) (p, c) :=
      (((hF.continuousAt_fderiv hΩ c hp).comp_of_eq hswap rfl).sub
        ((hG.continuousAt_fderiv hΩ c hp).comp_of_eq hswap rfl)).norm
    exact hc.eventually_lt_const (by simpa [hd c] using hε)
  filter_upwards [h] with x hx c
  exact hx c (mem_univ c)

end Perturbation

section Cutoff

def radialStep (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 1)

theorem contDiff_radialStep {n : ℕ∞} : ContDiff ℝ n radialStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem radialStep_of_le {s : ℝ} (hs : s ≤ 1 / 3) : radialStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem radialStep_of_ge {s : ℝ} (hs : 2 / 3 ≤ s) : radialStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem radialStep_mem_Icc (s : ℝ) : radialStep s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem exists_lipschitzWith_radialStep : ∃ K, LipschitzWith K radialStep := by
  have hc : Continuous (deriv radialStep) :=
    (contDiff_radialStep (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hzero : ∀ s ∉ Icc (0 : ℝ) 1, deriv radialStep s = 0 := by
    intro s hs
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · have he : radialStep =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hs] with u hu
        exact radialStep_of_le (by linarith [mem_Iio.1 hu])
      rw [he.deriv_eq, deriv_const]
    · have he : radialStep =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        exact radialStep_of_ge (by linarith [mem_Ioi.1 hu])
      rw [he.deriv_eq, deriv_const]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨B.toNNReal, lipschitzWith_of_nnnorm_deriv_le
    ((contDiff_radialStep (n := 1)).differentiable one_ne_zero) fun s => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal B hB0]
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact hB s hs
  · rw [hzero s hs, norm_zero]
    exact hB0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : E} {δ : ℝ}

def radialCutoff (p : E) (δ : ℝ) (x : E) : ℝ := radialStep (‖x - p‖ / δ)

omit [InnerProductSpace ℝ E] in
theorem radialCutoff_eq_zero (hδ : 0 < δ) {x : E} (hx : ‖x - p‖ ≤ δ / 3) :
    radialCutoff p δ x = 0 :=
  radialStep_of_le (by rw [div_le_iff₀ hδ]; linarith)

omit [InnerProductSpace ℝ E] in
theorem radialCutoff_eq_one (hδ : 0 < δ) {x : E} (hx : δ ≤ ‖x - p‖) :
    radialCutoff p δ x = 1 :=
  radialStep_of_ge (by rw [le_div_iff₀ hδ]; linarith)

theorem contDiff_radialCutoff (hδ : 0 < δ) {n : ℕ∞} : ContDiff ℝ n (radialCutoff p δ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = p
  · subst hx
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x (show (0 : ℝ) < δ / 3 by positivity)] with y hy
    exact radialCutoff_eq_zero hδ (mem_ball_iff_norm.1 hy).le
  · exact contDiff_radialStep.contDiffAt.comp x
      (((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hx)).div_const δ)

theorem exists_norm_fderiv_radialCutoff_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : E) (δ : ℝ), 0 < δ → ∀ x, ‖fderiv ℝ (radialCutoff p δ) x‖ ≤ K / δ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_radialStep
  refine ⟨K + 1, by positivity, fun p δ hδ x => ?_⟩
  have hlip : LipschitzWith (K * (1 / δ).toNNReal) (radialCutoff p δ) := by
    refine hK.comp (LipschitzWith.of_dist_le_mul fun u v => ?_)
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← sub_div, abs_div, abs_of_pos hδ,
      dist_eq_norm, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  refine (norm_fderiv_le_of_lipschitz ℝ hlip).trans ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hδ.le

end Cutoff

section Disks

variable {k n : ℕ}

local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

def coordinateInclusion (k n : ℕ) : (𝔼 k) →L[ℝ] 𝔼 n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun j => if hj : j.val < k then x ⟨j.val, hj⟩ else 0
      map_add' := fun x y => by
        ext j
        by_cases hj : j.val < k <;> simp [hj]
      map_smul' := fun a x => by
        ext j
        by_cases hj : j.val < k <;> simp [hj] }

theorem coordinateInclusion_injective (h : k < n) : Injective (coordinateInclusion k n) := by
  intro x y he
  ext i
  have := congrArg (fun z : 𝔼 n => z ⟨i.val, i.isLt.trans h⟩) he
  simpa [coordinateInclusion, i.isLt] using this

theorem exists_positive_linearEquiv (h : k < n) {L M : (𝔼 k) →L[ℝ] 𝔼 n}
    (hL : Injective L) (hM : Injective M) :
    ∃ A : (𝔼 n) ≃ₗ[ℝ] 𝔼 n, 0 < LinearMap.det (A : (𝔼 n) →ₗ[ℝ] 𝔼 n) ∧ ∀ x, A (L x) = M x := by
  set P := LinearMap.range (L : (𝔼 k) →ₗ[ℝ] 𝔼 n)
  set Q := LinearMap.range (M : (𝔼 k) →ₗ[ℝ] 𝔼 n)
  have hP : finrank ℝ P = k := by
    rw [LinearMap.finrank_range_of_inj (f := (L : (𝔼 k) →ₗ[ℝ] 𝔼 n)) hL,
      finrank_euclideanSpace_fin]
  have hQ : finrank ℝ Q = k := by
    rw [LinearMap.finrank_range_of_inj (f := (M : (𝔼 k) →ₗ[ℝ] 𝔼 n)) hM,
      finrank_euclideanSpace_fin]
  have hPc := Submodule.finrank_add_finrank_orthogonal P
  have hQc := Submodule.finrank_add_finrank_orthogonal Q
  rw [finrank_euclideanSpace_fin] at hPc hQc
  set eL := LinearEquiv.ofInjective (L : (𝔼 k) →ₗ[ℝ] 𝔼 n) hL
  set eM := LinearEquiv.ofInjective (M : (𝔼 k) →ₗ[ℝ] 𝔼 n) hM
  set e₁ : P ≃ₗ[ℝ] Q := eL.symm.trans eM
  set e₂ : Pᗮ ≃ₗ[ℝ] Qᗮ := LinearEquiv.ofFinrankEq _ _ (by omega)
  set A := (P.prodEquivOfIsCompl Pᗮ (Submodule.isCompl_orthogonal P)).symm
    |>.trans (e₁.prodCongr e₂)
    |>.trans (Q.prodEquivOfIsCompl Qᗮ (Submodule.isCompl_orthogonal Q))
  have hA : ∀ x, A (L x) = M x := by
    intro x
    have hmem : L x ∈ P := ⟨x, rfl⟩
    have h1 : (P.prodEquivOfIsCompl Pᗮ
        (Submodule.isCompl_orthogonal P)).symm (L x) =
          (⟨L x, hmem⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left _ _ _ ⟨L x, hmem⟩
    have h2 : e₁ ⟨L x, hmem⟩ = eM x := by
      have : eL.symm ⟨L x, hmem⟩ = x := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      simp only [e₁, LinearEquiv.trans_apply, this]
    simp only [A, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, map_zero, h2,
      Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    rfl
  have hdet : LinearMap.det (A : (𝔼 n) →ₗ[ℝ] 𝔼 n) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  swap
  · exact ⟨A, hpos, hA⟩
  have hQne : Qᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hQc
    omega
  obtain ⟨e, he, he0⟩ := Qᗮ.exists_mem_ne_zero_of_ne_bot hQne
  set R := ((ℝ ∙ e)ᗮ).reflection
  have hR : ∀ x, R (M x) = M x := by
    intro x
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal (K := Q) ⟨x, rfl⟩ he
  have hRdet : LinearMap.det (R.toLinearEquiv : (𝔼 n) →ₗ[ℝ] 𝔼 n) = -1 := by
    have := Submodule.det_reflection ((ℝ ∙ e)ᗮ)
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he0, pow_one] at this
    exact this
  refine ⟨A.trans R.toLinearEquiv, ?_, fun x => ?_⟩
  · rw [LinearEquiv.coe_trans, LinearMap.det_comp, hRdet]
    linarith
  · rw [LinearEquiv.trans_apply, hA x]
    exact hR x

theorem exists_path_of_det_pos (B : (𝔼 n) ≃ₗ[ℝ] 𝔼 n)
    (hB : 0 < LinearMap.det (B : (𝔼 n) →ₗ[ℝ] 𝔼 n)) :
    ∃ A : ℝ → (𝔼 n) →L[ℝ] 𝔼 n, Continuous A ∧ A 0 = 1 ∧ (∀ t, Injective (A t)) ∧
      ∀ x, A 1 x = B x := by
  set Φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  set B' : (𝔼 n) →L[ℝ] 𝔼 n := LinearMap.toContinuousLinearMap (B : (𝔼 n) →ₗ[ℝ] 𝔼 n)
  have hBdet : 0 < (Φ.symm B').det := by
    have he : (Φ.symm B').det = LinearMap.det (B : (𝔼 n) →ₗ[ℝ] 𝔼 n) := by
      have h1 : Matrix.toEuclideanLin (Φ.symm B') = (B : (𝔼 n) →ₗ[ℝ] 𝔼 n) := by
        have h2 := Φ.apply_symm_apply B'
        exact LinearMap.ext fun x => DFunLike.congr_fun h2 x
      rw [← h1, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [he]
    exact hB
  obtain ⟨γ, hγ⟩ := joinedIn_one_of_det_pos (Φ.symm B') hBdet
  have hΦ : Continuous Φ :=
    (Φ.toAlgEquiv.toLinearEquiv.toLinearMap).continuous_of_finiteDimensional
  refine ⟨fun t => Φ (γ.extend t), hΦ.comp γ.continuous_extend, ?_, fun t => ?_, fun x => ?_⟩
  · simp only [γ.extend_zero, map_one]
  · have hmem : γ.extend t ∈ nonsingular (Fin n) := by
      have := γ.extend_range ▸ mem_range_self (f := γ.extend) t
      obtain ⟨s, hs⟩ := this
      exact hs ▸ hγ s
    have hunit : IsUnit (Φ (γ.extend t)) :=
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hmem)).map Φ
    exact (ContinuousLinearMap.isUnit_iff_bijective.1 hunit).injective
  · simp only [γ.extend_one, Φ.apply_symm_apply]
    rfl

theorem exists_path_linear (h : k < n) {L M : (𝔼 k) →L[ℝ] 𝔼 n}
    (hL : Injective L) (hM : Injective M) :
    ∃ A : ℝ → (𝔼 n) →L[ℝ] 𝔼 n, Continuous A ∧ A 0 = 1 ∧ (∀ t, Injective (A t)) ∧
      ∀ x, A 1 (L x) = M x := by
  obtain ⟨B, hB, hBL⟩ := exists_positive_linearEquiv h hL hM
  obtain ⟨A, hA, h0, hi, h1⟩ := exists_path_of_det_pos B hB
  exact ⟨A, hA, h0, hi, fun x => (h1 _).trans (hBL x)⟩

end Disks

end Novikov.WallSurgery
