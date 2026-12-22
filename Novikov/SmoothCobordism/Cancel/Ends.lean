module

public import Novikov.SmoothCobordism.Cancel.Product
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Novikov.SmoothCobordism.Slide.Critical
import Novikov.SmoothCobordism.Uniqueness

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

theorem exists_speed {d A : ℝ} (hd : 0 < d) (hd4 : d < 1 / 4) (hA : 4 * d ^ 2 < A) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ s ≤ d, v s = s) ∧ (∀ s, 1 - d ≤ s → v s = 1 - s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, 0 < v s) ∧ ∫ s in (0 : ℝ)..1, v s = A := by
  set α : ℝ → ℝ := fun s => Real.smoothTransition ((2 * d - s) / d) with hα
  set β : ℝ → ℝ := fun s => α (1 - s) with hβ
  have hαs : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hβs : ContDiff ℝ ∞ β := hαs.comp (contDiff_const.sub contDiff_id)
  have α1 : ∀ s ≤ d, α s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith))
  have α0 : ∀ s, 2 * d ≤ s → α s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have αm : ∀ s, α s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have disj : ∀ s, α s + β s ≤ 1 := by
    intro s
    rcases le_total s (1 / 2) with h | h
    · have : β s = 0 := α0 _ (by linarith)
      rw [this, add_zero]
      exact (αm s).2
    · have : α s = 0 := α0 _ (by linarith)
      rw [this, zero_add]
      exact (αm _).2
  set P : ℝ → ℝ := fun s => α s * s + β s * (1 - s) with hP
  set Q : ℝ → ℝ := fun s => (1 - α s - β s) * (s * (1 - s)) with hQ
  have hPc : Continuous P := (hαs.continuous.mul continuous_id).add
    (hβs.continuous.mul (continuous_const.sub continuous_id))
  have hQc : Continuous Q := ((continuous_const.sub hαs.continuous).sub hβs.continuous).mul
    (continuous_id.mul (continuous_const.sub continuous_id))
  have half : ∫ s in (0 : ℝ)..1, α s * s ≤ 2 * d ^ 2 := by
    have hc : Continuous fun s => α s * s := hαs.continuous.mul continuous_id
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 * d)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h2 : ∫ s in (2 * d)..1, α s * s = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hs
      change α s * s = 0
      rw [α0 s hs.1, zero_mul]
    have h1 : ∫ s in (0 : ℝ)..(2 * d), α s * s ≤ ∫ s in (0 : ℝ)..(2 * d), s := by
      refine intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _) fun s hs => ?_
      exact mul_le_of_le_one_left hs.1 (αm s).2
    rw [integral_id] at h1
    rw [h2, add_zero]
    linarith
  have hPint : ∫ s in (0 : ℝ)..1, P s ≤ 4 * d ^ 2 := by
    have c1 : Continuous fun s => α s * s := hαs.continuous.mul continuous_id
    have c2 : Continuous fun s => β s * (1 - s) :=
      hβs.continuous.mul (continuous_const.sub continuous_id)
    have e : ∫ s in (0 : ℝ)..1, β s * (1 - s) = ∫ s in (0 : ℝ)..1, α s * s := by
      have := intervalIntegral.integral_comp_sub_left (fun s => α s * s) (1 : ℝ) (a := 0) (b := 1)
      rw [sub_self, sub_zero] at this
      exact this
    rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), e]
    linarith
  have hQpos : 0 < ∫ s in (0 : ℝ)..1, Q s := by
    refine intervalIntegral.integral_pos zero_lt_one hQc.continuousOn (fun s hs => ?_)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · have := disj s
      exact mul_nonneg (by linarith) (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2))
    · have a : α (1 / 2) = 0 := α0 _ (by linarith)
      have b : β (1 / 2) = 0 := α0 _ (by linarith)
      change 0 < (1 - α (1 / 2) - β (1 / 2)) * (1 / 2 * (1 - 1 / 2))
      rw [a, b]
      norm_num
  set C := (A - ∫ s in (0 : ℝ)..1, P s) / ∫ s in (0 : ℝ)..1, Q s with hC
  have hC0 : 0 < C := div_pos (by linarith) hQpos
  refine ⟨fun s => P s + C * Q s, ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · exact ((hαs.mul contDiff_id).add (hβs.mul (contDiff_const.sub contDiff_id))).add
      (contDiff_const.mul (((contDiff_const.sub hαs).sub hβs).mul
        (contDiff_id.mul (contDiff_const.sub contDiff_id))))
  · have a : α s = 1 := α1 s hs
    have b : β s = 0 := α0 _ (by linarith)
    change α s * s + β s * (1 - s) + C * ((1 - α s - β s) * (s * (1 - s))) = s
    rw [a, b]
    ring
  · have a : α s = 0 := α0 _ (by linarith)
    have b : β s = 1 := α1 _ (by linarith)
    change α s * s + β s * (1 - s) + C * ((1 - α s - β s) * (s * (1 - s))) = 1 - s
    rw [a, b]
    ring
  · have h1 := disj s
    have ha := (αm s).1
    have hb : 0 ≤ β s := (αm _).1
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hq : 0 < s * (1 - s) := mul_pos hs.1 hs1
    change 0 < α s * s + β s * (1 - s) + C * ((1 - α s - β s) * (s * (1 - s)))
    rcases lt_or_ge (α s + β s) 1 with h | h
    · have : 0 < C * ((1 - α s - β s) * (s * (1 - s))) :=
        mul_pos hC0 (mul_pos (by linarith) hq)
      have := mul_nonneg ha hs.1.le
      have := mul_nonneg hb hs1.le
      linarith
    · have e : 1 - α s - β s = 0 := by linarith
      rw [e, zero_mul, mul_zero, add_zero]
      rcases ha.lt_or_eq with h' | h'
      · exact add_pos_of_pos_of_nonneg (mul_pos h' hs.1) (mul_nonneg hb hs1.le)
      · rw [← h', zero_mul, zero_add]
        exact mul_pos (by linarith) hs1
  · rw [intervalIntegral.integral_add (hPc.intervalIntegrable _ _)
      ((show Continuous fun s => C * Q s from continuous_const.mul hQc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hC, div_mul_cancel₀ _ hQpos.ne']
    ring

theorem exists_split {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) (hu : ‖u‖ = 1) :
    ∃ R : (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      (∀ w, ‖R w‖ ^ 2 = w.1 ^ 2 + ‖w.2‖ ^ 2) ∧ ∀ s : ℝ, R (s, 0) = s • u := by
  set K := (ℝ ∙ u)ᗮ with hK
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hKd : finrank ℝ K = m := Submodule.finrank_orthogonal_span_singleton (n := m) hu0
  set e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] K :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hKd)).repr.symm
  set R₀ : (ℝ × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (LinearMap.fst ℝ ℝ _).smulRight u +
      (K.subtype.comp e.toLinearEquiv.toLinearMap).comp (LinearMap.snd ℝ ℝ _)
  have hval : ∀ w, R₀ w = w.1 • u + (e w.2 : EuclideanSpace ℝ (Fin (m + 1))) := fun _ => rfl
  have hnorm : ∀ w, ‖R₀ w‖ ^ 2 = w.1 ^ 2 + ‖w.2‖ ^ 2 := by
    intro w
    have horth : inner ℝ (w.1 • u) (e w.2 : EuclideanSpace ℝ (Fin (m + 1))) = (0 : ℝ) := by
      rw [real_inner_smul_left]
      have := (e w.2).2 u (Submodule.mem_span_singleton_self u)
      rw [this, mul_zero]
    rw [hval, norm_add_sq_real, horth, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      show ‖(e w.2 : EuclideanSpace ℝ (Fin (m + 1)))‖ = ‖w.2‖ from e.norm_map _]
    ring
  have hinj : Injective R₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := hnorm w
    rw [hw, norm_zero] at h
    have h1 : w.1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖w.2‖]) (sq_nonneg _)
    have h2 : ‖w.2‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg w.1]) (sq_nonneg _)
    exact Prod.ext (sq_eq_zero_iff.mp h1) (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  have hdim : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      add_comm]
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq R₀ hinj hdim).toContinuousLinearEquiv, hnorm,
    fun s => ?_⟩
  change R₀ (s, 0) = s • u
  rw [hval]
  change s • u + (e 0 : EuclideanSpace ℝ (Fin (m + 1))) = s • u
  rw [map_zero, ZeroMemClass.coe_zero, add_zero]

theorem exists_isometry_det (n : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hn : n = 0 → ε = 1) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        ε := by
  rcases hε with rfl | rfl
  · exact ⟨LinearIsometryEquiv.refl ℝ _, LinearMap.det_id⟩
  have hn0 : n ≠ 0 := fun h => by
    have := hn h
    norm_num at this
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn0⟩ 1
  have hv : v ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_zero, PiLp.norm_single, norm_one] at this
    exact one_ne_zero this
  refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_⟩
  refine (Submodule.det_reflection (ℝ ∙ v)ᗮ).trans ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]

theorem det_block_inverse {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (M N : P × Q →ₗ[ℝ] P × Q) (h : M.comp N = LinearMap.id) :
    LinearMap.det ((LinearMap.fst ℝ P Q).comp (N.comp (LinearMap.inl ℝ P Q))) * LinearMap.det M =
      LinearMap.det ((LinearMap.snd ℝ P Q).comp (M.comp (LinearMap.inr ℝ P Q))) := by
  set A := (LinearMap.fst ℝ P Q).comp (N.comp (LinearMap.inl ℝ P Q)) with hA
  set C := (LinearMap.snd ℝ P Q).comp (N.comp (LinearMap.inl ℝ P Q)) with hC
  set B := (LinearMap.fst ℝ P Q).comp (M.comp (LinearMap.inr ℝ P Q)) with hB
  set D := (LinearMap.snd ℝ P Q).comp (M.comp (LinearMap.inr ℝ P Q)) with hD
  set b := finBasis ℝ P
  set b' := finBasis ℝ Q
  set K : P × Q →ₗ[ℝ] P × Q :=
    (N.comp ((LinearMap.inl ℝ P Q).comp (LinearMap.fst ℝ P Q))) +
      (LinearMap.inr ℝ P Q).comp (LinearMap.snd ℝ P Q)
  have hK : ∀ w, K w = (A w.1, C w.1 + w.2) := by
    intro w
    refine Prod.ext ?_ ?_
    · change (N (w.1, 0)).1 + 0 = (N (w.1, 0)).1
      rw [add_zero]
    · rfl
  have hMK : ∀ w, M (K w) = (w.1 + B w.2, D w.2) := by
    intro w
    have e : K w = N (w.1, 0) + (0, w.2) := rfl
    have e' : M (N (w.1, 0)) = (w.1, 0) := by
      have := LinearMap.congr_fun h (w.1, 0)
      exact this
    rw [e, map_add, e']
    refine Prod.ext rfl ?_
    change (0 : Q) + (M (0, w.2)).2 = (M (0, w.2)).2
    rw [zero_add]
  have dK : LinearMap.det K = LinearMap.det A := by
    have e : LinearMap.toMatrix (b.prod b') (b.prod b') K =
        Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (LinearMap.toMatrix b b' C) 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [LinearMap.toMatrix_apply, hK, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [← LinearMap.det_toMatrix (b.prod b') K, e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one, LinearMap.det_toMatrix]
  have dMK : LinearMap.det (M.comp K) = LinearMap.det D := by
    have e : LinearMap.toMatrix (b.prod b') (b.prod b') (M.comp K) =
        Matrix.fromBlocks 1 (LinearMap.toMatrix b' b B) 0 (LinearMap.toMatrix b' b' D) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [LinearMap.toMatrix_apply, hMK, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [← LinearMap.det_toMatrix (b.prod b') (M.comp K), e, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul, LinearMap.det_toMatrix]
  rw [LinearMap.det_comp, dK] at dMK
  rw [mul_comm]
  exact dMK

section Charts

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

open RelativeCobordism.MorseFunction.GradientLikeField in
theorem exists_normal_chart (ξ : f.GradientLikeField) {r : c.total} (hr : r ∈ f.criticalPoints)
    {i j : ℕ} (hi : ξ.index r hr = i) (hij : i + j = k + 2) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j)))
      (ψ : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) → c.total),
      IsOpen D ∧ 0 ∈ D ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j))
        (cobordismModel (k + 1)) ∞ ψ D ∧ InjOn ψ D ∧
      (∀ z ∈ D, (show EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) →L[ℝ]
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j))
          (cobordismModel (k + 1)) ψ z).IsInvertible) ∧
      ψ 0 = r ∧ (∀ z ∈ D, f (ψ z) = f r - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∧
      ∀ z ∈ D, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j))
        (cobordismModel (k + 1)) ψ z ((-z.1, z.2) :
          EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j)) = ξ.toFun (ψ z) := by
  obtain ⟨C⟩ := ξ.criticalChart r hr
  have h1 : C.index = i := (CriticalChart.index_eq_index ξ C hr).trans hi
  have h2 : k + 2 - C.index = j := by omega
  obtain ⟨idx, _, dom, h0, tf, emb, az, val, fld⟩ := C
  change idx = i at h1
  change k + 2 - idx = j at h2
  subst h1 h2
  classical
  set ψ : EuclideanSpace ℝ (Fin idx) × EuclideanSpace ℝ (Fin (k + 2 - idx)) → c.total :=
    fun z => if h : z ∈ dom then tf ⟨z, h⟩ else r with hψ
  have hcomp : (ψ ∘ Subtype.val : dom → c.total) = tf := by
    funext z
    exact dite_eq_left z.2
  have hsm : ∀ z ∈ (dom : Set (EuclideanSpace ℝ (Fin idx) ×
      EuclideanSpace ℝ (Fin (k + 2 - idx)))), ContMDiffAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin idx) × EuclideanSpace ℝ (Fin (k + 2 - idx)))
      (cobordismModel (k + 1)) ∞ ψ z := by
    intro z hz
    refine (contMDiffAt_subtype_iff (U := dom) (x := ⟨z, hz⟩)).mp ?_
    change ContMDiffAt _ _ ∞ (ψ ∘ Subtype.val : dom → c.total) ⟨z, hz⟩
    rw [hcomp]
    exact emb.isLocalDiffeomorph.contMDiff _
  have hd : ∀ (z) (hz : z ∈ dom),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin idx) × EuclideanSpace ℝ (Fin (k + 2 - idx)))
        (cobordismModel (k + 1)) ψ z =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin idx) × EuclideanSpace ℝ (Fin (k + 2 - idx)))
        (cobordismModel (k + 1)) tf ⟨z, hz⟩ := by
    intro z hz
    have hv := RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val dom ⟨z, hz⟩
    have hψd := ((hsm z hz).mdifferentiableAt (by simp)).hasMFDerivAt
    have h := (hψd.comp (⟨z, hz⟩ : dom) hv).mfderiv
    rw [hcomp] at h
    exact h.symm
  refine ⟨dom, ψ, dom.isOpen, h0, fun z hz => (hsm z hz).contMDiffWithinAt,
    fun z hz z' hz' h => ?_, fun z hz => ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have e : tf ⟨z, hz⟩ = tf ⟨z', hz'⟩ := by
      rw [← hcomp]
      exact h
    exact congrArg Subtype.val (emb.isOpenEmbedding.injective e)
  · rw [hd z hz]
    exact (emb.isLocalDiffeomorph ⟨z, hz⟩).isInvertible_mfderiv (by simp)
  · exact (dite_eq_left h0).trans az
  · rw [show ψ z = tf ⟨z, hz⟩ from dite_eq_left hz]
    exact val ⟨z, hz⟩
  · rw [hd z hz, show ψ z = tf ⟨z, hz⟩ from dite_eq_left hz]
    exact fld ⟨z, hz⟩

theorem exists_chart_tail {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {D : Set (E₁ × E₂)} {ψ : E₁ × E₂ → c.total} (hD : IsOpen D)
    (h0 : 0 ∈ D)
    (hψ : ContMDiffOn 𝓘(ℝ, E₁ × E₂) (cobordismModel (k + 1)) ∞ ψ D) (hinj : InjOn ψ D)
    (hinv : ∀ z ∈ D, (show E₁ × E₂ →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, E₁ × E₂) (cobordismModel (k + 1)) ψ z).IsInvertible)
    {X : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    (hX : ∀ z ∈ D, mfderiv 𝓘(ℝ, E₁ × E₂) (cobordismModel (k + 1)) ψ z
      ((-z.1, z.2) : E₁ × E₂) = X (ψ z))
    {γ : ℝ → c.total} (hγ : IsMIntegralCurveOn γ X (Iic 0))
    (hlim : Tendsto γ atBot (𝓝 (ψ 0))) {r : ℝ} (hr : 0 < r) (hrD : closedBall 0 r ⊆ D) :
    ∃ t₀ < (0 : ℝ), ∃ ζ : E₂, ‖ζ‖ < r ∧ ∀ t ≤ t₀, γ t = ψ (0, Real.exp (t - t₀) • ζ) := by
  have : CompleteSpace E₁ := FiniteDimensional.complete ℝ E₁
  have : CompleteSpace E₂ := FiniteDimensional.complete ℝ E₂
  have hballD : ball (0 : E₁ × E₂) r ⊆ D := ball_subset_closedBall.trans hrD
  have hsm : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, E₁ × E₂) (cobordismModel (k + 1)) ∞ ψ z := fun z hz =>
    hψ.contMDiffAt (hD.mem_nhds hz)
  have himg : ψ '' ball 0 r ∈ 𝓝 (ψ 0) :=
    image_mem_nhds_of_isInvertible isOpen_ball (mem_ball_self hr) (hsm 0 h0) (hinv 0 h0)
      (ball_mem_nhds _ hr)
  have hopen : IsOpen (ψ '' ball 0 r) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact image_mem_nhds_of_isInvertible isOpen_ball hz (hsm z (hballD hz)) (hinv z (hballD hz))
      (isOpen_ball.mem_nhds hz)
  obtain ⟨t₁, ht₁⟩ := eventually_atBot.mp (hlim.eventually himg)
  set t₀ := min t₁ (-1) with ht₀
  have ht₀0 : t₀ < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hin : ∀ t ≤ t₀, γ t ∈ ψ '' ball 0 r := fun t ht => ht₁ t (ht.trans (min_le_left _ _))
  set z : ℝ → E₁ × E₂ := fun t => invFunOn ψ (ball 0 r) (γ t)
  have hz : ∀ t ≤ t₀, z t ∈ ball (0 : E₁ × E₂) r ∧ ψ (z t) = γ t := fun t ht =>
    ⟨invFunOn_mem (hin t ht), invFunOn_eq (hin t ht)⟩
  have hzd : ∀ t ≤ t₀, HasDerivAt z (-(z t).1, (z t).2) t := by
    intro t ht
    have ht0 : t < 0 := lt_of_le_of_lt ht ht₀0
    have hmem := hz t ht
    have hγd : HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))) :=
      (hγ t ht0.le).hasMFDerivAt (Iic_mem_nhds ht0)
    have hιs := contMDiffAt_invFunOn_of_isInvertible isOpen_ball (hinj.mono hballD) hmem.1
      (hsm _ (hballD hmem.1)) (hinv _ (hballD hmem.1))
    rw [hmem.2] at hιs
    have hzm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E₁ × E₂) z t :=
      (hιs.mdifferentiableAt (by simp)).comp t hγd.mdifferentiableAt
    have hψm : MDifferentiableAt 𝓘(ℝ, E₁ × E₂) (cobordismModel (k + 1)) ψ (z t) :=
      (hsm _ (hballD hmem.1)).mdifferentiableAt (by simp)
    have hev : (ψ ∘ z) =ᶠ[𝓝 t] γ := by
      have hc : ContinuousAt γ t := hγd.continuousAt
      filter_upwards [hc.preimage_mem_nhds (hopen.mem_nhds (hin t ht))] with t' ht'
      exact invFunOn_eq ht'
    have hcomp := (hψm.hasMFDerivAt.comp t hzm.hasMFDerivAt).congr_of_eventuallyEq hev.symm
    have h1 := DFunLike.congr_fun (hasMFDerivAt_unique hcomp hγd) (1 : ℝ)
    have hud : HasDerivAt z (mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₂) z t (1 : ℝ)) t := by
      have h : HasFDerivAt (𝕜 := ℝ) z
          (show ℝ →L[ℝ] E₁ × E₂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₂) z t) t :=
        hasMFDerivAt_iff_hasFDerivAt.mp hzm.hasMFDerivAt
      exact h.hasDerivAt
    refine hud.congr_deriv ?_
    obtain ⟨e, he⟩ := hinv _ (hballD hmem.1)
    have hin' : Injective (show E₁ × E₂ →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, E₁ × E₂) (cobordismModel (k + 1)) ψ (z t)) := by
      intro a b hab
      have e' := DFunLike.congr_fun he
      exact e.injective ((e' a).trans (hab.trans (e' b).symm))
    refine hin' ?_
    change mfderiv 𝓘(ℝ, E₁ × E₂) (cobordismModel (k + 1)) ψ (z t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₂) z t (1 : ℝ)) =
      mfderiv 𝓘(ℝ, E₁ × E₂) (cobordismModel (k + 1)) ψ (z t)
        ((-(z t).1, (z t).2) : E₁ × E₂)
    refine h1.trans ?_
    rw [hX _ (hballD hmem.1)]
    have key : ∀ y, y = γ t → (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)) (1 : ℝ)) =
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from X y) := by
      rintro y rfl
      change (1 : ℝ) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from X (γ t)) = _
      rw [one_smul]
    exact key _ hmem.2
  have h1d : ∀ t ≤ t₀, HasDerivAt (fun t => (z t).1) (-(z t).1) t := fun t ht =>
    (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt t (hzd t ht)
  have h2d : ∀ t ≤ t₀, HasDerivAt (fun t => (z t).2) (z t).2 t := fun t ht => by
    have h := (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt t (hzd t ht)
    exact h
  have hz1 : ∀ t ≤ t₀, (z t).1 = 0 := by
    intro t ht
    have hw : ∀ s, 0 ≤ s → HasDerivAt (fun s => (z (t₀ - s)).1) ((1 : ℝ) • (z (t₀ - s)).1) s := by
      intro s hs
      have hsub : HasDerivAt (fun s : ℝ => t₀ - s) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t₀
      refine ((h1d (t₀ - s) (by linarith)).scomp s hsub).congr_deriv ?_
      rw [neg_one_smul, neg_neg, one_smul]
    have := eq_zero_of_hasDerivAt_norm_sq (w := fun s => (z (t₀ - s)).1) (a := fun _ => 1)
      (a₀ := 1) (C := r) one_pos (fun _ _ => le_rfl) hw (fun s hs =>
        (norm_fst_le _).trans (mem_ball_zero_iff.mp (hz _ (by linarith)).1).le)
      (t₁ := t₀ - t) (sub_nonneg.mpr ht)
    simpa only [sub_sub_cancel] using this
  have hz2 : ∀ t ≤ t₀, (z t).2 = Real.exp (t - t₀) • (z t₀).2 := by
    intro t ht
    set g : ℝ → E₂ := fun s => Real.exp (-(s - t₀)) • (z s).2
    have hg : ∀ s ≤ t₀, HasDerivAt g 0 s := by
      intro s hs
      have he : HasDerivAt (fun s : ℝ => Real.exp (-(s - t₀))) (-Real.exp (-(s - t₀))) s := by
        have := (((hasDerivAt_id s).sub_const t₀).neg).exp
        simpa using this
      refine (he.smul (h2d s hs)).congr_deriv ?_
      rw [neg_smul, add_neg_cancel]
    have := (convex_Iic t₀).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (f' := fun _ => 0) (C := 0) (fun s hs => (hg s hs).hasDerivWithinAt)
      (fun _ _ => by rw [norm_zero]) (show t₀ ∈ Iic t₀ from le_rfl) ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    have e0 : g t₀ = (z t₀).2 := by
      change Real.exp (-(t₀ - t₀)) • (z t₀).2 = _
      rw [sub_self, neg_zero, Real.exp_zero, one_smul]
    rw [e0] at this
    rw [← this]
    change (z t).2 = Real.exp (t - t₀) • (Real.exp (-(t - t₀)) • (z t).2)
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨t₀, ht₀0, (z t₀).2,
    (norm_snd_le _).trans_lt (mem_ball_zero_iff.mp (hz t₀ le_rfl).1), fun t ht => ?_⟩
  rw [← (hz t ht).2, ← hz2 t ht, ← hz1 t ht]

end Charts

end Novikov.SmoothCobordism.Cancel
