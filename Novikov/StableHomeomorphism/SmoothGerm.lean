module

public import Novikov.StableHomeomorphism.Bounded
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

open Set Filter Topology Metric Matrix
open scoped ContDiff

namespace Novikov

variable {n : ℕ}

theorem norm_radialProjection_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x y : E) :
    ‖(r / max r ‖x‖) • x - (r / max r ‖y‖) • y‖ ≤ 2 * ‖x - y‖ := by
  have hx : 0 < max r ‖x‖ := hr.trans_le (le_max_left _ _)
  have hy : 0 < max r ‖y‖ := hr.trans_le (le_max_left _ _)
  have h1 : (r / max r ‖x‖) • x - (r / max r ‖y‖) • y =
      (r / max r ‖x‖) • (x - y) + (r / max r ‖x‖ - r / max r ‖y‖) • y := by module
  have h2 : ‖(r / max r ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hx.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx).mpr (le_max_left _ _))
  have h3 : ‖(r / max r ‖x‖ - r / max r ‖y‖) • y‖ ≤ ‖x - y‖ := by
    have h4 : r / max r ‖x‖ - r / max r ‖y‖ =
        r * (max r ‖y‖ - max r ‖x‖) / (max r ‖x‖ * max r ‖y‖) := by
      field_simp
    have h5 : |max r ‖y‖ - max r ‖x‖| ≤ ‖x - y‖ := by
      have h6 := abs_max_sub_max_le_abs ‖y‖ ‖x‖ r
      rw [max_comm ‖y‖, max_comm ‖x‖] at h6
      exact h6.trans ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev _ _))
    rw [norm_smul, Real.norm_eq_abs, h4, abs_div, abs_mul, abs_of_pos hr,
      abs_of_pos (mul_pos hx hy), div_mul_eq_mul_div, div_le_iff₀ (mul_pos hx hy)]
    calc r * |max r ‖y‖ - max r ‖x‖| * ‖y‖ ≤ max r ‖x‖ * ‖x - y‖ * max r ‖y‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = ‖x - y‖ * (max r ‖x‖ * max r ‖y‖) := by ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem exists_stableOrReflected_eqOn_of_contDiffOn [NeZero n]
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} (hf : ContDiffOn ℝ ∞ f s)
    (hs : IsOpen s) {x : Fin n → ℝ} (hx : x ∈ s) (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ A ∈ stableOrReflectedHomeomorphs n, ∃ U ⊆ s, IsOpen U ∧ x ∈ U ∧ EqOn f A U := by
  set L := fderiv ℝ f x with hL
  let Le : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofInjectiveEndo (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      hinj).toContinuousLinearEquiv
  have hLeL : (Le : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = L := ContinuousLinearMap.ext fun _ => rfl
  set N := ‖(Le.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖₊ with hN
  have hN0 : 0 < N := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have h1 : (Le.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = 0 := nnnorm_eq_zero.mp h
    have h2 : Le.symm (fun _ => 1) = 0 := by
      change (Le.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ => 1) = 0
      rw [h1]
      rfl
    have h3 := congrArg Le h2
    rw [Le.apply_symm_apply, map_zero] at h3
    exact one_ne_zero (congrFun h3 0)
  set ε : NNReal := N⁻¹ / 4 with hε
  have hε0 : 0 < ε := div_pos (inv_pos.mpr hN0) (by norm_num)
  have hcd : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hs.mem_nhds hx)
  have hstrict : HasStrictFDerivAt f L x :=
    hcd.hasStrictFDerivAt (by simp)
  obtain ⟨t, ht, happ⟩ := hstrict.approximates_deriv_on_nhds (c := ε) (Or.inr hε0)
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hs.mem_nhds hx))
  set δ : ℝ := r / 2 with hδ
  have hδ0 : 0 < δ := half_pos hr
  set ρ : (Fin n → ℝ) → (Fin n → ℝ) := fun y => x + (δ / max δ ‖y - x‖) • (y - x) with hρ
  have hρn : ∀ y, ‖ρ y - x‖ ≤ δ := by
    intro y
    have hm : 0 < max δ ‖y - x‖ := hδ0.trans_le (le_max_left _ _)
    rw [hρ]
    dsimp only
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hδ0.le hm.le),
      div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ0.le
  have hρt : ∀ y, ρ y ∈ t := fun y =>
    (hrt (mem_ball_iff_norm.mpr ((hρn y).trans_lt (half_lt_self hr)))).1
  have hρid : ∀ y, ‖y - x‖ ≤ δ → ρ y = y := by
    intro y hy
    rw [hρ]
    dsimp only
    rw [max_eq_left hy, div_self hδ0.ne', one_smul, add_sub_cancel]
  set g : (Fin n → ℝ) → (Fin n → ℝ) := fun y => f x + L (y - x) + (f (ρ y) - f x - L (ρ y - x))
    with hg
  have hlip : ∀ y z, ‖(g y - g z) - L (y - z)‖ ≤ 2 * ε * ‖y - z‖ := by
    intro y z
    have h1 : (g y - g z) - L (y - z) = f (ρ y) - f (ρ z) - L (ρ y - ρ z) := by
      rw [hg]
      dsimp only
      simp only [map_sub]
      abel
    have h2 : ‖ρ y - ρ z‖ ≤ 2 * ‖y - z‖ := by
      have h3 := norm_radialProjection_sub_le hδ0 (y - x) (z - x)
      rw [sub_sub_sub_cancel_right] at h3
      rw [hρ]
      dsimp only
      rwa [add_sub_add_left_eq_sub]
    rw [h1]
    refine (happ (ρ y) (hρt y) (ρ z) (hρt z)).trans ?_
    calc (ε : ℝ) * ‖ρ y - ρ z‖ ≤ ε * (2 * ‖y - z‖) := mul_le_mul_of_nonneg_left h2 ε.2
      _ = 2 * ε * ‖y - z‖ := by ring
  have happg : ApproximatesLinearOn g (Le : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) univ (2 * ε) := by
    intro y _ z _
    rw [hLeL]
    exact_mod_cast hlip y z
  have hcond : Subsingleton (Fin n → ℝ) ∨
      2 * ε < ‖(Le.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖₊⁻¹ := by
    refine Or.inr ?_
    rw [← hN, hε]
    have h1 : 2 * (N⁻¹ / 4) = N⁻¹ / 2 := by ring
    rw [h1]
    exact half_lt_self (inv_pos.mpr hN0)
  set H := happg.toHomeomorph g hcond with hH
  have hHg : ∀ y, H y = g y := fun _ => rfl
  set M := LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hM
  have hMv : ∀ y, M *ᵥ y = L y := fun y => by rw [hM, LinearMap.toMatrix'_mulVec]; rfl
  have hMdet : M.det ≠ 0 := by
    rw [hM, LinearMap.det_toMatrix']
    exact ((LinearMap.isUnit_iff_ker_eq_bot (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).mpr
      (LinearMap.ker_eq_bot.mpr hinj)).map LinearMap.det |>.ne_zero
  obtain ⟨g₁, -, hg₁⟩ := exists_mem_stableOrReflected_mulVec M hMdet
  set a : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := g₁.trans (Homeomorph.addRight (f x - L x)) with ha
  have haL : ∀ y, a y = f x + L (y - x) := by
    intro y
    change g₁ y + (f x - L x) = _
    rw [hg₁, hMv, map_sub]
    abel
  have haS : a ∈ stableOrReflectedHomeomorphs n :=
    mem_stableOrReflected_of_eqOn_affine M hMdet (f x - L x) isOpen_univ univ_nonempty
      fun y _ => by rw [haL, hMv, map_sub]; abel
  have hbdd : ∀ z, ‖(a.symm.trans H) z - z‖ ≤ ε * δ := by
    intro z
    set y := a.symm z with hy
    have hz : a y = z := a.apply_symm_apply z
    change ‖H y - z‖ ≤ _
    have h1 : H y - z = f (ρ y) - f x - L (ρ y - x) := by
      rw [hHg, ← hz, haL, hg]
      dsimp only
      abel
    rw [h1]
    have h2 := happ (ρ y) (hρt y) x (mem_of_mem_nhds ht)
    exact h2.trans (mul_le_mul_of_nonneg_left (hρn y) ε.2)
  have hst : IsStableHomeomorph (a.symm.trans H) := isStableHomeomorph_of_bounded _ hbdd
  have hHS : H ∈ stableOrReflectedHomeomorphs n := by
    have h1 : H = a.symm.trans H * a :=
      Homeomorph.ext fun y => by
        change H y = H (a.symm (a y))
        rw [a.symm_apply_apply]
    rw [h1]
    exact mul_mem ((le_sup_left : stableHomeomorphs (Fin n → ℝ) ≤
      stableOrReflectedHomeomorphs n) hst) haS
  refine ⟨H, hHS, ball x δ, fun y hy => ?_, isOpen_ball, mem_ball_self hδ0, fun y hy => ?_⟩
  · exact (hrt (ball_subset_ball (half_le_self hr.le) hy)).2
  · rw [hHg, hg]
    dsimp only
    rw [hρid y (mem_ball_iff_norm.mp hy).le]
    abel

end Novikov
