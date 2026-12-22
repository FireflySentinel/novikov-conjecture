module

public import Novikov.WallSurgery.Immersion.Smale.Covering

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ}

def sheet (F : 𝔼 k → 𝔼 n) (T : 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n) (Δ U : 𝔼 k → 𝔼 n) (t₀ M : ℝ)
    (y : 𝔼 k) : 𝔼 n :=
  F y + cutoffAlpha t₀ ‖y‖ •
      (T y (F y - F (retraction y)) - (F y - F (retraction y)) + Δ y) +
    (cutoffBeta t₀ ‖y‖ * M) • U y

theorem sheet_of_le {F : 𝔼 k → 𝔼 n} {T : 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n} {Δ U : 𝔼 k → 𝔼 n}
    {t₀ M : ℝ} (h₀ : t₀ < 1) {y : 𝔼 k} (hy : ‖y‖ ≤ t₀) : sheet F T Δ U t₀ M y = F y := by
  have h1 : ‖y‖ ≤ innerPoint t₀ := by
    rw [innerPoint]
    linarith
  rw [sheet, cutoffAlpha_of_le h₀ h1, cutoffBeta_of_le h₀ hy, zero_smul, zero_mul, zero_smul,
    add_zero, add_zero]

theorem sheet_smul {F : 𝔼 k → 𝔼 n} {T : 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n} {Δ U : 𝔼 k → 𝔼 n}
    {t₀ M : ℝ} (hT : ∀ y ≠ 0, T y = T (retraction y)) (hΔ : ∀ y ≠ 0, Δ y = Δ (retraction y))
    (hU : ∀ y ≠ 0, U y = U (retraction y)) {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) {s : ℝ}
    (hs : 0 < s) :
    sheet F T Δ U t₀ M (s • x) = F (s • x) +
      cutoffAlpha t₀ s • (T x (F (s • x) - F x) - (F (s • x) - F x) + Δ x) +
      (cutoffBeta t₀ s * M) • U x := by
  have h0 : s • x ≠ 0 := smul_ne_zero hs.ne' (sphere_ne_zero hx)
  rw [sheet, norm_smul_sphere hx hs, hT _ h0, hΔ _ h0, hU _ h0, retraction_smul hx hs]

theorem hasDerivAt_sheet {F : 𝔼 k → 𝔼 n} {T : 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n} {Δ U : 𝔼 k → 𝔼 n}
    {t₀ M : ℝ} (hF : Differentiable ℝ F) (hT : ∀ y ≠ 0, T y = T (retraction y))
    (hΔ : ∀ y ≠ 0, Δ y = Δ (retraction y)) (hU : ∀ y ≠ 0, U y = U (retraction y)) {x : 𝔼 k}
    (hx : x ∈ sphere (0 : 𝔼 k) 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => sheet F T Δ U t₀ M (s • x))
      (fderiv ℝ F (r • x) x +
        (cutoffAlpha t₀ r • (T x (fderiv ℝ F (r • x) x) - fderiv ℝ F (r • x) x) +
          deriv (cutoffAlpha t₀) r • (T x (F (r • x) - F x) - (F (r • x) - F x) + Δ x)) +
        (deriv (cutoffBeta t₀) r * M) • U x) r := by
  have hFr : HasDerivAt (fun s : ℝ => F (s • x)) (fderiv ℝ F (r • x) x) r := by
    have h := (hF (r • x)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const x)
    rwa [one_smul] at h
  have hα : HasDerivAt (cutoffAlpha t₀) (deriv (cutoffAlpha t₀) r) r :=
    (contDiff_cutoffAlpha.differentiable (by simp) r).hasDerivAt
  have hβ : HasDerivAt (cutoffBeta t₀) (deriv (cutoffBeta t₀) r) r :=
    (contDiff_cutoffBeta.differentiable (by simp) r).hasDerivAt
  have hW := hFr.sub_const (F x)
  have hV := (((T x).hasFDerivAt.comp_hasDerivAt r hW).sub hW).add_const (Δ x)
  have h := (hFr.add (hα.smul hV)).add ((hβ.mul_const M).smul_const (U x))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact sheet_smul hT hΔ hU hx hs

theorem fderiv_sheet_radial {F : 𝔼 k → 𝔼 n} {T : 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n} {Δ U : 𝔼 k → 𝔼 n}
    {t₀ M : ℝ} (hF : Differentiable ℝ F) (hT : ∀ y ≠ 0, T y = T (retraction y))
    (hΔ : ∀ y ≠ 0, Δ y = Δ (retraction y)) (hU : ∀ y ≠ 0, U y = U (retraction y))
    (hG : Differentiable ℝ (sheet F T Δ U t₀ M)) {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1)
    {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (sheet F T Δ U t₀ M) (r • x) x = fderiv ℝ F (r • x) x +
      (cutoffAlpha t₀ r • (T x (fderiv ℝ F (r • x) x) - fderiv ℝ F (r • x) x) +
        deriv (cutoffAlpha t₀) r • (T x (F (r • x) - F x) - (F (r • x) - F x) + Δ x)) +
      (deriv (cutoffBeta t₀) r * M) • U x := by
  have h1 : HasDerivAt (fun s : ℝ => sheet F T Δ U t₀ M (s • x))
      (fderiv ℝ (sheet F T Δ U t₀ M) (r • x) x) r := by
    have h := (hG (r • x)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const x)
    rwa [one_smul] at h
  exact h1.unique (hasDerivAt_sheet hF hT hΔ hU hx hr)

theorem fderiv_sheet_tangent {F : 𝔼 k → 𝔼 n} {T : 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n} {Δ U : 𝔼 k → 𝔼 n}
    {t₀ M : ℝ} (hF : Differentiable ℝ F) (hT : ∀ y ≠ 0, T y = T (retraction y))
    (hΔ : ∀ y ≠ 0, Δ y = Δ (retraction y)) (hU : ∀ y ≠ 0, U y = U (retraction y))
    (hTd : ∀ y ≠ 0, DifferentiableAt ℝ T y) (hΔd : ∀ y ≠ 0, DifferentiableAt ℝ Δ y)
    (hUd : ∀ y ≠ 0, DifferentiableAt ℝ U y) {x w : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1)
    (hw : inner ℝ x w = (0 : ℝ)) {r : ℝ} (hr : 0 < r) :
    r • fderiv ℝ (sheet F T Δ U t₀ M) (r • x) w =
      r • fderiv ℝ F (r • x) w +
        cutoffAlpha t₀ r • (fderiv ℝ T x w (F (r • x) - F x) +
          T x (r • fderiv ℝ F (r • x) w - fderiv ℝ F x w) -
          (r • fderiv ℝ F (r • x) w - fderiv ℝ F x w) + fderiv ℝ Δ x w) +
        (cutoffBeta t₀ r * M) • fderiv ℝ U x w := by
  set y := r • x with hy
  have hx0 := sphere_ne_zero hx
  have hy0 : y ≠ 0 := smul_ne_zero hr.ne' hx0
  have hny : ‖y‖ = r := norm_smul_sphere hx hr
  have hry : retraction y = x := retraction_smul hx hr
  have hyw : inner ℝ y w = (0 : ℝ) := by rw [hy, real_inner_smul_left, hw, mul_zero]
  have hnorm : HasFDerivAt (fun z : 𝔼 k => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y :=
    hasFDerivAt_norm_of_ne hy0
  have hα := ((contDiff_cutoffAlpha (t₀ := t₀)).differentiable (by simp) ‖y‖).hasDerivAt
    |>.comp_hasFDerivAt y hnorm
  have hβ := ((contDiff_cutoffBeta (t₀ := t₀)).differentiable (by simp) ‖y‖).hasDerivAt
    |>.comp_hasFDerivAt y hnorm
  have hFr : ∀ z ≠ (0 : 𝔼 k), F (retraction z) = F (retraction (retraction z)) := fun z hz => by
    rw [retraction_of_mem (mem_sphere_zero_iff_norm.2 (norm_retraction hz))]
  have hFrd : ∀ z ≠ (0 : 𝔼 k), DifferentiableAt ℝ (F ∘ retraction) z := fun z hz =>
    (hF _).comp z ((contDiffAt_retraction hz).differentiableAt (by simp))
  have hFrx : fderiv ℝ (F ∘ retraction) x w = fderiv ℝ F x w := by
    rw [fderiv_comp _ (hF _) ((contDiffAt_retraction hx0).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, retraction_of_mem hx,
      fderiv_retraction_of_inner_eq_zero hx0 hw, mem_sphere_zero_iff_norm.1 hx, inv_one, one_smul]
  have hFry : fderiv ℝ (F ∘ retraction) y w = r⁻¹ • fderiv ℝ F x w := by
    rw [hy, fderiv_homogeneous (f := F ∘ retraction) hFr hx (hFrd x hx0) hr hw, hFrx]
  have hTy : fderiv ℝ T y w = r⁻¹ • fderiv ℝ T x w :=
    fderiv_homogeneous hT hx (hTd x hx0) hr hw
  have hΔy : fderiv ℝ Δ y w = r⁻¹ • fderiv ℝ Δ x w :=
    fderiv_homogeneous hΔ hx (hΔd x hx0) hr hw
  have hUy : fderiv ℝ U y w = r⁻¹ • fderiv ℝ U x w :=
    fderiv_homogeneous hU hx (hUd x hx0) hr hw
  have hW := (hF y).hasFDerivAt.sub (hFrd y hy0).hasFDerivAt
  have hV := (((hTd y hy0).hasFDerivAt.clm_apply hW).sub hW).add (hΔd y hy0).hasFDerivAt
  have h := ((hF y).hasFDerivAt.add (hα.smul hV)).add ((hβ.mul_const M).smul
    (hUd y hy0).hasFDerivAt)
  have hs : HasFDerivAt (sheet F T Δ U t₀ M) _ y := h
  rw [hs.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply, hyw,
    smul_zero, zero_smul, add_zero, Pi.sub_apply, comp_apply, hFry, hTy, hΔy, hUy, hny, hry]
  have hTx : T y = T x := by rw [hT y hy0, hry]
  rw [hTx]
  simp only [smul_add, smul_sub, map_sub, map_smul, smul_smul]
  have h3 : r * (cutoffBeta t₀ r * M * r⁻¹) = cutoffBeta t₀ r * M := by field_simp
  rw [h3]
  match_scalars <;> field_simp

theorem injective_fderiv_sheet {F : 𝔼 k → 𝔼 n} {T : 𝔼 k → 𝔼 n →L[ℝ] 𝔼 n} {Δ U : 𝔼 k → 𝔼 n}
    {t₀ M c η κ K CE Cu r : ℝ} {x : 𝔼 k} {a₁ : 𝔼 n} {D₀ D₁ : 𝔼 k →L[ℝ] 𝔼 n}
    (hF : Differentiable ℝ F) (hT : ∀ y ≠ 0, T y = T (retraction y))
    (hΔ : ∀ y ≠ 0, Δ y = Δ (retraction y)) (hU : ∀ y ≠ 0, U y = U (retraction y))
    (hTd : ∀ y ≠ 0, DifferentiableAt ℝ T y) (hΔd : ∀ y ≠ 0, DifferentiableAt ℝ Δ y)
    (hUd : ∀ y ≠ 0, DifferentiableAt ℝ U y)
    (hG : Differentiable ℝ (sheet F T Δ U t₀ M)) (hx : x ∈ sphere (0 : 𝔼 k) 1)
    (ht₀ : t₀ < 1) (ht₀h : 1 / 2 ≤ t₀) (hr : r ∈ Icc t₀ 1) (hc : 0 < c) (hη : η = c / 100)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 100) (hκK : κ * (K + η) ≤ η) (hK : 0 ≤ K) (hCE : 0 ≤ CE)
    (hCu : 0 ≤ Cu) (hTa : T x (fderiv ℝ F x x) = a₁) (hTv : ∀ v, ‖T x v - v‖ ≤ κ * ‖v‖)
    (hva : ‖a₁ - fderiv ℝ F x x‖ ≤ η) (hvD : ‖D₁ - D₀‖ ≤ η) (hKa : ‖fderiv ℝ F x x‖ ≤ K)
    (hD₀ : ∀ w, inner ℝ x w = (0 : ℝ) → D₀ w = fderiv ℝ F x w)
    (hDΔ : ∀ w, fderiv ℝ Δ x w = D₁ w - D₀ w)
    (hFt : ∀ s ∈ Icc r 1, ‖fderiv ℝ F (s • x) x - fderiv ℝ F x x‖ ≤ η)
    (hZ : ‖r • fderiv ℝ F (r • x) - fderiv ℝ F x‖ ≤ η)
    (hW : ‖F (r • x) - F x‖ ≤ η / (CE + 1)) (hDT : ‖fderiv ℝ T x‖ ≤ CE)
    (hDU : ‖fderiv ℝ U x‖ ≤ Cu) (hM0 : 0 ≤ M) (hMη : M ≤ c / (2000 * (Cu + 1)))
    (hΔM : ‖Δ x‖ ≤ M) (hU1 : ‖U x‖ = 1) (hUa : inner ℝ (U x) a₁ = (0 : ℝ))
    (hUD : ∀ w, inner ℝ x w = (0 : ℝ) → inner ℝ (U x) (D₁ w) = (0 : ℝ))
    (hca : c ≤ ‖a₁‖)
    (hd : ∀ w, ‖w‖ = 1 → inner ℝ x w = (0 : ℝ) → ∀ s : ℝ, c ≤ ‖a₁ - s • D₁ w‖)
    (hd' : ∀ w, ‖w‖ = 1 → inner ℝ x w = (0 : ℝ) → ∀ s : ℝ, c ≤ ‖D₁ w - s • a₁‖) :
    Injective (fderiv ℝ (sheet F T Δ U t₀ M) (r • x)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith) hr.1
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  set α : ℝ := cutoffAlpha t₀ r with hαd
  set α' : ℝ := deriv (cutoffAlpha t₀) r with hα'd
  set β : ℝ := cutoffBeta t₀ r with hβd
  set β' : ℝ := deriv (cutoffBeta t₀) r with hβ'd
  have hα : α ∈ Icc (0 : ℝ) 1 := cutoffAlpha_mem_Icc ht₀ hr.2
  have hαn : ‖α‖ ≤ 1 := by
    rw [Real.norm_of_nonneg hα.1]
    exact hα.2
  have hαn' : ‖1 - α‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by linarith [hα.2])]
    linarith [hα.1]
  have hsmul : ∀ (s : ℝ) (v : 𝔼 n) (C : ℝ), ‖s‖ ≤ 1 → ‖v‖ ≤ C → ‖s • v‖ ≤ C := by
    intro s v C hs hv
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans hv
  set a₀ := fderiv ℝ F x x with ha₀
  set Ft := fderiv ℝ F (r • x) x with hFtd
  set W := F (r • x) - F x with hWd
  have hFtr : ‖Ft - a₀‖ ≤ η := hFt r (left_mem_Icc.2 hr.2)
  have hWn : ‖W‖ ≤ (K + η) * (1 - r) := by
    have hdF : ∀ s ∈ Icc r 1, HasDerivWithinAt (fun s : ℝ => F (s • x))
        (fderiv ℝ F (s • x) x) (Icc r 1) s := fun s _ => by
      have h := (hF (s • x)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const x)
      rw [one_smul] at h
      exact h.hasDerivWithinAt
    have hb : ∀ s ∈ Ico r 1, ‖fderiv ℝ F (s • x) x‖ ≤ K + η := fun s hs => by
      have h := hFt s ⟨hs.1, hs.2.le⟩
      have h' := norm_le_norm_add_norm_sub' (fderiv ℝ F (s • x) x) a₀
      linarith
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hdF hb 1 (right_mem_Icc.2 hr.2)
    rw [one_smul] at h
    rwa [hWd, norm_sub_rev]
  set b := (Ft - a₁) + α • (T x Ft - Ft) + α' • (T x W - W) with hbd
  have hbound : ‖b‖ ≤ c / 10 := by
    have he : (Ft - a₁) + α • (T x Ft - Ft) =
        (Ft - a₀) - (1 - α) • (a₁ - a₀) + α • (T x (Ft - a₀) - (Ft - a₀)) := by
      rw [map_sub, hTa]
      module
    have h1 : ‖(1 - α) • (a₁ - a₀)‖ ≤ η := hsmul _ _ _ hαn' hva
    have h2 : ‖α • (T x (Ft - a₀) - (Ft - a₀))‖ ≤ η :=
      hsmul _ _ _ hαn ((hTv _).trans ((mul_le_mul hκ1 hFtr (norm_nonneg _)
        (by norm_num)).trans (by linarith)))
    have h3 : ‖α' • (T x W - W)‖ ≤ 2 * η := by
      have h1t : 0 < 1 - t₀ := by linarith
      have ha' : ‖α'‖ ≤ 2 / (1 - t₀) := (abs_deriv_cutoffAlpha_lt ht₀).le
      have hW' : ‖T x W - W‖ ≤ κ * ((K + η) * (1 - t₀)) :=
        (hTv _).trans (mul_le_mul_of_nonneg_left
          (hWn.trans (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity))) hκ0)
      rw [norm_smul]
      refine (mul_le_mul ha' hW' (norm_nonneg _) (by positivity)).trans ?_
      have h2 : 2 / (1 - t₀) * (κ * ((K + η) * (1 - t₀))) = 2 * (κ * (K + η)) := by
        field_simp
      rw [h2]
      linarith
    rw [hbd, he]
    have h4 := norm_add_le ((Ft - a₀) - (1 - α) • (a₁ - a₀) +
      α • (T x (Ft - a₀) - (Ft - a₀))) (α' • (T x W - W))
    have h5 := norm_add_le ((Ft - a₀) - (1 - α) • (a₁ - a₀)) (α • (T x (Ft - a₀) - (Ft - a₀)))
    have h6 := norm_sub_le (Ft - a₀) ((1 - α) • (a₁ - a₀))
    have h7 : 5 * η ≤ c / 10 := by
      rw [hη]
      linarith
    linarith
  set ub : 𝔼 n := M⁻¹ • Δ x with hub
  have hMub : M • ub = Δ x := by
    by_cases h : M = 0
    · have : Δ x = 0 := norm_le_zero_iff.1 (h ▸ hΔM)
      rw [hub, this, smul_zero, smul_zero]
    · rw [hub, smul_inv_smul₀ h]
  have hubn : ‖ub‖ ≤ 1 := by
    rw [hub, norm_smul, norm_inv, Real.norm_of_nonneg hM0]
    exact inv_mul_le_one_of_le₀ hΔM hM0
  have hΔΔ : 10 * |α' * M| ≤ |β' * M| := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rcases lt_or_ge r (innerPoint t₀) with h | h
    · rw [hα'd, deriv_cutoffAlpha_of_lt ht₀ h, abs_zero, mul_zero]
      exact abs_nonneg _
    · exact le_abs_deriv_cutoffBeta ht₀ h
  have hP : fderiv ℝ (sheet F T Δ U t₀ M) (r • x) x =
      a₁ + b + (β' * M) • U x + (α' * M) • ub := by
    rw [fderiv_sheet_radial hF hT hΔ hU hG hx hr0, ← hαd, ← hα'd, ← hβ'd, ← hFtd, ← hWd,
      mul_smul α', hMub, hbd]
    module
  have hP0 : fderiv ℝ (sheet F T Δ U t₀ M) (r • x) x ≠ 0 := by
    rw [hP]
    exact add_smul_ne_zero hca hc hbound hubn hU1 hΔΔ hUa
  have htan : ∀ w : 𝔼 k, ‖w‖ = 1 → inner ℝ x w = (0 : ℝ) → ∀ v : ℝ,
      v • fderiv ℝ (sheet F T Δ U t₀ M) (r • x) x ≠
        r • fderiv ℝ (sheet F T Δ U t₀ M) (r • x) w := by
    intro w hw hxw v
    set Zv := r • fderiv ℝ F (r • x) w - fderiv ℝ F x w with hZv
    set Ew := fderiv ℝ T x w W with hEw
    set DU := fderiv ℝ U x w with hDU'
    have hD₀F : D₀ w = fderiv ℝ F x w := hD₀ w hxw
    have hQ : r • fderiv ℝ (sheet F T Δ U t₀ M) (r • x) w =
        D₁ w + (Zv + (1 - α) • (D₀ w - D₁ w) + α • (T x Zv - Zv) + α • Ew + (β * M) • DU) := by
      have h := fderiv_sheet_tangent (t₀ := t₀) (M := M) hF hT hΔ hU hTd hΔd hUd hx hxw hr0
      have hrF : r • fderiv ℝ F (r • x) w = Zv + D₀ w := by
        rw [hZv, hD₀F, sub_add_cancel]
      rw [h, ← hZv, hrF, hDΔ, ← hαd, ← hβd, ← hWd, ← hEw, ← hDU']
      module
    have hZn : ‖Zv‖ ≤ η := by
      have h := (r • fderiv ℝ F (r • x) - fderiv ℝ F x).le_of_opNorm_le hZ w
      rwa [hw, mul_one, sub_apply, smul_apply] at h
    have hb' : ‖Zv + (1 - α) • (D₀ w - D₁ w) + α • (T x Zv - Zv) + α • Ew +
        (β * M) • DU‖ ≤ c / 10 := by
      have h1 : ‖(1 - α) • (D₀ w - D₁ w)‖ ≤ η := by
        refine hsmul _ _ _ hαn' ?_
        have h := (D₁ - D₀).le_of_opNorm_le hvD w
        rwa [hw, mul_one, sub_apply, norm_sub_rev] at h
      have h2 : ‖α • (T x Zv - Zv)‖ ≤ η :=
        hsmul _ _ _ hαn ((hTv _).trans ((mul_le_mul hκ1 hZn (norm_nonneg _)
          (by norm_num)).trans (by linarith)))
      have h3 : ‖α • Ew‖ ≤ η := by
        refine hsmul _ _ _ hαn ?_
        have h := (fderiv ℝ T x).le_of_opNorm_le hDT w
        rw [hw, mul_one] at h
        refine ((fderiv ℝ T x w).le_of_opNorm_le h W).trans ?_
        refine (mul_le_mul_of_nonneg_left hW hCE).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have h4 : ‖(β * M) • DU‖ ≤ η := by
        have hDUn : ‖DU‖ ≤ Cu := by
          have h := (fderiv ℝ U x).le_of_opNorm_le hDU w
          rwa [hw, mul_one] at h
        have hβn : ‖β‖ ≤ 20 := abs_cutoffBeta_le ht₀ hr.2
        have hMn : ‖M‖ ≤ c / (2000 * (Cu + 1)) := by
          rwa [Real.norm_of_nonneg hM0]
        rw [norm_smul, norm_mul]
        refine (mul_le_mul (mul_le_mul hβn hMn (norm_nonneg _) (by norm_num)) hDUn
          (norm_nonneg _) (by positivity)).trans ?_
        have he : 20 * (c / (2000 * (Cu + 1))) * Cu = η * (Cu / (Cu + 1)) := by
          rw [hη]
          field_simp
          ring
        rw [he]
        exact mul_le_of_le_one_right hη0.le ((div_le_one (by positivity)).2 (by linarith))
      have h5 := norm_add_le (Zv + (1 - α) • (D₀ w - D₁ w) + α • (T x Zv - Zv) + α • Ew)
        ((β * M) • DU)
      have h6 := norm_add_le (Zv + (1 - α) • (D₀ w - D₁ w) + α • (T x Zv - Zv)) (α • Ew)
      have h7 := norm_add_le (Zv + (1 - α) • (D₀ w - D₁ w)) (α • (T x Zv - Zv))
      have h8 := norm_add_le Zv ((1 - α) • (D₀ w - D₁ w))
      have h9 : 5 * η ≤ c / 10 := by
        rw [hη]
        linarith
      linarith
    rw [hQ, hP]
    exact smul_add_ne_add (hd w hw hxw) (hd' w hw hxw) hc hbound hb' hubn hU1 hΔΔ hUa
      (hUD w hxw) v
  refine (injective_iff_map_eq_zero _).2 fun V hV => ?_
  set μ : ℝ := inner ℝ x V with hμ
  set V' : 𝔼 k := V - μ • x with hV'
  have hxV' : inner ℝ x V' = (0 : ℝ) := by
    rw [hV', inner_sub_right, real_inner_smul_right, inner_self_sphere hx, mul_one, sub_self]
  have hVs : V = μ • x + V' := by
    rw [hV']
    abel
  by_cases hτ : V' = 0
  · rw [hVs, hτ, add_zero, map_smul] at hV
    rw [hVs, hτ, add_zero, (smul_eq_zero.1 hV).resolve_right hP0, zero_smul]
  exfalso
  have hτn : ‖V'‖ ≠ 0 := norm_ne_zero_iff.2 hτ
  set w : 𝔼 k := ‖V'‖⁻¹ • V' with hw
  have hVw : V = μ • x + ‖V'‖ • w := by
    rw [hw, smul_inv_smul₀ hτn, ← hVs]
  rw [hVw, map_add, map_smul, map_smul] at hV
  refine htan w (norm_smul_inv_norm hτ) (by rw [hw, real_inner_smul_right, hxV', mul_zero])
    (-(r * μ / ‖V'‖)) ?_
  have h : fderiv ℝ (sheet F T Δ U t₀ M) (r • x) w =
      -((‖V'‖⁻¹ * μ) • fderiv ℝ (sheet F T Δ U t₀ M) (r • x) x) := by
    have h1 := eq_neg_of_add_eq_zero_right hV
    rw [mul_smul, ← smul_neg, ← h1, inv_smul_smul₀ hτn]
  rw [h, smul_neg, smul_smul, neg_smul]
  congr 2
  ring

end Novikov.WallSurgery.Smale
