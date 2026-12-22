module

public import Novikov.SmoothCobordism.HandleSlide.Charts
public import Novikov.SmoothCobordism.HandleSlide.FlowBox
public import Novikov.SmoothCobordism.HandleSlide.Transport
public import Novikov.SmoothCobordism.Cancel.Model

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Real
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange

universe u

theorem injective_fderiv_fderiv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → ℝ} {κ : F → E} {z₀ : F}
    (hh : ContDiff ℝ ∞ h) (hκ : ContDiffAt ℝ ∞ κ z₀) (hcrit : fderiv ℝ h (κ z₀) = 0)
    (hinj : Injective (fderiv ℝ κ z₀)) (hsurj : Surjective (fderiv ℝ κ z₀))
    (hess : Injective (fderiv ℝ (fderiv ℝ h) (κ z₀))) :
    Injective (fderiv ℝ (fderiv ℝ (h ∘ κ)) z₀) := by
  have hκ2 : ContDiffAt ℝ 2 κ z₀ := hκ.of_le (by simp)
  have hh1 : ContDiff ℝ 1 (fderiv ℝ h) := (hh.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).fderiv_right (by norm_num)
  have hev : ∀ᶠ z in 𝓝 z₀, fderiv ℝ (h ∘ κ) z = (fderiv ℝ h (κ z)).comp (fderiv ℝ κ z) := by
    filter_upwards [hκ2.eventually (by simp)] with z hz
    exact fderiv_comp z ((hh.differentiable (by simp)) _) (hz.differentiableAt two_ne_zero)
  have h₁ : HasFDerivAt (fun z => fderiv ℝ h (κ z))
      ((fderiv ℝ (fderiv ℝ h) (κ z₀)).comp (fderiv ℝ κ z₀)) z₀ :=
    ((hh1.differentiable one_ne_zero) _).hasFDerivAt.comp z₀
      (hκ2.differentiableAt two_ne_zero).hasFDerivAt
  have h₂ : HasFDerivAt (fderiv ℝ κ) (fderiv ℝ (fderiv ℝ κ) z₀) z₀ :=
    ((hκ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h₃ := h₁.clm_comp h₂
  have h₄ : fderiv ℝ (fderiv ℝ (h ∘ κ)) z₀ = _ :=
    (h₃.congr_of_eventuallyEq hev).fderiv
  intro v w hvw
  have key : ∀ u, fderiv ℝ (fderiv ℝ (h ∘ κ)) z₀ u =
      (fderiv ℝ (fderiv ℝ h) (κ z₀) (fderiv ℝ κ z₀ u)).comp (fderiv ℝ κ z₀) := by
    intro u
    rw [h₄, hcrit]
    refine ContinuousLinearMap.ext fun y => ?_
    simp
  refine hinj (hess (ContinuousLinearMap.ext fun y => ?_))
  obtain ⟨y', rfl⟩ := hsurj y
  rw [key, key] at hvw
  exact DFunLike.congr_fun hvw y'

variable {p m : ℕ}

theorem injective_fderiv_valueDeriv {x : ℝ} (hx : x = π / 2 ∨ x = -(π / 2)) :
    Injective (fderiv ℝ (valueDeriv (a := p) (b := m)) (x, 0)) := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have hxa : |x| = π / 2 := by
    rcases hx with rfl | rfl
    · exact abs_of_pos (by positivity)
    · rw [abs_neg]
      exact abs_of_pos (by positivity)
  set fx : Model p m →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _ with hfx
  set πy : Model p m →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) with hπy
  set πz : Model p m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) with hπz
  set Ly : Model p m →L[ℝ] Model p m →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (Model p m) (EuclideanSpace ℝ (Fin p)) ℝ).flip πy).comp
      ((innerSL ℝ).comp πy) with hLy
  set Lz : Model p m →L[ℝ] Model p m →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (Model p m) (EuclideanSpace ℝ (Fin m)) ℝ).flip πz).comp
      ((innerSL ℝ).comp πz) with hLz
  have hev : valueDeriv =ᶠ[𝓝 ((x, 0) : Model p m)]
      fun u => profileSlope u.1 • fx + ((-2 : ℝ) • Ly u + (2 : ℝ) • Lz u) := by
    have h₁ : ∀ᶠ u : Model p m in 𝓝 (x, 0), |u.1| < widthN :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually
        (eventually_lt_nhds (show |x| < widthN by linarith [eight_le_widthN]))
    have h₂ : ∀ᶠ u : Model p m in 𝓝 (x, 0), sqr u < widthL :=
      contDiff_sqr.continuous.continuousAt.eventually
        (eventually_lt_nhds (show sqr ((x, 0) : Model p m) < widthL by
          rw [sqr_mk_zero]
          exact widthL_pos))
    filter_upwards [h₁, h₂] with u hu₁ hu₂
    obtain ⟨hA, hP, hQ⟩ := coeffs_of_small hu₁ hu₂
    rw [valueDeriv, hA, hP, hQ, mul_neg_one, mul_one, add_assoc]
    rfl
  have hslope : HasDerivAt profileSlope (sin x) x := by
    have h : profileSlope =ᶠ[𝓝 x] fun y => -cos y := by
      have h' : ∀ᶠ y : ℝ in 𝓝 x, |y| < 7 / 2 :=
        continuous_abs.continuousAt.eventually (eventually_lt_nhds (by rw [hxa]; linarith))
      exact h'.mono fun y hy => profileSlope_of_abs_le hy.le
    have h' := (hasDerivAt_cos x).neg
    rw [neg_neg] at h'
    exact h'.congr_of_eventuallyEq h
  have hsin : sin x ≠ 0 := by
    rcases hx with rfl | rfl
    · rw [sin_pi_div_two]
      exact one_ne_zero
    · rw [sin_neg, sin_pi_div_two]
      norm_num
  have hd : HasFDerivAt
      (fun u : Model p m => profileSlope u.1 • fx + ((-2 : ℝ) • Ly u + (2 : ℝ) • Lz u))
      ((sin x • fx).smulRight fx + ((-2 : ℝ) • Ly + (2 : ℝ) • Lz)) (x, 0) := by
    have hslope' : HasDerivAt profileSlope (sin x) ((x, 0) : Model p m).1 := hslope
    have h₁ := hslope'.comp_hasFDerivAt ((x, 0) : Model p m)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, 0) : Model p m)))
    exact (h₁.smul_const fx).add ((Ly.hasFDerivAt.const_smul (-2 : ℝ)).add
      (Lz.hasFDerivAt.const_smul (2 : ℝ)))
  rw [hev.fderiv_eq, hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := DFunLike.congr_fun hv ((sin x * v.1, (-v.2.1, v.2.2)) : Model p m)
  change sin x * v.1 * (sin x * v.1) +
    ((-2 : ℝ) * ⟪v.2.1, -v.2.1⟫ + (2 : ℝ) * ⟪v.2.2, v.2.2⟫) = 0 at h
  rw [inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have n₁ := mul_self_nonneg (sin x * v.1)
  have n₂ := sq_nonneg ‖v.2.1‖
  have n₃ := sq_nonneg ‖v.2.2‖
  have e₁ : sin x * v.1 = 0 := mul_self_eq_zero.1 (by linarith)
  have e₂ : v.2.1 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have e₃ : v.2.2 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  exact Prod.ext ((mul_eq_zero.1 e₁).resolve_left hsin) (Prod.ext e₂ e₃)

def bigRadius : ℝ := 2 * widthN + 4 * widthL + 16

theorem bigRadius_pos : 0 < bigRadius := by
  unfold bigRadius
  linarith [widthN_pos, widthL_pos]

variable {n : ℕ} {V V' : CompactManifold.{u} (manifoldModel (n + 1 + 1))}
  {B : CompactManifold.{u} (closedModel (n + 1))} {c : RelativeCobordism V V' B}
  {f : c.MorseFunction} {ξ : f.GradientLikeField} {a R : ℝ}

structure Setup (ξ : f.GradientLikeField) (a : ℝ) (p m : ℕ) where
  radius : ℝ
  le_radius : bigRadius ≤ radius
  box : FlowBox ξ a p m radius
  dim : p + m = n + 1 + 1

variable (S : Setup ξ a p m)

theorem Setup.mem_source_iff (u : Model p m) :
    u ∈ S.box.chart.source ↔ |u.1| < S.radius ∧ ‖u.2‖ < S.radius := by
  rw [S.box.source_eq]
  exact Iff.rfl

theorem Setup.mem_source_of_core {u : Model p m} (hx : |u.1| ≤ 7 / 2) (ht : sqr u ≤ 4) :
    u ∈ S.box.chart.source := by
  have hR := S.le_radius
  unfold bigRadius at hR
  have hN := eight_le_widthN
  have hL := sixteen_le_widthL
  refine (S.mem_source_iff u).2 ⟨by linarith, ?_⟩
  have h₁ : ‖u.2.1‖ ≤ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    unfold sqr at ht
    nlinarith [sq_nonneg ‖u.2.2‖]
  have h₂ : ‖u.2.2‖ ≤ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    unfold sqr at ht
    nlinarith [sq_nonneg ‖u.2.1‖]
  rw [Prod.norm_def]
  exact lt_of_le_of_lt (max_le h₁ h₂) (by linarith)

theorem Setup.support_subset : support p m ⊆ S.box.chart.source := by
  intro u hu
  have hR := S.le_radius
  unfold bigRadius at hR
  have hN := eight_le_widthN
  have hL := sixteen_le_widthL
  refine (S.mem_source_iff u).2 ⟨lt_of_le_of_lt hu.1 (by linarith), ?_⟩
  have h₁ : ‖u.2.1‖ ≤ 4 * widthL := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have h := hu.2
    unfold sqr at h
    nlinarith [sq_nonneg ‖u.2.2‖]
  have h₂ : ‖u.2.2‖ ≤ 4 * widthL := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have h := hu.2
    unfold sqr at h
    nlinarith [sq_nonneg ‖u.2.1‖]
  rw [Prod.norm_def]
  exact lt_of_le_of_lt (max_le h₁ h₂) (by linarith)

theorem Setup.abs_value_lt {u : Model p m} (hu : u ∈ S.box.chart.source) :
    |value u| < S.radius := by
  by_cases h : u ∈ support p m
  swap
  · rw [(value_and_field_of_notMem_support h).1]
    exact ((S.mem_source_iff u).1 hu).1
  have hR := S.le_radius
  unfold bigRadius at hR
  have hL := widthL_pos
  have h₁ : |shift u.1 * ramp widthL (sqr u)| ≤ 12 := by
    have h₂ : |ramp widthL (sqr u)| ≤ 1 := by
      rw [ramp, abs_of_nonneg (smoothTransition.nonneg _)]
      exact smoothTransition.le_one _
    rw [abs_mul]
    exact (mul_le_mul (abs_shift_le _) h₂ (abs_nonneg _) (by norm_num)).trans (mul_one _).le
  have h₃ : |gate u.1 * diff u * ramp (2 * widthL) (sqr u)| ≤ 4 * widthL := by
    rcases le_or_gt (4 * widthL) (sqr u) with h' | h'
    · rw [ramp_of_ge (by linarith) (by linarith), mul_zero, abs_zero]
      linarith
    have hg : |gate u.1| ≤ 1 := by
      rw [gate, plateau, abs_of_nonneg (smoothTransition.nonneg _)]
      exact smoothTransition.le_one _
    have hr : |ramp (2 * widthL) (sqr u)| ≤ 1 := by
      rw [ramp, abs_of_nonneg (smoothTransition.nonneg _)]
      exact smoothTransition.le_one _
    rw [abs_mul, abs_mul]
    have h₄ : |gate u.1| * |diff u| ≤ 1 * (4 * widthL) :=
      mul_le_mul hg ((abs_diff_le u).trans h'.le) (abs_nonneg _) zero_le_one
    rw [one_mul] at h₄
    exact (mul_le_mul h₄ hr (abs_nonneg _) (by linarith)).trans (mul_one _).le
  have h₄ := h.1
  calc |value u| ≤ |u.1| + |shift u.1 * ramp widthL (sqr u)| +
        |gate u.1 * diff u * ramp (2 * widthL) (sqr u)| := abs_add_three _ _ _
    _ ≤ 2 * widthN + 12 + 4 * widthL := add_le_add (add_le_add h₄ h₁) h₃
    _ < S.radius := by linarith

theorem Setup.value_mem_source {u : Model p m} (hu : u ∈ S.box.chart.source) :
    (value u, u.2) ∈ S.box.chart.source :=
  (S.mem_source_iff _).2 ⟨S.abs_value_lt hu, ((S.mem_source_iff u).1 hu).2⟩

theorem Setup.isLocalDiffeomorphAt {u : Model p m} (hu : u ∈ S.box.chart.source) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Model p m) (cobordismModel (n + 1 + 1)) ∞ S.box.chart u :=
  S.box.chart.isLocalDiffeomorphAt _ _ _ hu

theorem Setup.mdifferentiableAt_chart {u : Model p m} (hu : u ∈ S.box.chart.source) :
    MDifferentiableAt 𝓘(ℝ, Model p m) (cobordismModel (n + 1 + 1)) S.box.chart u :=
  (S.isLocalDiffeomorphAt hu).contMDiffAt.mdifferentiableAt (by simp)

def Setup.derivative (u : Model p m) : Model p m →L[ℝ] cobordismSpace (n + 1 + 1) :=
  mfderiv 𝓘(ℝ, Model p m) (cobordismModel (n + 1 + 1)) S.box.chart u

theorem Setup.bijective_derivative {u : Model p m} (hu : u ∈ S.box.chart.source) :
    Bijective (S.derivative u) :=
  ((S.isLocalDiffeomorphAt hu).mfderivToContinuousLinearEquiv (by simp)).bijective

theorem Setup.notMem_criticalPoints {u : Model p m} (hu : u ∈ S.box.chart.source) :
    S.box.chart u ∉ f.criticalPoints := by
  intro h
  have h₁ := S.box.field u hu
  rw [rate_eq_zero ξ h, div_zero, zero_smul] at h₁
  have h₂ : S.derivative u ((1, 0) : Model p m) = S.derivative u 0 := by
    rw [map_zero]
    exact h₁
  exact one_ne_zero (congrArg Prod.fst ((S.bijective_derivative hu).injective h₂))

def Setup.core : Set c.total := S.box.chart '' support p m

theorem Setup.isClosed_core : IsClosed S.core :=
  (isCompact_support.image_of_continuousOn
    (S.box.chart.contMDiffOn_toFun.continuousOn.mono S.support_subset)).isClosed

theorem Setup.core_subset_target : S.core ⊆ S.box.chart.target := by
  rintro _ ⟨u, hu, rfl⟩
  exact S.box.chart.map_source' (S.support_subset hu)

theorem Setup.apply_symm {y : c.total} (hy : y ∈ S.box.chart.target) :
    S.box.chart (S.box.chart.symm y) = y :=
  S.box.chart.right_inv' hy

theorem Setup.symm_apply {u : Model p m} (hu : u ∈ S.box.chart.source) :
    S.box.chart.symm (S.box.chart u) = u :=
  S.box.chart.left_inv' hu

theorem Setup.symm_mem {y : c.total} (hy : y ∈ S.box.chart.target) :
    S.box.chart.symm y ∈ S.box.chart.source :=
  S.box.chart.map_target' hy

theorem Setup.map_mem {u : Model p m} (hu : u ∈ S.box.chart.source) :
    S.box.chart u ∈ S.box.chart.target :=
  S.box.chart.map_source' hu

theorem Setup.symm_notMem_support {y : c.total} (hy : y ∈ S.box.chart.target)
    (h : y ∉ S.core) : S.box.chart.symm y ∉ support p m := fun hc =>
  h ⟨_, hc, S.apply_symm hy⟩

open scoped Classical in
def Setup.newValue (y : c.total) : ℝ :=
  if y ∈ S.box.chart.target then a + S.box.scale * value (S.box.chart.symm y) else f y

theorem Setup.newValue_of_mem {y : c.total} (hy : y ∈ S.box.chart.target) :
    S.newValue y = a + S.box.scale * value (S.box.chart.symm y) := by
  classical
  exact ite_eq_left hy

theorem Setup.newValue_apply {u : Model p m} (hu : u ∈ S.box.chart.source) :
    S.newValue (S.box.chart u) = a + S.box.scale * value u := by
  rw [S.newValue_of_mem (S.map_mem hu), S.symm_apply hu]

theorem Setup.newValue_of_notMem_core {y : c.total} (hy : y ∉ S.core) : S.newValue y = f y := by
  classical
  by_cases h : y ∈ S.box.chart.target
  swap
  · exact ite_eq_right h
  have h₁ := S.box.value _ (S.symm_mem h)
  rw [S.apply_symm h] at h₁
  rw [S.newValue_of_mem h, (value_and_field_of_notMem_support
    (S.symm_notMem_support h hy)).1, h₁]

theorem Setup.newValue_eventuallyEq_off {y : c.total} (hy : y ∉ S.core) :
    S.newValue =ᶠ[𝓝 y] f := by
  filter_upwards [S.isClosed_core.isOpen_compl.mem_nhds hy] with z hz
  exact S.newValue_of_notMem_core hz

theorem Setup.newValue_eventuallyEq {y : c.total} (hy : y ∈ S.box.chart.target) :
    S.newValue =ᶠ[𝓝 y] fun z => a + S.box.scale * value (S.box.chart.symm z) := by
  filter_upwards [S.box.chart.open_target.mem_nhds hy] with z hz
  exact S.newValue_of_mem hz

theorem Setup.contMDiff_newValue :
    ContMDiff (cobordismModel (n + 1 + 1)) 𝓘(ℝ) ∞ S.newValue := by
  intro y
  by_cases hy : y ∈ S.box.chart.target
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (S.newValue_eventuallyEq hy)
    have h₁ : ContDiff ℝ ∞ fun u : Model p m => a + S.box.scale * value u :=
      contDiff_const.add (contDiff_const.mul contDiff_value)
    exact h₁.contMDiff.contMDiffAt.comp y
      (S.box.chart.contMDiffOn_invFun.contMDiffAt (S.box.chart.open_target.mem_nhds hy))
  · exact f.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (S.newValue_eventuallyEq_off fun h => hy (S.core_subset_target h))

theorem Setup.newValue_eq_apply {y : c.total} (hy : y ∈ S.box.chart.target) :
    S.newValue y = f (S.box.chart (value (S.box.chart.symm y), (S.box.chart.symm y).2)) := by
  rw [S.newValue_of_mem hy, S.box.value _ (S.value_mem_source (S.symm_mem hy))]

theorem Setup.isInteriorPoint_apply {u : Model p m} (hu : u ∈ S.box.chart.source) :
    (cobordismModel (n + 1 + 1)).IsInteriorPoint (S.box.chart u) :=
  ((S.isLocalDiffeomorphAt hu).isInteriorPoint_iff (by simp)).mp
    BoundarylessManifold.isInteriorPoint

theorem Setup.isInteriorPoint_of_mem {y : c.total} (hy : y ∈ S.box.chart.target) :
    (cobordismModel (n + 1 + 1)).IsInteriorPoint y := by
  have h := S.isInteriorPoint_apply (S.symm_mem hy)
  rwa [S.apply_symm hy] at h

theorem Setup.side_notMem_target (b : B) (t : unitInterval) :
    c.side (b, t) ∉ S.box.chart.target := by
  intro h
  have h₁ := S.isInteriorPoint_of_mem h
  have h₂ : c.side (b, t) ∈ (cobordismModel (n + 1 + 1)).boundary c.total := by
    rw [c.boundary_total]
    exact Or.inl (Or.inr (mem_range_self _))
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp h₁ h₂

theorem Setup.value_mem_Ioo {y : c.total} (hy : y ∈ S.box.chart.target) :
    S.newValue y ∈ Ioo (0 : ℝ) 1 ∧ f y ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ z ∈ S.box.chart.target, f z ∈ Ioo (0 : ℝ) 1 := by
    intro z hz
    have hi := S.isInteriorPoint_of_mem hz
    have hnb : z ∉ (cobordismModel (n + 1 + 1)).boundary c.total :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi
    rw [c.boundary_total] at hnb
    have hm := f.mem_Icc z
    refine ⟨lt_of_le_of_ne hm.1 fun h => hnb (Or.inl (Or.inl ((f.eq_zero_iff _).1 h.symm))),
      lt_of_le_of_ne hm.2 fun h => hnb (Or.inr ((f.eq_one_iff _).1 h))⟩
  refine ⟨?_, key y hy⟩
  rw [S.newValue_eq_apply hy]
  exact key _ (S.map_mem (S.value_mem_source (S.symm_mem hy)))

theorem Setup.mfderiv_newValue {u : Model p m} (hu : u ∈ S.box.chart.source) :
    (show cobordismSpace (n + 1 + 1) →L[ℝ] ℝ from
      mfderiv (cobordismModel (n + 1 + 1)) 𝓘(ℝ) S.newValue (S.box.chart u)).comp
        (S.derivative u) = S.box.scale • valueDeriv u := by
  have hg : MDifferentiableAt (cobordismModel (n + 1 + 1)) 𝓘(ℝ) S.newValue (S.box.chart u) :=
    (S.contMDiff_newValue _).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp u hg (S.mdifferentiableAt_chart hu)
  have h₂ : (S.newValue ∘ S.box.chart) =ᶠ[𝓝 u] fun v => a + S.box.scale * value v := by
    filter_upwards [S.box.chart.open_source.mem_nhds hu] with v hv
    exact S.newValue_apply hv
  have h₃ : HasFDerivAt (fun v : Model p m => a + S.box.scale * value v)
      (S.box.scale • valueDeriv u) u :=
    ((hasFDerivAt_value u).const_mul S.box.scale).const_add a
  rw [h₂.mfderiv_eq, mfderiv_eq_fderiv, h₃.fderiv] at h₁
  exact h₁.symm

theorem Setup.mfderiv_newValue_apply {u : Model p m} (hu : u ∈ S.box.chart.source)
    (v : Model p m) :
    (show cobordismSpace (n + 1 + 1) →L[ℝ] ℝ from
      mfderiv (cobordismModel (n + 1 + 1)) 𝓘(ℝ) S.newValue (S.box.chart u))
        (S.derivative u v) = S.box.scale * valueDeriv u v :=
  DFunLike.congr_fun (S.mfderiv_newValue hu) v

theorem Setup.isCriticalPoint_apply_iff {u : Model p m} (hu : u ∈ S.box.chart.source) :
    IsCriticalPoint (cobordismModel (n + 1 + 1)) S.newValue (S.box.chart u) ↔
      valueDeriv u = 0 := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    have h₁ := S.mfderiv_newValue_apply hu v
    unfold IsCriticalPoint at h
    rw [h] at h₁
    exact (mul_eq_zero.1 h₁.symm).resolve_left S.box.scale_pos.ne'
  · intro h
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, hv⟩ := (S.bijective_derivative hu).surjective w
    have h₁ := S.mfderiv_newValue_apply hu v
    rw [h, hv] at h₁
    exact h₁.trans (mul_zero _)

theorem Setup.isCriticalPoint_off {y : c.total} (hy : y ∉ S.core) :
    IsCriticalPoint (cobordismModel (n + 1 + 1)) S.newValue y ↔
      IsCriticalPoint (cobordismModel (n + 1 + 1)) f y := by
  unfold IsCriticalPoint
  rw [(S.newValue_eventuallyEq_off hy).mfderiv_eq]
  exact Iff.rfl

theorem abs_pi_half : |π / 2| = π / 2 := abs_of_pos (by positivity)

theorem pointLeft_mem : (pointLeft : Model p m) ∈ support p m ∧
    |(pointLeft : Model p m).1| ≤ 7 / 2 ∧ sqr (pointLeft : Model p m) ≤ 4 := by
  have h₄ := pi_lt_d2
  have h : |(pointLeft : Model p m).1| = π / 2 := by
    change |(-(π / 2))| = π / 2
    rw [abs_neg, abs_pi_half]
  have hs : sqr (pointLeft : Model p m) = 0 := sqr_mk_zero _
  refine ⟨⟨by rw [h]; linarith [eight_le_widthN], by rw [hs]; linarith [widthL_pos]⟩,
    by rw [h]; linarith, by rw [hs]; norm_num⟩

theorem pointRight_mem : (pointRight : Model p m) ∈ support p m ∧
    |(pointRight : Model p m).1| ≤ 7 / 2 ∧ sqr (pointRight : Model p m) ≤ 4 := by
  have h₄ := pi_lt_d2
  have h : |(pointRight : Model p m).1| = π / 2 := abs_pi_half
  have hs : sqr (pointRight : Model p m) = 0 := sqr_mk_zero _
  refine ⟨⟨by rw [h]; linarith [eight_le_widthN], by rw [hs]; linarith [widthL_pos]⟩,
    by rw [h]; linarith, by rw [hs]; norm_num⟩

def Setup.top : c.total := S.box.chart pointLeft

def Setup.bottom : c.total := S.box.chart pointRight

theorem Setup.pointLeft_mem_source : (pointLeft : Model p m) ∈ S.box.chart.source :=
  S.support_subset pointLeft_mem.1

theorem Setup.pointRight_mem_source : (pointRight : Model p m) ∈ S.box.chart.source :=
  S.support_subset pointRight_mem.1

theorem Setup.newValue_top : S.newValue S.top = a + S.box.scale := by
  have h₄ := pi_lt_d2
  have h₅ := pi_gt_three
  rw [Setup.top, S.newValue_apply S.pointLeft_mem_source,
    value_of_core pointLeft_mem.2.1 pointLeft_mem.2.2]
  have h : profile (pointLeft : Model p m).1 = 1 := by
    change profile (-(π / 2)) = 1
    rw [profile_of_abs_le (by rw [abs_neg, abs_pi_half]; linarith), sin_neg, sin_pi_div_two,
      neg_neg]
  have hd : diff (pointLeft : Model p m) = 0 := by simp [diff, pointLeft]
  rw [h, hd, add_zero, mul_one]

theorem Setup.newValue_bottom : S.newValue S.bottom = a - S.box.scale := by
  have h₄ := pi_lt_d2
  rw [Setup.bottom, S.newValue_apply S.pointRight_mem_source,
    value_of_core pointRight_mem.2.1 pointRight_mem.2.2]
  have h : profile (pointRight : Model p m).1 = -1 := by
    change profile (π / 2) = -1
    rw [profile_of_abs_le (by rw [abs_pi_half]; linarith), sin_pi_div_two]
  have hd : diff (pointRight : Model p m) = 0 := by simp [diff, pointRight]
  rw [h, hd, add_zero, mul_neg_one, ← sub_eq_add_neg]

theorem Setup.top_mem_core : S.top ∈ S.core := mem_image_of_mem _ pointLeft_mem.1

theorem Setup.bottom_mem_core : S.bottom ∈ S.core := mem_image_of_mem _ pointRight_mem.1

theorem Setup.top_notMem : S.top ∉ f.criticalPoints :=
  S.notMem_criticalPoints S.pointLeft_mem_source

theorem Setup.bottom_notMem : S.bottom ∉ f.criticalPoints :=
  S.notMem_criticalPoints S.pointRight_mem_source

theorem Setup.notMem_core_of_mem_criticalPoints {y : c.total} (hy : y ∈ f.criticalPoints) :
    y ∉ S.core := by
  rintro ⟨u, hu, rfl⟩
  exact S.notMem_criticalPoints (S.support_subset hu) hy

theorem Setup.setOf_isCriticalPoint :
    {y | IsCriticalPoint (cobordismModel (n + 1 + 1)) S.newValue y} =
      f.criticalPoints ∪ {S.top, S.bottom} := by
  ext y
  constructor
  · intro h
    by_cases hy : y ∈ S.core
    swap
    · exact Or.inl ((S.isCriticalPoint_off hy).1 h)
    obtain ⟨u, hu, rfl⟩ := hy
    have h' := (S.isCriticalPoint_apply_iff (S.support_subset hu)).1 h
    rcases (valueDeriv_eq_zero_iff u).1 h' with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (h | rfl | rfl)
    · exact (S.isCriticalPoint_off (S.notMem_core_of_mem_criticalPoints h)).2 h
    · exact (S.isCriticalPoint_apply_iff S.pointLeft_mem_source).2
        ((valueDeriv_eq_zero_iff _).2 (Or.inl rfl))
    · exact (S.isCriticalPoint_apply_iff S.pointRight_mem_source).2
        ((valueDeriv_eq_zero_iff _).2 (Or.inr rfl))

theorem Setup.isNondegenerate_new {x : ℝ} (hx : x = π / 2 ∨ x = -(π / 2))
    (hu : ((x, 0) : Model p m) ∈ S.box.chart.source) :
    IsNondegenerateCriticalPoint (cobordismModel (n + 1 + 1)) S.newValue
      (S.box.chart (x, 0)) := by
  set I := cobordismModel (n + 1 + 1) with hI
  set u₀ : Model p m := (x, 0) with hu₀
  set y := S.box.chart u₀ with hy
  have hcrit : valueDeriv u₀ = 0 := by
    refine (valueDeriv_eq_zero_iff _).2 ?_
    rcases hx with h | h
    · exact Or.inr (by rw [hu₀, h]; rfl)
    · exact Or.inl (by rw [hu₀, h]; rfl)
  refine ⟨(S.isCriticalPoint_apply_iff hu).2 hcrit, ?_⟩
  set φ := extChartAt I y with hφ
  set z₀ := φ y with hz₀
  have hyt : y ∈ S.box.chart.target := S.map_mem hu
  have hint : I.IsInteriorPoint y := S.isInteriorPoint_of_mem hyt
  have hz₀i : z₀ ∈ interior φ.target := I.isInteriorPoint_iff.1 hint
  have hz₀y : φ.symm z₀ = y := extChartAt_to_inv y
  set W : Set (cobordismSpace (n + 1 + 1)) := interior φ.target ∩ φ.symm ⁻¹' S.box.chart.target
    with hW
  have hWo : IsOpen W :=
    ((continuousOn_extChartAt_symm y).mono interior_subset).isOpen_inter_preimage
      isOpen_interior S.box.chart.open_target
  have hz₀W : z₀ ∈ W := ⟨hz₀i, by rw [mem_preimage, hz₀y]; exact hyt⟩
  set κ : cobordismSpace (n + 1 + 1) → Model p m := fun z => S.box.chart.symm (φ.symm z) with hκ
  have hκs : ContDiffOn ℝ ∞ κ W := by
    have h₁ : ContMDiffOn 𝓘(ℝ, cobordismSpace (n + 1 + 1)) I ∞ φ.symm W :=
      (contMDiffOn_extChartAt_symm y).mono fun z hz => interior_subset hz.1
    exact contMDiffOn_iff_contDiffOn.1
      (S.box.chart.contMDiffOn_invFun.comp h₁ fun z hz => hz.2)
  have hκ0 : κ z₀ = u₀ := by
    change S.box.chart.symm (φ.symm z₀) = u₀
    rw [hz₀y]
    exact S.symm_apply hu
  have hκd : ContDiffAt ℝ ∞ κ z₀ := hκs.contDiffAt (hWo.mem_nhds hz₀W)
  have hφy : MDifferentiableAt I 𝓘(ℝ, cobordismSpace (n + 1 + 1)) φ y :=
    mdifferentiableAt_extChartAt (mem_chart_source _ y)
  have hleft : ((φ ∘ S.box.chart) ∘ κ) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hWo.mem_nhds hz₀W] with z hz
    change φ (S.box.chart (S.box.chart.symm (φ.symm z))) = z
    rw [S.apply_symm hz.2]
    exact φ.right_inv (interior_subset hz.1)
  have hinj : Injective (fderiv ℝ κ z₀) := by
    have h₁ : MDifferentiableAt 𝓘(ℝ, Model p m) 𝓘(ℝ, cobordismSpace (n + 1 + 1))
        (φ ∘ S.box.chart) (κ z₀) := by
      rw [hκ0]
      exact hφy.comp u₀ (S.mdifferentiableAt_chart hu)
    have h₂ := h₁.differentiableAt.hasFDerivAt.comp z₀
      (hκd.differentiableAt (by simp)).hasFDerivAt
    have h₃ := h₂.unique ((hasFDerivAt_id z₀).congr_of_eventuallyEq hleft)
    intro v w hvw
    have e := fun z => DFunLike.congr_fun h₃ z
    have ev := e v
    have ew := e w
    rw [ContinuousLinearMap.comp_apply] at ev ew
    rw [hvw] at ev
    exact ev.symm.trans ew
  have hsurj : Surjective (fderiv ℝ κ z₀) := by
    have hdim : Module.finrank ℝ (cobordismSpace (n + 1 + 1)) =
        Module.finrank ℝ (Model p m) := by
      have := S.dim
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
        Module.finrank_fin_fun, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, Module.finrank_self]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (fderiv ℝ κ z₀ : cobordismSpace (n + 1 + 1) →ₗ[ℝ] Model p m))).1 hinj
  set h : Model p m → ℝ := fun u => a + S.box.scale * value u with hh
  have hhs : ContDiff ℝ ∞ h := contDiff_const.add (contDiff_const.mul contDiff_value)
  have hdh : fderiv ℝ h = fun u => S.box.scale • valueDeriv u :=
    funext fun u => (((hasFDerivAt_value u).const_mul S.box.scale).const_add a).fderiv
  have hess : Injective (fderiv ℝ (fderiv ℝ h) (κ z₀)) := by
    have hvd : DifferentiableAt ℝ (valueDeriv (a := p) (b := m)) u₀ := by
      have h₁ : ContDiff ℝ 1 (fderiv ℝ (value (a := p) (b := m))) :=
        (contDiff_value.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).fderiv_right
          (by norm_num)
      rw [show fderiv ℝ (value (a := p) (b := m)) = valueDeriv from
        funext fun u => (hasFDerivAt_value u).fderiv] at h₁
      exact (h₁.differentiable one_ne_zero) u₀
    have h₂ : fderiv ℝ (fderiv ℝ h) u₀ = S.box.scale • fderiv ℝ valueDeriv u₀ := by
      rw [hdh]
      exact (hvd.hasFDerivAt.const_smul S.box.scale).fderiv
    rw [hκ0, h₂]
    intro v w hvw
    exact injective_fderiv_valueDeriv hx (smul_right_injective _ S.box.scale_pos.ne' hvw)
  have key := injective_fderiv_fderiv_comp hhs hκd (by
    rw [hdh, hκ0]
    change S.box.scale • valueDeriv u₀ = 0
    rw [hcrit, smul_zero]) hinj hsurj hess
  have heq : writtenInExtChartAt I 𝓘(ℝ) y S.newValue =ᶠ[𝓝 z₀] h ∘ κ := by
    filter_upwards [hWo.mem_nhds hz₀W] with z hz
    change S.newValue (φ.symm z) = a + S.box.scale * value (S.box.chart.symm (φ.symm z))
    exact S.newValue_of_mem hz.2
  change Injective (fderiv ℝ (fderiv ℝ (writtenInExtChartAt I 𝓘(ℝ) y S.newValue)) z₀)
  rwa [heq.fderiv.fderiv_eq]

def Setup.morse : c.MorseFunction where
  toFun := S.newValue
  contMDiff := S.contMDiff_newValue
  mem_Icc y := by
    by_cases hy : y ∈ S.box.chart.target
    · exact Ioo_subset_Icc_self (S.value_mem_Ioo hy).1
    · rw [S.newValue_of_notMem_core fun h => hy (S.core_subset_target h)]
      exact f.mem_Icc y
  eq_zero_iff y := by
    by_cases hy : y ∈ S.box.chart.target
    · refine iff_of_false (S.value_mem_Ioo hy).1.1.ne' fun h => ?_
      exact (S.value_mem_Ioo hy).2.1.ne' ((f.eq_zero_iff y).2 h)
    · rw [S.newValue_of_notMem_core fun h => hy (S.core_subset_target h)]
      exact f.eq_zero_iff y
  eq_one_iff y := by
    by_cases hy : y ∈ S.box.chart.target
    · refine iff_of_false (S.value_mem_Ioo hy).1.2.ne fun h => ?_
      exact (S.value_mem_Ioo hy).2.2.ne ((f.eq_one_iff y).2 h)
    · rw [S.newValue_of_notMem_core fun h => hy (S.core_subset_target h)]
      exact f.eq_one_iff y
  apply_side b t := by
    rw [S.newValue_of_notMem_core fun h => S.side_notMem_target b t (S.core_subset_target h)]
    exact f.apply_side b t
  isInteriorPoint_of_isCriticalPoint y hy := by
    by_cases h : y ∈ S.box.chart.target
    · exact S.isInteriorPoint_of_mem h
    · exact f.isInteriorPoint_of_isCriticalPoint y
        ((S.isCriticalPoint_off fun hc => h (S.core_subset_target hc)).1 hy)
  isNondegenerate y hy := by
    by_cases h : y ∈ S.core
    swap
    · have h' := f.isNondegenerate y ((S.isCriticalPoint_off h).1 hy)
      refine ⟨hy, ?_⟩
      have he : writtenInExtChartAt (cobordismModel (n + 1 + 1)) 𝓘(ℝ) y S.newValue
          =ᶠ[𝓝[range (cobordismModel (n + 1 + 1))]
            (extChartAt (cobordismModel (n + 1 + 1)) y y)]
          writtenInExtChartAt (cobordismModel (n + 1 + 1)) 𝓘(ℝ) y f := by
        have h₁ := S.newValue_eventuallyEq_off h
        have h₂ : Tendsto (extChartAt (cobordismModel (n + 1 + 1)) y).symm
            (𝓝[range (cobordismModel (n + 1 + 1))]
              (extChartAt (cobordismModel (n + 1 + 1)) y y)) (𝓝 y) := by
          have h₃ := (continuousAt_extChartAt_symm (I := cobordismModel (n + 1 + 1)) y).tendsto
          rw [extChartAt_to_inv] at h₃
          exact h₃.mono_left nhdsWithin_le_nhds
        exact (h₂.eventually h₁).mono fun z hz => hz
      have hint : (cobordismModel (n + 1 + 1)).IsInteriorPoint y :=
        f.isInteriorPoint_of_isCriticalPoint y ((S.isCriticalPoint_off h).1 hy)
      have hr : range (cobordismModel (n + 1 + 1)) ∈
          𝓝 (extChartAt (cobordismModel (n + 1 + 1)) y y) :=
        mem_of_superset (isOpen_interior.mem_nhds
          ((cobordismModel (n + 1 + 1)).isInteriorPoint_iff.1 hint))
          (interior_subset.trans (extChartAt_target_subset_range y))
      rw [nhdsWithin_eq_nhds.2 hr] at he
      rw [he.fderiv.fderiv_eq]
      exact h'.2
    obtain ⟨u, hu, rfl⟩ := h
    have hus := S.support_subset hu
    rcases (valueDeriv_eq_zero_iff u).1 ((S.isCriticalPoint_apply_iff hus).1 hy) with rfl | rfl
    · exact S.isNondegenerate_new (Or.inr rfl) hus
    · exact S.isNondegenerate_new (Or.inl rfl) hus

theorem Setup.criticalPoints_morse :
    S.morse.criticalPoints = f.criticalPoints ∪ {S.top, S.bottom} :=
  S.setOf_isCriticalPoint

def Setup.factor (u : Model p m) : ℝ :=
  cut u + (1 - cut u) * (rate ξ (S.box.chart u) / S.box.scale)

def Setup.push (u : Model p m) : cobordismSpace (n + 1 + 1) :=
  S.derivative u (S.factor u • HandleSlide.field u)

theorem Setup.factor_pos {u : Model p m} (hu : u ∈ S.box.chart.source) : 0 < S.factor u := by
  have h₁ := cut_nonneg u
  have h₂ := cut_le_one u
  have h₃ : 0 < rate ξ (S.box.chart u) / S.box.scale :=
    div_pos (rate_pos ξ (S.notMem_criticalPoints hu)) S.box.scale_pos
  unfold Setup.factor
  rcases h₁.eq_or_lt with h | h
  · rw [← h]
    simpa using h₃
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.2 h₂) h₃.le)

open scoped Classical in
def Setup.newField (y : c.total) : TangentSpace (cobordismModel (n + 1 + 1)) y :=
  if y ∈ S.box.chart.target then S.push (S.box.chart.symm y) else ξ.toFun y

theorem Setup.newField_of_mem {y : c.total} (hy : y ∈ S.box.chart.target) :
    (show cobordismSpace (n + 1 + 1) from S.newField y) = S.push (S.box.chart.symm y) := by
  classical
  exact ite_eq_left hy

theorem Setup.newField_apply {u : Model p m} (hu : u ∈ S.box.chart.source) :
    (show cobordismSpace (n + 1 + 1) from S.newField (S.box.chart u)) = S.push u := by
  rw [S.newField_of_mem (S.map_mem hu), S.symm_apply hu]

theorem cut_eq_zero_of_notMem_support {u : Model p m} (hu : u ∉ support p m) : cut u = 0 := by
  by_contra h
  have hx : |u.1| < 4 := by
    by_contra hc
    exact h (by rw [cut, innerBump_eq_zero (not_lt.1 hc), zero_mul])
  have ht : sqr u < 8 := by
    by_contra hc
    exact h (by rw [cut, ramp_of_ge (by norm_num) (by linarith), mul_zero])
  exact hu ⟨by linarith [eight_le_widthN], by linarith [sixteen_le_widthL]⟩

theorem Setup.newField_of_notMem_core {y : c.total} (hy : y ∉ S.core) :
    S.newField y = ξ.toFun y := by
  classical
  by_cases h : y ∈ S.box.chart.target
  swap
  · exact ite_eq_right h
  have hu := S.symm_mem h
  have hs := S.symm_notMem_support h hy
  set u := S.box.chart.symm y with hud
  have hyu : y = S.box.chart u := (S.apply_symm h).symm
  have hr : rate ξ (S.box.chart u) ≠ 0 := (rate_pos ξ (S.notMem_criticalPoints hu)).ne'
  have h₁ : S.push u = (show cobordismSpace (n + 1 + 1) from ξ.toFun (S.box.chart u)) := by
    have h₂ : S.factor u = rate ξ (S.box.chart u) / S.box.scale := by
      rw [Setup.factor, cut_eq_zero_of_notMem_support hs, sub_zero, one_mul, zero_add]
    have h₃ : S.derivative u ((1, 0) : Model p m) =
        (S.box.scale / rate ξ (S.box.chart u)) •
          (show cobordismSpace (n + 1 + 1) from ξ.toFun (S.box.chart u)) := S.box.field u hu
    rw [Setup.push, (value_and_field_of_notMem_support hs).2, map_smul, h₃, h₂, smul_smul,
      div_mul_div_cancel₀ S.box.scale_pos.ne', div_self hr, one_smul]
  rw [hyu]
  exact (S.newField_apply hu).trans h₁

theorem Setup.contMDiff_newField :
    ContMDiff (cobordismModel (n + 1 + 1)) (cobordismModel (n + 1 + 1)).tangent ∞
      fun y => (⟨y, S.newField y⟩ : TangentBundle (cobordismModel (n + 1 + 1)) c.total) := by
  set I := cobordismModel (n + 1 + 1) with hI
  intro y
  by_cases hy : y ∈ S.box.chart.target
  swap
  · have he : (fun z => (⟨z, S.newField z⟩ : TangentBundle I c.total)) =ᶠ[𝓝 y]
        fun z => (⟨z, ξ.toFun z⟩ : TangentBundle I c.total) := by
      filter_upwards [S.isClosed_core.isOpen_compl.mem_nhds
        fun h => hy (S.core_subset_target h)] with z hz
      rw [S.newField_of_notMem_core hz]
    exact ξ.contMDiff.contMDiffAt.congr_of_eventuallyEq he
  set W : Model p m → Model p m := fun u => S.factor u • HandleSlide.field u with hW
  have hfs : ContMDiffOn 𝓘(ℝ, Model p m) 𝓘(ℝ) ∞ S.factor S.box.chart.source := by
    have hr : ContMDiffOn 𝓘(ℝ, Model p m) 𝓘(ℝ) ∞ (fun u => rate ξ (S.box.chart u))
        S.box.chart.source :=
      (contMDiff_rate ξ).comp_contMDiffOn S.box.chart.contMDiffOn_toFun
    have h₁ : ContDiffOn ℝ ∞ (fun u => rate ξ (S.box.chart u)) S.box.chart.source :=
      contMDiffOn_iff_contDiffOn.1 hr
    exact contMDiffOn_iff_contDiffOn.2 (contDiff_cut.contDiffOn.add
      ((contDiff_const.sub contDiff_cut).contDiffOn.mul (h₁.div_const _)))
  have hWs : ContDiffOn ℝ ∞ W S.box.chart.source :=
    (contMDiffOn_iff_contDiffOn.1 hfs).smul contDiff_field.contDiffOn
  have hsec : ContMDiffOn 𝓘(ℝ, Model p m) 𝓘(ℝ, Model p m).tangent ∞
      (fun u => (⟨u, W u⟩ : TangentBundle 𝓘(ℝ, Model p m) (Model p m))) S.box.chart.source :=
    contMDiffOn_vectorSpace_iff_contDiffOn.2 hWs
  have htan := S.box.chart.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) S.box.chart.open_source.uniqueMDiffOn
  have hcomp := htan.comp hsec fun u hu => hu
  have hsymm : ContMDiffOn I 𝓘(ℝ, Model p m) ∞ S.box.chart.symm S.box.chart.target :=
    S.box.chart.contMDiffOn_invFun
  have h := hcomp.comp hsymm fun z hz => S.symm_mem hz
  refine (h.contMDiffAt (S.box.chart.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
  filter_upwards [S.box.chart.open_target.mem_nhds hy] with z hz
  have hu := S.symm_mem hz
  change (⟨z, S.newField z⟩ : TangentBundle I c.total) =
    ⟨S.box.chart (S.box.chart.symm z), mfderivWithin 𝓘(ℝ, Model p m) I S.box.chart
      S.box.chart.source (S.box.chart.symm z) (W (S.box.chart.symm z))⟩
  have h₁ : mfderivWithin 𝓘(ℝ, Model p m) I S.box.chart S.box.chart.source
      (S.box.chart.symm z) = mfderiv 𝓘(ℝ, Model p m) I S.box.chart (S.box.chart.symm z) :=
    mfderivWithin_of_isOpen S.box.chart.open_source hu
  rw [h₁]
  refine Bundle.TotalSpace.ext (S.apply_symm hz).symm (heq_of_eq ?_)
  exact S.newField_of_mem hz

theorem Setup.pos_newField (y : c.total) (hy : y ∉ S.morse.criticalPoints) :
    (0 : ℝ) < mfderiv (cobordismModel (n + 1 + 1)) 𝓘(ℝ) S.newValue y (S.newField y) := by
  by_cases h : y ∈ S.box.chart.target
  · have hu := S.symm_mem h
    set u := S.box.chart.symm y with hud
    have hyu : y = S.box.chart u := (S.apply_symm h).symm
    have hv : valueDeriv u ≠ 0 := fun h0 => hy (by
      rw [hyu]
      exact (S.isCriticalPoint_apply_iff hu).2 h0)
    have h₁ := S.mfderiv_newValue_apply hu (S.factor u • HandleSlide.field u)
    have h₂ : 0 < S.box.scale * valueDeriv u (S.factor u • HandleSlide.field u) := by
      rw [map_smul, smul_eq_mul]
      exact mul_pos S.box.scale_pos (mul_pos (S.factor_pos hu) (valueDeriv_field_pos hv))
    rw [← h₁] at h₂
    rw [hyu]
    have h₃ := S.newField_apply hu
    change (0 : ℝ) < (show cobordismSpace (n + 1 + 1) →L[ℝ] ℝ from
      mfderiv (cobordismModel (n + 1 + 1)) 𝓘(ℝ) S.newValue (S.box.chart u))
        (show cobordismSpace (n + 1 + 1) from S.newField (S.box.chart u))
    rw [h₃]
    exact h₂
  · have hc : y ∉ S.core := fun hc => h (S.core_subset_target hc)
    rw [S.newField_of_notMem_core hc, (S.newValue_eventuallyEq_off hc).mfderiv_eq]
    exact ξ.pos y fun hf => hy ((S.isCriticalPoint_off hc).2 hf)

theorem Setup.exists_criticalChart {i j : ℕ} (hj : j = n + 1 + 2 - i) (hi : i ≤ n + 1 + 2)
    (η : Π x : c.total, TangentSpace (cobordismModel (n + 1 + 1)) x) (hη : η = S.newField)
    (μ : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) → Model p m)
    (ν : Model p m → EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j)) (T : Set (Model p m))
    (hT : IsOpen T) (hμ : ContDiffOn ℝ ∞ μ (HandleSlide.box i j)) (hν : ContDiffOn ℝ ∞ ν T)
    (hμT : MapsTo μ (HandleSlide.box i j) T) (hνT : MapsTo ν T (HandleSlide.box i j))
    (hνμ : ∀ z ∈ HandleSlide.box i j, ν (μ z) = z) (hμν : ∀ u ∈ T, μ (ν u) = u)
    (hcore : ∀ z ∈ HandleSlide.box i j, |(μ z).1| ≤ 7 / 2 ∧ sqr (μ z) ≤ 4)
    (hval : ∀ z ∈ HandleSlide.box i j, value (μ z) = value (μ 0) - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    (hfield : ∀ z ∈ HandleSlide.box i j,
      fderiv ℝ μ z (-z.1, z.2) = HandleSlide.field (μ z)) :
    ∃ D : S.morse.CriticalChart η (S.box.chart (μ 0)), D.index = i := by
  subst hj hη
  set I := cobordismModel (n + 1 + 1) with hI
  set s : ℝ := √S.box.scale with hs
  have hs0 : 0 < s := sqrt_pos.2 S.box.scale_pos
  have hss : s ^ 2 = S.box.scale := sq_sqrt S.box.scale_pos.le
  have hsrc : ∀ z ∈ HandleSlide.box i (n + 1 + 2 - i), μ z ∈ S.box.chart.source := fun z hz =>
    S.mem_source_of_core (hcore z hz).1 (hcore z hz).2
  set D₀ : Set (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) :=
    {z | s⁻¹ • z ∈ HandleSlide.box i (n + 1 + 2 - i)} with hD₀
  have hD₀o : IsOpen D₀ := (isOpen_box _ _).preimage (continuous_const_smul _)
  set T₀ : Set c.total := {y | y ∈ S.box.chart.target ∧ S.box.chart.symm y ∈ T} with hT₀
  have hT₀o : IsOpen T₀ :=
    S.box.chart.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage S.box.chart.open_target hT
  have hμs : ContDiffOn ℝ ∞ (fun z => μ (s⁻¹ • z)) D₀ :=
    hμ.comp (contDiff_id.const_smul _).contDiffOn fun z hz => hz
  set P : PartialDiffeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) I
      (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) c.total ∞ :=
    { toFun := fun z => S.box.chart (μ (s⁻¹ • z))
      invFun := fun y => s • ν (S.box.chart.symm y)
      source := D₀
      target := T₀
      map_source' := fun z hz => ⟨S.map_mem (hsrc _ hz), by
        rw [S.symm_apply (hsrc _ hz)]
        exact hμT hz⟩
      map_target' := fun y hy => by
        change s⁻¹ • s • ν (S.box.chart.symm y) ∈ HandleSlide.box _ _
        rw [inv_smul_smul₀ hs0.ne']
        exact hνT hy.2
      left_inv' := fun z hz => by
        rw [S.symm_apply (hsrc _ hz), hνμ _ hz, smul_inv_smul₀ hs0.ne']
      right_inv' := fun y hy => by
        rw [inv_smul_smul₀ hs0.ne', hμν _ hy.2, S.apply_symm hy.1]
      open_source := hD₀o
      open_target := hT₀o
      contMDiffOn_toFun := S.box.chart.contMDiffOn_toFun.comp hμs.contMDiffOn
        fun z hz => hsrc _ hz
      contMDiffOn_invFun := by
        have h₁ : ContMDiffOn I 𝓘(ℝ, Model p m) ∞ S.box.chart.symm T₀ :=
          S.box.chart.contMDiffOn_invFun.mono fun y hy => hy.1
        have h₂ : ContDiffOn ℝ ∞ (fun u => s • ν u) T := hν.const_smul s
        exact h₂.contMDiffOn.comp h₁ fun y hy => hy.2 } with hP
  set D : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) := ⟨D₀, hD₀o⟩ with hD
  have h0 : (0 : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) ∈ D := by
    change s⁻¹ • (0 : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) ∈
      HandleSlide.box _ _
    rw [smul_zero]
    exact zero_mem_box _ _
  have hval' : ∀ z : D, S.morse (P z.1) =
      S.morse (S.box.chart (μ 0)) - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2 := by
    intro z
    have hz : s⁻¹ • z.1 ∈ HandleSlide.box i (n + 1 + 2 - i) := z.2
    have h0b : (0 : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) ∈
        HandleSlide.box _ _ := zero_mem_box _ _
    change S.newValue (S.box.chart (μ (s⁻¹ • z.1))) =
      S.newValue (S.box.chart (μ 0)) - _ + _
    rw [S.newValue_apply (hsrc _ hz), S.newValue_apply (hsrc _ h0b), hval _ hz, Prod.smul_fst,
      Prod.smul_snd, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, mul_pow,
      mul_pow, inv_pow, hss]
    have := S.box.scale_pos.ne'
    field_simp
    ring
  have hPd : ∀ z ∈ D₀, IsLocalDiffeomorphAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) I ∞ P z :=
    fun z hz => P.isLocalDiffeomorphAt _ _ _ hz
  have hvald : ∀ z : D, IsLocalDiffeomorphAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) ∞
      (Subtype.val : D → _) z := by
    intro z
    have hle : D ≤ ⊤ := le_top
    have h₁ := Cancel.isLocalDiffeomorph_inclusion hle z
    have h₂ : IsLocalDiffeomorphAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) ∞
        (Subtype.val : (⊤ : TopologicalSpace.Opens
          (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i)))) → _)
        (TopologicalSpace.Opens.inclusion hle z) := by
      let Q : PartialDiffeomorph
          𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i)))
          (⊤ : TopologicalSpace.Opens
            (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))))
          (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) ∞ :=
        { toFun := Subtype.val
          invFun := fun y => ⟨y, trivial⟩
          source := univ
          target := univ
          map_source' := fun _ _ => mem_univ _
          map_target' := fun _ _ => mem_univ _
          left_inv' := fun _ _ => rfl
          right_inv' := fun _ _ => rfl
          open_source := isOpen_univ
          open_target := isOpen_univ
          contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
          contMDiffOn_invFun := by
            intro y _
            refine ContMDiffAt.contMDiffWithinAt ?_
            refine (contMDiffAt_iff_target).mpr ⟨?_, ?_⟩
            · exact (continuous_id.subtype_mk _).continuousAt
            · exact contMDiff_id.contMDiffAt }
      exact Q.isLocalDiffeomorphAt _ _ _ (mem_univ _)
    exact IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂)
  have hloc : ∀ z : D, IsLocalDiffeomorphAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) I ∞
      (fun w : D => P w.1) z :=
    fun z => IsLocalDiffeomorphAt.comp (hf := hvald z) (hg := hPd z.1 z.2)
  refine ⟨{ index := i
            index_le := hi
            domain := D
            zero_mem := h0
            toFun := fun w => P w.1
            isSmoothOpenEmbedding := {
              isOpenEmbedding := (openPartialHomeomorph P).isOpenEmbedding_restrict
              isLocalDiffeomorph := hloc }
            apply_zero := by
              change S.box.chart (μ (s⁻¹ • (0 : EuclideanSpace ℝ (Fin i) ×
                EuclideanSpace ℝ (Fin (n + 1 + 2 - i))))) = _
              rw [smul_zero]
            value := hval'
            field := fun z => ?_ }, rfl⟩
  have hz : s⁻¹ • z.1 ∈ HandleSlide.box i (n + 1 + 2 - i) := z.2
  set w := s⁻¹ • z.1 with hw
  have h₁ : MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) I P z.1 :=
    (hPd z.1 z.2).contMDiffAt.mdifferentiableAt (by simp)
  have h₂ := (RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val D z)
  have h₃ := (h₁.hasMFDerivAt.comp z h₂).mfderiv
  have hμd : DifferentiableAt ℝ μ w :=
    (hμ.contDiffAt ((isOpen_box _ _).mem_nhds hz)).differentiableAt (by simp)
  have hg : HasFDerivAt (fun v => μ (s⁻¹ • v))
      ((fderiv ℝ μ w).comp (s⁻¹ • ContinuousLinearMap.id ℝ _)) z.1 :=
    hμd.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).const_smul s⁻¹)
  have h₄ : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) I
      P z.1 = (S.derivative (μ w)).comp
        ((fderiv ℝ μ w).comp (s⁻¹ • ContinuousLinearMap.id ℝ _)) := by
    have h₅ := mfderiv_comp z.1 (S.mdifferentiableAt_chart (hsrc w hz))
      hg.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hg.fderiv] at h₅
    exact h₅
  change (show cobordismSpace (n + 1 + 1) from mfderiv
    𝓘(ℝ, EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (n + 1 + 2 - i))) I
      (P ∘ Subtype.val : D → c.total) z (-z.1.1, z.1.2)) =
    (show cobordismSpace (n + 1 + 1) from S.newField (S.box.chart (μ w)))
  rw [h₃, S.newField_apply (hsrc _ hz), h₄]
  change S.derivative (μ w) (fderiv ℝ μ w (s⁻¹ • (-z.1.1, z.1.2))) =
    S.derivative (μ w) (S.factor (μ w) • HandleSlide.field (μ w))
  have h₆ : s⁻¹ • (-z.1.1, z.1.2) = (-w.1, w.2) := by
    refine Prod.ext ?_ rfl
    change s⁻¹ • -z.1.1 = -(s⁻¹ • z.1.1)
    rw [smul_neg]
  have h₇ : S.factor (μ w) = 1 := by
    rw [Setup.factor, cut_of_core (hcore _ hz).1 (hcore _ hz).2, sub_self, zero_mul, add_zero]
  rw [h₆, hfield _ hz, h₇, one_smul]

end Novikov.SmoothCobordism.HandleSlide
