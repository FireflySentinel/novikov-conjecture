module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Novikov.PositiveDeterminantPath

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped ContDiff unitInterval Matrix

namespace Novikov.WallSurgery.Odd

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def germBump (r : ℝ) (x : E) : ℝ := Real.smoothTransition (2 - 2 * ‖x‖ ^ 2 / r ^ 2)

omit [FiniteDimensional ℝ E] in
theorem contDiff_germBump (r : ℝ) : ContDiff ℝ ∞ (germBump (E := E) r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem germBump_eq_one {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r / 2) : germBump r x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h₁ : ‖x‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h : 2 * ‖x‖ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem germBump_eq_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : r ≤ ‖x‖) : germBump r x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : r ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hr.le hx 2
  have h' : 2 ≤ 2 * ‖x‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

theorem exists_bound_deriv_smoothTransition :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hB s hs).trans (le_max_left _ _)
  have h : deriv Real.smoothTransition s = 0 := by
    rcases not_and_or.1 hs with h | h
    · have e : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [e.deriv_eq, deriv_const]
    · have e : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [e.deriv_eq, deriv_const]
  rw [h, norm_zero]
  exact le_max_right _ _

omit [FiniteDimensional ℝ E] in
theorem norm_fderiv_germBump_le {B r : ℝ} (hB : ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ B)
    (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r) (h : E) :
    ‖fderiv ℝ (germBump r) x h‖ ≤ 8 * B / r * ‖h‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hg := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul 2).mul_const
    (r ^ 2)⁻¹).const_sub 2
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 - 2 * ‖x‖ ^ 2 * (r ^ 2)⁻¹))
      (2 - 2 * ‖x‖ ^ 2 * (r ^ 2)⁻¹) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hc := hs.comp_hasFDerivAt x hg
  have e : germBump (E := E) r = Real.smoothTransition ∘
      fun y : E => 2 - 2 * ‖y‖ ^ 2 * (r ^ 2)⁻¹ := by
    funext y
    rw [germBump, div_eq_mul_inv]
    rfl
  have hD : fderiv ℝ (germBump r) x h =
      deriv Real.smoothTransition (2 - 2 * ‖x‖ ^ 2 * (r ^ 2)⁻¹) *
        -((r ^ 2)⁻¹ * (4 * inner ℝ x h)) := by
    rw [e, hc.fderiv]
    simp [two_nsmul]
    ring
  have hi : |inner ℝ x h| ≤ r * ‖h‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [hD, norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (r ^ 2)⁻¹),
    Real.norm_eq_abs (4 * _), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  calc _ ≤ B * ((r ^ 2)⁻¹ * (4 * (r * ‖h‖))) := by
        gcongr
        exact hB _
    _ ≤ 8 * B / r * ‖h‖ := by
      have e : B * ((r ^ 2)⁻¹ * (4 * (r * ‖h‖))) = 4 * (B / r * ‖h‖) := by
        field_simp
      have e' : 8 * B / r * ‖h‖ = 8 * (B / r * ‖h‖) := by ring
      have h0 : 0 ≤ B / r * ‖h‖ := mul_nonneg (div_nonneg hB0 hr.le) (norm_nonneg _)
      rw [e, e']
      linarith

structure IsCoreIsotopy (R : ℝ) (S : Set E) (ψ : ℝ × E → E) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  zero : ∀ x, ψ (0, x) = x
  injective_fderiv : ∀ τ x, Injective (fderiv ℝ (fun y => ψ (τ, y)) x)
  outside : ∀ τ x, R ≤ ‖x‖ → ψ (τ, x) = x
  core : ∀ τ, ∀ y ∈ S, ψ (τ, y) = y

omit [FiniteDimensional ℝ E] in
theorem isCoreIsotopy_snd (R : ℝ) (S : Set E) : IsCoreIsotopy R S (Prod.snd : ℝ × E → E) where
  smooth := contDiff_snd
  zero _ := rfl
  injective_fderiv τ x := by
    change Injective (fderiv ℝ (fun y : E => y) x)
    rw [fderiv_fun_id]
    exact injective_id
  outside _ _ _ := rfl
  core _ _ _ := rfl

omit [FiniteDimensional ℝ E] in
theorem IsCoreIsotopy.comp {R : ℝ} {S : Set E} {ψ₁ ψ₂ : ℝ × E → E} (h₂ : IsCoreIsotopy R S ψ₂)
    (h₁ : IsCoreIsotopy R S ψ₁) : IsCoreIsotopy R S fun q => ψ₂ (q.1, ψ₁ q) where
  smooth := h₂.smooth.comp (contDiff_fst.prodMk h₁.smooth)
  zero x := by
    change ψ₂ (0, ψ₁ (0, x)) = x
    rw [h₁.zero, h₂.zero]
  injective_fderiv τ x := by
    have d : ∀ {ψ : ℝ × E → E}, ContDiff ℝ ∞ ψ → Differentiable ℝ fun y => ψ (τ, y) := fun hψ =>
      (hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    change Injective (fderiv ℝ ((fun y => ψ₂ (τ, y)) ∘ fun y => ψ₁ (τ, y)) x)
    rw [fderiv_comp x (d h₂.smooth _) (d h₁.smooth _)]
    exact (h₂.injective_fderiv τ _).comp (h₁.injective_fderiv τ x)
  outside τ x hx := by
    change ψ₂ (τ, ψ₁ (τ, x)) = x
    rw [h₁.outside τ x hx, h₂.outside τ x hx]
  core τ y hy := by
    change ψ₂ (τ, ψ₁ (τ, y)) = y
    rw [h₁.core τ y hy, h₂.core τ y hy]

omit [FiniteDimensional ℝ E] in
theorem exists_isCoreIsotopy_step {B R r r₀ ε : ℝ}
    (hB : ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ B) (hr : 0 < r) (hrR : r ≤ R)
    (hr₀ : r < r₀) (hε : (8 * B + 1) * ε < 1) {S : Set E} {u : E → E}
    (hu : ContDiffOn ℝ ∞ u (ball 0 r₀)) (hu0 : u 0 = 0)
    (hdu : ∀ x, ‖x‖ ≤ r → ‖fderiv ℝ u x‖ ≤ ε) (hcore : ∀ y ∈ S, ‖y‖ ≤ r → u y = 0) :
    ∃ ψ : ℝ × (E) → E, IsCoreIsotopy R S ψ ∧
      ∀ x, ‖x‖ ≤ r / 2 → ψ (1, x) = x + u x := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg (fderiv ℝ u 0))
    (hdu 0 (by rw [norm_zero]; exact hr.le))
  have hbu : ContDiff ℝ ∞ fun x => germBump r x • u x := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases lt_or_ge ‖x‖ r₀ with h | h
    · exact (contDiff_germBump r).contDiffAt.smul
        (hu.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)))
    have e : (fun y => germBump r y • u y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (hr₀.trans_le h)] with y hy
      rw [germBump_eq_zero hr (le_of_lt hy), zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq e
  refine ⟨fun q => q.2 + Real.smoothTransition q.1 • (germBump r q.2 • u q.2),
    ⟨?_, fun x => ?_, fun τ x => ?_, fun τ x hx => ?_, fun τ y hy => ?_⟩, fun x hx => ?_⟩
  · exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hbu.comp contDiff_snd))
  · change x + Real.smoothTransition 0 • (germBump r x • u x) = x
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, zero_smul, add_zero]
  · change Injective (fderiv ℝ
      (fun y => y + Real.smoothTransition τ • (germBump r y • u y)) x)
    set t := Real.smoothTransition τ with ht
    have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
    have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
    rcases lt_or_ge r ‖x‖ with h | h
    · have e : (fun y => y + t • (germBump r y • u y)) =ᶠ[𝓝 x] fun y => y := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
        rw [germBump_eq_zero hr (le_of_lt hy), zero_smul, smul_zero, add_zero]
      rw [e.fderiv_eq, fderiv_fun_id]
      exact injective_id
    have hux : DifferentiableAt ℝ u x :=
      (hu.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        (h.trans_lt hr₀)))).differentiableAt (by simp)
    have hbx : DifferentiableAt ℝ (germBump (E := E) r) x :=
      (contDiff_germBump r).differentiable (by simp) x
    have hD := (hasFDerivAt_id x).add ((hbx.hasFDerivAt.smul hux.hasFDerivAt).const_smul t)
    change HasFDerivAt (fun y => y + t • (germBump r y • u y)) _ x at hD
    rw [hD.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    change v + t • (germBump r x • fderiv ℝ u x v + fderiv ℝ (germBump r) x v • u x) = 0 at hv
    have huv : ‖u x‖ ≤ ε * r := by
      have hm := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := u) (C := ε)
        (fun y hy => (hu.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hy).trans_lt hr₀)))).differentiableAt (by simp))
        (fun y hy => hdu y (mem_closedBall_zero_iff.1 hy))
        (mem_closedBall_self hr.le) (mem_closedBall_zero_iff.2 h)
      rw [hu0, sub_zero, sub_zero] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left h hε0)
    have h₁ : ‖germBump r x • fderiv ℝ u x v‖ ≤ ε * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ germBump r x from Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hdu x h) (norm_nonneg _))
    have h₂ : ‖fderiv ℝ (germBump r) x v • u x‖ ≤ 8 * B * ε * ‖v‖ := by
      rw [norm_smul]
      refine (mul_le_mul (norm_fderiv_germBump_le hB hr h v) huv (norm_nonneg _)
        (mul_nonneg (div_nonneg (by positivity) hr.le) (norm_nonneg _))).trans_eq ?_
      field_simp
    have hv' : ‖v‖ ≤ (8 * B + 1) * ε * ‖v‖ := by
      have e : v = -(t • (germBump r x • fderiv ℝ u x v + fderiv ℝ (germBump r) x v • u x)) :=
        eq_neg_of_add_eq_zero_left hv
      calc ‖v‖ = ‖t • (germBump r x • fderiv ℝ u x v + fderiv ℝ (germBump r) x v • u x)‖ := by
            conv_lhs => rw [e]
            rw [norm_neg]
        _ ≤ ‖germBump r x • fderiv ℝ u x v + fderiv ℝ (germBump r) x v • u x‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht0]
            exact mul_le_of_le_one_left (norm_nonneg _) ht1
        _ ≤ ε * ‖v‖ + 8 * B * ε * ‖v‖ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
        _ = (8 * B + 1) * ε * ‖v‖ := by ring
    have h0 : ‖v‖ = 0 := by
      by_contra hne
      have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      exact absurd hv' (not_le.2 (mul_lt_of_lt_one_left hp hε))
    exact norm_eq_zero.1 h0
  · change x + Real.smoothTransition τ • (germBump r x • u x) = x
    rw [germBump_eq_zero hr (hrR.trans hx), zero_smul, smul_zero, add_zero]
  · change y + Real.smoothTransition τ • (germBump r y • u y) = y
    rcases le_or_gt ‖y‖ r with h | h
    · rw [hcore y hy h, smul_zero, smul_zero, add_zero]
    · rw [germBump_eq_zero hr h.le, zero_smul, smul_zero, add_zero]
  · change x + Real.smoothTransition 1 • (germBump r x • u x) = x + u x
    rw [Real.smoothTransition.one_of_one_le le_rfl, germBump_eq_one hr hx, one_smul, one_smul]

theorem exists_isCoreIsotopy_linear {S : Set E} (D : E →L[ℝ] E) (Γ : I → E →L[ℝ] E)
    (hΓp : ∀ x, Continuous fun s => Γ s x) (hΓ0 : Γ 0 = ContinuousLinearMap.id ℝ E) (hΓ1 : Γ 1 = D)
    (hΓi : ∀ s, Injective (Γ s)) (hΓf : ∀ s, ∀ y ∈ S, Γ s y = y) {R : ℝ} (hR : 0 < R) :
    ∃ ψ : ℝ × E → E, IsCoreIsotopy R S ψ ∧ ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → ψ (1, x) = D x := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_smoothTransition
  have hΓc : Continuous Γ := continuous_clm_apply.2 hΓp
  set ε : ℝ := (8 * B + 2)⁻¹ with hε
  have hε0 : 0 < ε := inv_pos.2 (by positivity)
  have hε1 : (8 * B + 1) * ε < 1 := by
    rw [hε, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hunit : ∀ s, IsUnit (Γ s) := fun s => by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hΓi s, (LinearMap.injective_iff_surjective (f := (Γ s).toLinearMap)).1 (hΓi s)⟩
  set F : I × I → (E) →L[ℝ] (E) := fun q => Γ q.2 * Ring.inverse (Γ q.1) - 1 with hF
  have hFc : Continuous F := by
    have h : Continuous fun q : I × I => Ring.inverse (Γ q.1) := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      obtain ⟨u, hu⟩ := hunit q.1
      have hi : ContinuousAt Ring.inverse (Γ q.1) := hu ▸ NormedRing.inverse_continuousAt u
      exact hi.comp (f := fun q : I × I => Γ q.1) (hΓc.comp continuous_fst).continuousAt
    exact ((hΓc.comp continuous_snd).mul h).sub continuous_const
  have hFd : ∀ s, F (s, s) = 0 := fun s => by
    rw [hF]
    dsimp only
    rw [Ring.mul_inverse_cancel _ (hunit s), sub_self]
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hFc) ε hε0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set pt : ℕ → I := fun j => projIcc 0 1 zero_le_one (j / (n + 1)) with hpt
  have hstep : ∀ j, ‖F (pt j, pt (j + 1))‖ < ε := by
    intro j
    have hd : dist (pt j) (pt (j + 1)) < δ := by
      have h := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul ((j : ℝ) / (n + 1))
        (((j + 1 : ℕ) : ℝ) / (n + 1))
      rw [NNReal.coe_one, one_mul] at h
      refine h.trans_lt (lt_of_le_of_lt (le_of_eq ?_) hn)
      rw [Real.dist_eq, Nat.cast_add_one, ← sub_div,
        show (j : ℝ) - (j + 1) = -1 by ring, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    have h := hFδ (a := (pt j, pt j)) (b := (pt j, pt (j + 1))) (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ hd)
    rwa [hFd, dist_zero_left] at h
  have hmain : ∀ j : ℕ, ∃ ψ : ℝ × (E) → E, IsCoreIsotopy R S ψ ∧
      ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → ψ (1, x) = Γ (pt j) x := by
    intro j
    induction j with
    | zero =>
      refine ⟨Prod.snd, isCoreIsotopy_snd R S, 1, one_pos, fun x _ => ?_⟩
      have h : pt 0 = 0 := by
        rw [hpt]
        dsimp only
        rw [Nat.cast_zero, zero_div, projIcc_left]
        rfl
      rw [h, hΓ0]
      rfl
    | succ j ih =>
      obtain ⟨ψ, hψ, ρ, hρ, hρe⟩ := ih
      set E₁ := F (pt j, pt (j + 1)) with hE
      have hEu : ∀ y ∈ S, E₁ y = 0 := by
        intro y hy
        have hi : Ring.inverse (Γ (pt j)) y = y := by
          have h := congrArg (fun L : E →L[ℝ] E => L y)
            (Ring.inverse_mul_cancel _ (hunit (pt j)))
          change Ring.inverse (Γ (pt j)) (Γ (pt j) y) = y at h
          rwa [hΓf _ y hy] at h
        change Γ (pt (j + 1)) (Ring.inverse (Γ (pt j)) y) - y = 0
        rw [hi, hΓf _ y hy, sub_self]
      obtain ⟨χ, hχ, hχe⟩ := exists_isCoreIsotopy_step (r := R) (r₀ := R + 1) (R := R) (ε := ε)
        hB hR le_rfl (by linarith) hε1 (S := S) (u := E₁) E₁.contDiff.contDiffOn (map_zero E₁)
        (fun x _ => by
          rw [E₁.fderiv]
          exact (hstep j).le) (fun y hy _ => hEu y hy)
      set ρ' := min ρ (R / 2 / (‖Γ (pt j)‖ + 1)) with hρ'
      refine ⟨fun q => χ (q.1, ψ q), hχ.comp hψ, ρ', lt_min hρ (by positivity), fun x hx => ?_⟩
      change χ (1, ψ (1, x)) = _
      rw [hρe x (hx.trans (min_le_left _ _))]
      have hsmall : ‖Γ (pt j) x‖ ≤ R / 2 := by
        have h₁ := hx.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h₁
        refine ((Γ (pt j)).le_opNorm x).trans (le_trans ?_ h₁)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      rw [hχe _ hsmall]
      have h := congrArg (fun L : (E) →L[ℝ] (E) => L (Γ (pt j) x))
        (sub_add_cancel (Γ (pt (j + 1)) * Ring.inverse (Γ (pt j))) 1)
      have hi : Ring.inverse (Γ (pt j)) (Γ (pt j) x) = x :=
        congrArg (fun L : (E) →L[ℝ] (E) => L x)
          (Ring.inverse_mul_cancel _ (hunit (pt j)))
      change E₁ (Γ (pt j) x) + Γ (pt j) x =
        Γ (pt (j + 1)) (Ring.inverse (Γ (pt j)) (Γ (pt j) x)) at h
      rw [hi] at h
      rw [add_comm]
      exact h
  obtain ⟨ψ, hψ, ρ, hρ, hρe⟩ := hmain (n + 1)
  have h1 : pt (n + 1) = 1 := by
    rw [hpt]
    dsimp only
    rw [Nat.cast_add_one, div_self (by positivity), projIcc_right]
    rfl
  exact ⟨ψ, hψ, ρ, hρ, fun x hx => by rw [hρe x hx, h1, hΓ1]⟩

theorem exists_isCoreIsotopy_germ (K : Submodule ℝ E) {φ : E → E} {r₀ R : ℝ} (hr₀ : 0 < r₀)
    (hφ : ContDiffOn ℝ ∞ φ (ball 0 r₀)) (hcore : ∀ y ∈ K, ‖y‖ < r₀ → φ y = y)
    (Γ : I → E →L[ℝ] E) (hΓp : ∀ x, Continuous fun s => Γ s x)
    (hΓ0 : Γ 0 = ContinuousLinearMap.id ℝ E) (hΓ1 : Γ 1 = fderiv ℝ φ 0)
    (hΓi : ∀ s, Injective (Γ s)) (hΓf : ∀ s, ∀ y ∈ K, Γ s y = y) (hR : 0 < R) :
    ∃ ψ : ℝ × E → E, IsCoreIsotopy R (K : Set E) ψ ∧ ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → ψ (1, x) = φ x := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_smoothTransition
  set D := fderiv ℝ φ 0 with hDdef
  have h0 : (0 : E) ∈ ball (0 : E) r₀ := mem_ball_self hr₀
  have hφ0 : φ 0 = 0 := hcore 0 K.zero_mem (by rw [norm_zero]; exact hr₀)
  have hφd : DifferentiableAt ℝ φ 0 :=
    (hφ.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
  have hD : ∀ y ∈ K, D y = y := fun y hy => by
    rw [← hΓ1]
    exact hΓf 1 y hy
  have hDinj : Injective D := hΓ1 ▸ hΓi 1
  set De : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (D : E →ₗ[ℝ] E) hDinj).toContinuousLinearEquiv with hDe
  have hDeD : ∀ x, De x = D x := fun _ => rfl
  have hDi : ∀ y ∈ K, De.symm y = y := fun y hy => by
    rw [De.symm_apply_eq, hDeD, hD y hy]
  set φ' : E → E := fun x => φ (De.symm x) with hφ'
  set r₁ := r₀ / (‖(De.symm : E →L[ℝ] E)‖ + 1) with hr₁
  have hr₁0 : 0 < r₁ := div_pos hr₀
    (add_pos_of_nonneg_of_pos (norm_nonneg (De.symm : E →L[ℝ] E)) one_pos)
  have hmaps : ∀ x ∈ ball (0 : E) r₁, De.symm x ∈ ball (0 : E) r₀ := by
    intro x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [hr₁, lt_div_iff₀ (add_pos_of_nonneg_of_pos
      (norm_nonneg (De.symm : E →L[ℝ] E)) one_pos)] at hx
    refine lt_of_le_of_lt ((De.symm : E →L[ℝ] E).le_opNorm x) (lt_of_le_of_lt ?_ hx)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hφ's : ContDiffOn ℝ ∞ φ' (ball 0 r₁) :=
    hφ.comp De.symm.contDiff.contDiffOn hmaps
  set u : E → E := fun x => φ' x - x with hu
  have hus : ContDiffOn ℝ ∞ u (ball 0 r₁) := hφ's.sub contDiffOn_id
  have hu0 : u 0 = 0 := by
    rw [hu, hφ']
    dsimp only
    rw [map_zero, hφ0, sub_zero]
  have hdu0 : fderiv ℝ u 0 = 0 := by
    have h₀ : HasFDerivAt φ D (De.symm 0) := by
      rw [map_zero]
      exact hφd.hasFDerivAt
    have h₁ : HasFDerivAt φ' (D ∘L (De.symm : E →L[ℝ] E)) 0 :=
      HasFDerivAt.comp 0 h₀ De.symm.hasFDerivAt
    have h₂ : D ∘L (De.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ _ :=
      ContinuousLinearMap.ext fun x => De.apply_symm_apply x
    rw [h₂] at h₁
    have h₃ := h₁.sub (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
    rw [sub_self] at h₃
    exact h₃.fderiv
  set ε : ℝ := (8 * B + 2)⁻¹ with hε
  have hε0 : 0 < ε := inv_pos.2 (by positivity)
  have hε1 : (8 * B + 1) * ε < 1 := by
    rw [hε, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hcont : ContinuousAt (fderiv ℝ u) 0 :=
    (hus.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
      (ball_mem_nhds _ hr₁0)
  obtain ⟨η, hη, hηe⟩ := Metric.continuousAt_iff.1 hcont ε hε0
  set r := min (min (η / 2) (r₁ / 2)) R with hr
  have hr0 : 0 < r := lt_min (lt_min (half_pos hη) (half_pos hr₁0)) hR
  have hrη : r < η := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have hrr₁ : r < r₁ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₁0)
  have hucore : ∀ y ∈ (K : Set E), ‖y‖ ≤ r → u y = 0 := by
    intro y hy hyr
    have h := hmaps y (mem_ball_zero_iff.2 (hyr.trans_lt hrr₁))
    rw [hDi y hy, mem_ball_zero_iff] at h
    rw [hu, hφ']
    dsimp only
    rw [hDi y hy, hcore y hy h, sub_self]
  obtain ⟨χ, hχ, hχe⟩ := exists_isCoreIsotopy_step (R := R) (S := (K : Set E)) hB hr0
    (min_le_right _ _) hrr₁ hε1 hus hu0 (fun x hx => by
      have h := hηe (x := x) (by rw [dist_zero_right]; exact hx.trans_lt hrη)
      rw [hdu0, dist_zero_right] at h
      exact h.le) hucore
  obtain ⟨ψ, hψ, ρ, hρ, hρe⟩ := exists_isCoreIsotopy_linear (S := (K : Set E)) D Γ hΓp hΓ0 hΓ1
    hΓi hΓf hR
  have hDn : 0 < ‖D‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg D) one_pos
  set ρ' := min ρ (r / 2 / (‖D‖ + 1)) with hρ'
  refine ⟨fun q => χ (q.1, ψ q), hχ.comp hψ, ρ', lt_min hρ (div_pos (half_pos hr0) hDn),
    fun x hx => ?_⟩
  change χ (1, ψ (1, x)) = _
  rw [hρe x (hx.trans (min_le_left _ _))]
  have hsmall : ‖D x‖ ≤ r / 2 := by
    have h₁ := hx.trans (min_le_right _ _)
    rw [le_div_iff₀ hDn] at h₁
    refine (D.le_opNorm x).trans (le_trans ?_ h₁)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  rw [hχe _ hsmall, hu, hφ']
  dsimp only
  rw [add_sub_cancel, ← hDeD, De.symm_apply_apply]

end Abstract

section Product

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_path_fixing_fst (D : (V × W) →L[ℝ] (V × W)) (hD : ∀ y : V, D (y, 0) = (y, 0))
    (hdet : 0 < D.det) :
    ∃ Γ : I → (V × W) →L[ℝ] (V × W), (∀ x, Continuous fun s => Γ s x) ∧ Γ 0 = ContinuousLinearMap.id ℝ _ ∧ Γ 1 = D ∧
      (∀ s, Injective (Γ s)) ∧ ∀ s y, Γ s (y, 0) = (y, 0) := by
  set M : W →ₗ[ℝ] V := LinearMap.fst ℝ V W ∘ₗ D.toLinearMap ∘ₗ LinearMap.inr ℝ V W with hM
  set N : W →ₗ[ℝ] W := LinearMap.snd ℝ V W ∘ₗ D.toLinearMap ∘ₗ LinearMap.inr ℝ V W with hN
  have hDv : ∀ (y : V) (v : W), D (y, v) = (y + M v, N v) := by
    intro y v
    have e : (y, v) = (y, (0 : W)) + ((0 : V), v) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [e, map_add, hD]
    exact Prod.ext rfl (zero_add _)
  have hDinj : Injective D := by
    have h : (D : (V × W) →ₗ[ℝ] (V × W)).det ≠ 0 := hdet.ne'
    exact (LinearMap.equivOfDetNeZero _ h).injective
  have hNinj : Injective N := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h : D (-(M v), v) = 0 := by
      rw [hDv, hv, neg_add_cancel]
      rfl
    exact congrArg Prod.snd (hDinj (h.trans (map_zero D).symm))
  set Ne : W ≃ₗ[ℝ] W := LinearEquiv.ofInjectiveEndo N hNinj with hNe
  set S : ℝ → (V × W) →ₗ[ℝ] (V × W) := fun s =>
    LinearMap.id + s • (LinearMap.inl ℝ V W ∘ₗ M ∘ₗ Ne.symm.toLinearMap ∘ₗ LinearMap.snd ℝ V W)
    with hS
  have hSv : ∀ (s : ℝ) (y : V) (v : W), S s (y, v) = (y + s • M (Ne.symm v), v) := by
    intro s y v
    refine Prod.ext rfl ?_
    change v + s • (0 : W) = v
    rw [smul_zero, add_zero]
  have hSinj : ∀ s, Injective (S s) := by
    intro s
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, v⟩ := x
    rw [hSv, Prod.mk_eq_zero] at hx
    obtain ⟨h₁, h₂⟩ := hx
    subst h₂
    rw [map_zero, map_zero, smul_zero, add_zero] at h₁
    rw [h₁]
    rfl
  have hSc : Continuous fun s => (S s).det := by
    have h : Continuous fun s : ℝ => (S s).toContinuousLinearMap := by
      have e : (fun s : ℝ => (S s).toContinuousLinearMap) = fun s => ContinuousLinearMap.id ℝ _ +
          s • (LinearMap.inl ℝ V W ∘ₗ M ∘ₗ Ne.symm.toLinearMap ∘ₗ
            LinearMap.snd ℝ V W).toContinuousLinearMap := funext fun s => rfl
      rw [e]
      fun_prop
    exact ContinuousLinearMap.continuous_det.comp h
  have hSpos : 0 < (S 1).det := by
    have h0 : (S 0).det = 1 := by
      have e : S 0 = LinearMap.id := by rw [hS]; simp
      rw [e, LinearMap.det_id]
    by_contra h
    have hmem : (0 : ℝ) ∈ Icc ((S 1).det) ((S 0).det) := ⟨le_of_not_gt h, by
      rw [h0]; exact zero_le_one⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' zero_le_one hSc.continuousOn hmem
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ (hSinj s))).ne_zero hs
  have hDS : (D : (V × W) →ₗ[ℝ] (V × W)) = S 1 ∘ₗ (LinearMap.id.prodMap N) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, v⟩ := x
    change D (y, v) = S 1 (y, N v)
    rw [hDv, hSv, one_smul]
    congr 3
    exact (Ne.symm_apply_apply v).symm
  have hNdet : 0 < LinearMap.det N := by
    have h : LinearMap.det (D : (V × W) →ₗ[ℝ] (V × W)) = LinearMap.det (S 1) * LinearMap.det N := by
      rw [hDS, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    have h' : 0 < LinearMap.det (D : (V × W) →ₗ[ℝ] (V × W)) := hdet
    rw [h] at h'
    exact pos_of_mul_pos_right h' hSpos.le
  classical
  let b := Module.finBasis ℝ W
  set Am := LinearMap.toMatrix b b N with hAm
  have hAdet : 0 < Am.det := by rwa [hAm, LinearMap.det_toMatrix]
  obtain ⟨γ, hγ⟩ := Novikov.joinedIn_one_of_det_pos Am hAdet
  set Ns : I → W →ₗ[ℝ] W := fun s => Matrix.toLin b b (γ s) with hNs
  have hNsinj : ∀ s, Injective (Ns s) := by
    intro s
    have h : LinearMap.det (Ns s) ≠ 0 := by
      rw [hNs]
      dsimp only
      rw [LinearMap.det_toLin]
      exact hγ s
    exact (LinearMap.equivOfDetNeZero _ h).injective
  set Γ : I → (V × W) →L[ℝ] (V × W) := fun s =>
    (LinearMap.coprod (LinearMap.inl ℝ V W)
      ((s : ℝ) • (LinearMap.inl ℝ V W ∘ₗ M) +
        LinearMap.inr ℝ V W ∘ₗ Ns s)).toContinuousLinearMap with hΓ
  have hΓv : ∀ (s : I) (y : V) (v : W), Γ s (y, v) = (y + (s : ℝ) • M v, Ns s v) := by
    intro s y v
    change (y, (0 : W)) + ((s : ℝ) • (M v, (0 : W)) + ((0 : V), Ns s v)) = _
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add]
  have hNsv : ∀ v : W, Continuous fun s => Ns s v := by
    intro v
    have h : Continuous fun s => (γ s : Matrix (Fin (Module.finrank ℝ W))
        (Fin (Module.finrank ℝ W)) ℝ) := γ.continuous
    have e : (fun s => Ns s v) = fun s => ∑ j, ((γ s).mulVec (b.repr v)) j • b j := by
      funext s
      rw [hNs]
      exact Matrix.toLin_apply b b (γ s) v
    rw [e]
    refine continuous_finsetSum _ fun j _ => Continuous.smul ?_ continuous_const
    exact (continuous_apply j).comp (h.matrix_mulVec continuous_const)
  refine ⟨Γ, ?_, ?_, ?_, fun s => ?_, fun s y => ?_⟩
  · intro x
    obtain ⟨y, v⟩ := x
    simp only [hΓv]
    exact (continuous_const.add (continuous_subtype_val.smul continuous_const)).prodMk (hNsv v)
  · refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨y, v⟩ := x
    have h : Ns 0 v = v := by
      rw [hNs]
      dsimp only
      rw [γ.source, Matrix.toLin_one]
      rfl
    rw [hΓv, h, Set.Icc.coe_zero, zero_smul, add_zero]
    rfl
  · refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨y, v⟩ := x
    have h : Ns 1 v = N v := by
      rw [hNs]
      dsimp only
      rw [γ.target, hAm, Matrix.toLin_toMatrix]
    rw [hΓv, h, Set.Icc.coe_one, one_smul, hDv]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, v⟩ := x
    rw [hΓv, Prod.mk_eq_zero] at hx
    obtain ⟨h₁, h₂⟩ := hx
    have hv : v = 0 := (map_eq_zero_iff _ (hNsinj s)).1 h₂
    subst hv
    rw [map_zero, smul_zero, add_zero] at h₁
    rw [h₁]
    rfl
  · rw [hΓv, map_zero, map_zero, smul_zero, add_zero]

theorem exists_isotopy_germ_of_prod {φ : V × W → V × W} {r₀ R : ℝ} (hr₀ : 0 < r₀)
    (hφ : ContDiffOn ℝ ∞ φ (ball 0 r₀)) (hcore : ∀ y : V, ‖y‖ < r₀ → φ (y, 0) = (y, 0))
    (hdet : 0 < (fderiv ℝ φ 0).det) (hR : 0 < R) :
    ∃ ψ : ℝ × (V × W) → V × W, ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (0, x) = x) ∧
      (∀ τ x, Injective (fderiv ℝ (fun y => ψ (τ, y)) x)) ∧ (∀ τ x, R ≤ ‖x‖ → ψ (τ, x) = x) ∧
      (∀ τ y, ψ (τ, (y, 0)) = (y, 0)) ∧ ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → ψ (1, x) = φ x := by
  have h0 : (0 : V × W) ∈ ball (0 : V × W) r₀ := mem_ball_self hr₀
  have hφ0 : φ 0 = 0 := hcore 0 (by rw [norm_zero]; exact hr₀)
  have hφd : DifferentiableAt ℝ φ 0 :=
    (hφ.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
  set D := fderiv ℝ φ 0 with hDdef
  have hD : ∀ y : V, D (y, 0) = (y, 0) := by
    intro y
    have h₁ : HasFDerivAt (fun y' : V => φ (y', 0)) (D ∘L ContinuousLinearMap.inl ℝ V W) 0 :=
      HasFDerivAt.comp (g := φ) (f := fun y' : V => (y', (0 : W))) 0 hφd.hasFDerivAt
        (ContinuousLinearMap.inl ℝ V W).hasFDerivAt
    have h₂ : HasFDerivAt (fun y' : V => φ (y', 0)) (ContinuousLinearMap.inl ℝ V W) 0 := by
      refine (ContinuousLinearMap.inl ℝ V W).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : V) hr₀] with y' hy'
      exact hcore y' (mem_ball_zero_iff.1 hy')
    exact DFunLike.congr_fun (h₁.unique h₂) y
  obtain ⟨Γ, hΓp, hΓ0, hΓ1, hΓi, hΓf⟩ := exists_path_fixing_fst D hD hdet
  set n := Module.finrank ℝ (V × W) with hn
  set e : (V × W) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm with he
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.range ((e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap ∘ₗ
      LinearMap.inl ℝ V W) with hK
  set φE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => e (φ (e.symm x)) with hφE
  set cs : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] V × W)‖ + 1 with hcs
  set c : ℝ := ‖(e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1 with hc
  have hcs0 : 0 < cs := add_pos_of_nonneg_of_pos
    (norm_nonneg (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] V × W)) one_pos
  have hc0 : 0 < c := add_pos_of_nonneg_of_pos
    (norm_nonneg (e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n))) one_pos
  have hsymm : ∀ x, ‖e.symm x‖ ≤ cs * ‖x‖ := fun x =>
    ((e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] V × W).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hfwd : ∀ x, ‖e x‖ ≤ c * ‖x‖ := fun x =>
    ((e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hmaps : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r₀ / cs), e.symm x ∈ ball (0 : V × W) r₀ := by
    intro x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [lt_div_iff₀ hcs0, mul_comm] at hx
    exact (hsymm x).trans_lt hx
  have hφEs : ContDiffOn ℝ ∞ φE (ball 0 (r₀ / cs)) :=
    e.contDiff.comp_contDiffOn (hφ.comp e.symm.contDiff.contDiffOn hmaps)
  have hKmem : ∀ x ∈ K, ∃ y : V, x = e (y, 0) := by
    rintro x ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  have hφEc : ∀ x ∈ K, ‖x‖ < r₀ / cs → φE x = x := by
    intro x hx hxr
    obtain ⟨y, rfl⟩ := hKmem x hx
    have h := hmaps (e (y, 0)) (mem_ball_zero_iff.2 hxr)
    rw [e.symm_apply_apply, mem_ball_zero_iff] at h
    rw [hφE]
    dsimp only
    rw [e.symm_apply_apply, hcore y ((norm_fst_le (y, (0 : W))).trans_lt h)]
  set ΓE : I → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun s =>
    (e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L Γ s ∘L
      (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] V × W) with hΓE
  have hΓEv : ∀ s x, ΓE s x = e (Γ s (e.symm x)) := fun _ _ => rfl
  have hderiv : ΓE 1 = fderiv ℝ φE 0 := by
    have h₀ : HasFDerivAt φ D (e.symm 0) := by
      rw [map_zero]
      exact hφd.hasFDerivAt
    have h₁ : HasFDerivAt (fun x => φ (e.symm x))
        (D ∘L (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] V × W)) 0 :=
      HasFDerivAt.comp 0 h₀ e.symm.hasFDerivAt
    have h₂ : HasFDerivAt φE ((e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
        (D ∘L (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] V × W))) 0 :=
      (e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp 0 h₁
    rw [h₂.fderiv, ← hΓ1]
  obtain ⟨ψ, hψ, ρ, hρ, hρe⟩ := exists_isCoreIsotopy_germ K (φ := φE) (R := R / cs)
    (div_pos hr₀ hcs0) hφEs hφEc ΓE (fun x => e.continuous.comp (hΓp (e.symm x)))
    (ContinuousLinearMap.ext fun x => by
      rw [hΓEv, hΓ0]
      exact e.apply_symm_apply x)
    hderiv (fun s => e.injective.comp ((hΓi s).comp e.symm.injective))
    (fun s x hx => by
      obtain ⟨y, rfl⟩ := hKmem x hx
      rw [hΓEv, e.symm_apply_apply, hΓf]) (div_pos hR hcs0)
  refine ⟨fun q => e.symm (ψ (q.1, e q.2)),
    e.symm.contDiff.comp (hψ.smooth.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))),
    fun x => ?_, fun τ x => ?_, fun τ x hx => ?_, fun τ y => ?_, ρ / c, div_pos hρ hc0,
    fun x hx => ?_⟩
  · change e.symm (ψ (0, e x)) = x
    rw [hψ.zero, e.symm_apply_apply]
  · have d : Differentiable ℝ fun y => ψ (τ, y) :=
      (hψ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have h₁ : HasFDerivAt (fun y => ψ (τ, e y))
        (fderiv ℝ (fun y => ψ (τ, y)) (e x) ∘L
          (e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n))) x :=
      HasFDerivAt.comp (g := fun y => ψ (τ, y)) x (d _).hasFDerivAt e.hasFDerivAt
    have h₂ : HasFDerivAt (fun y => e.symm (ψ (τ, e y)))
        ((e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] V × W) ∘L
          (fderiv ℝ (fun y => ψ (τ, y)) (e x) ∘L
            (e : (V × W) →L[ℝ] EuclideanSpace ℝ (Fin n)))) x :=
      (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] V × W).hasFDerivAt.comp x h₁
    change Injective (fderiv ℝ (fun y => e.symm (ψ (τ, e y))) x)
    rw [h₂.fderiv]
    exact e.symm.injective.comp ((hψ.injective_fderiv τ (e x)).comp e.injective)
  · change e.symm (ψ (τ, e x)) = x
    rw [hψ.outside, e.symm_apply_apply]
    rw [div_le_iff₀ hcs0, mul_comm]
    have h := hsymm (e x)
    rw [e.symm_apply_apply] at h
    exact hx.trans h
  · change e.symm (ψ (τ, e (y, 0))) = (y, 0)
    rw [hψ.core τ (e (y, 0)) ⟨y, rfl⟩, e.symm_apply_apply]
  · change e.symm (ψ (1, e x)) = φ x
    rw [hρe (e x), hφE]
    · dsimp only
      rw [e.symm_apply_apply, e.symm_apply_apply]
    · rw [le_div_iff₀ hc0, mul_comm] at hx
      exact (hfwd x).trans hx

end Product

end Novikov.WallSurgery.Odd
