module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace Novikov

theorem exists_radial_profile {r₀ : ℝ} (h1 : 1 < r₀) :
    ∃ (f g : ℝ → ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ StrictMono f ∧ f 0 = 1 ∧
      (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧ (∀ x, x ≤ f x) ∧ ∀ x, r₀ ≤ x → f x = x := by
  set a := (1 + r₀) / 2 with ha
  have ar : a < r₀ := by linarith
  have a0 : 0 < a := by linarith
  set μ : ℝ → ℝ := fun x => Real.smoothTransition ((x - a) / (r₀ - a)) with hμ
  have μs : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have μc : Continuous μ := μs.continuous
  have μ0 : ∀ x, 0 ≤ μ x := fun x => Real.smoothTransition.nonneg _
  have μ1 : ∀ x, μ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have μz : ∀ x, x ≤ a → μ x = 0 := fun x h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have μo : ∀ x, r₀ ≤ x → μ x = 1 := fun x h =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by linarith)]
      linarith)
  have ii : ∀ x y, IntervalIntegrable μ volume x y := fun x y => μc.intervalIntegrable x y
  set Mv := ∫ x in (0 : ℝ)..r₀, μ x with hM
  have Mb : Mv ≤ r₀ - a := by
    have e : Mv = (∫ x in (0 : ℝ)..a, μ x) + ∫ x in a..r₀, μ x :=
      (intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _)).symm
    have z : (∫ x in (0 : ℝ)..a, μ x) = 0 := by
      have q : EqOn μ (fun _ => 0) (uIcc 0 a) := fun x hx => by
        rw [uIcc_of_le a0.le] at hx
        exact μz x hx.2
      rw [intervalIntegral.integral_congr q, intervalIntegral.integral_zero]
    have b : (∫ x in a..r₀, μ x) ≤ ∫ _ in a..r₀, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ar.le (ii _ _) intervalIntegrable_const fun x _ => μ1 x
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at b
    rw [e, z, zero_add]
    exact b
  have d0 : 0 < r₀ - Mv := by linarith
  set c := (r₀ - 1 - Mv) / (r₀ - Mv) with hc
  have c0 : 0 < c := div_pos (by linarith) d0
  have c1 : 1 - c = 1 / (r₀ - Mv) := by
    rw [hc]
    field_simp
    ring
  have c1' : 0 ≤ 1 - c := by
    rw [c1]
    exact div_nonneg zero_le_one d0.le
  set f : ℝ → ℝ := fun r => 1 + c * r + (1 - c) * ∫ x in (0 : ℝ)..r, μ x with hf
  have fd : ∀ r, HasDerivAt f (c + (1 - c) * μ r) r := by
    intro r
    have a1 : HasDerivAt (fun r => 1 + c * r) c r := by
      have q := ((hasDerivAt_id r).const_mul c).const_add 1
      rwa [mul_one] at q
    have a2 : HasDerivAt (fun r => ∫ x in (0 : ℝ)..r, μ x) (μ r) r :=
      μc.integral_hasStrictDerivAt 0 r |>.hasDerivAt
    exact a1.add (a2.const_mul (1 - c))
  have fpos : ∀ r, 0 < c + (1 - c) * μ r := fun r =>
    add_pos_of_pos_of_nonneg c0 (mul_nonneg c1' (μ0 r))
  have fs : ContDiff ℝ ∞ f := by
    refine contDiff_infty_iff_deriv.2 ⟨fun r => (fd r).differentiableAt, ?_⟩
    have e : deriv f = fun r => c + (1 - c) * μ r := funext fun r => (fd r).deriv
    rw [e]
    exact contDiff_const.add (contDiff_const.mul μs)
  have fm : StrictMono f := strictMono_of_hasDerivAt_pos fd fpos
  have f0 : f 0 = 1 := by
    change 1 + c * 0 + (1 - c) * ∫ x in (0 : ℝ)..0, μ x = 1
    rw [intervalIntegral.integral_same, mul_zero, mul_zero, add_zero, add_zero]
  have big : ∀ r, r₀ ≤ r → f r = r := by
    intro r hr
    have e : (∫ x in (0 : ℝ)..r, μ x) = Mv + (r - r₀) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 r₀) (ii r₀ r)]
      have q : EqOn μ (fun _ => 1) (uIcc r₀ r) := fun x hx => by
        rw [uIcc_of_le hr] at hx
        exact μo x hx.1
      rw [intervalIntegral.integral_congr q, intervalIntegral.integral_const, smul_eq_mul,
        mul_one]
    have k : (1 - c) * (r₀ - Mv) = 1 := by
      rw [c1]
      field_simp
    change 1 + c * r + (1 - c) * ∫ x in (0 : ℝ)..r, μ x = r
    rw [e]
    linear_combination (-1 : ℝ) * k
  have anti : Antitone fun r => f r - r := by
    refine antitone_of_hasDerivAt_nonpos (f' := fun r => c + (1 - c) * μ r - 1)
      (fun r => (fd r).sub (hasDerivAt_id r)) fun r => ?_
    have := mul_le_mul_of_nonneg_left (μ1 r) c1'
    change c + (1 - c) * μ r - 1 ≤ 0
    linarith
  have ge : ∀ r, r ≤ f r := by
    intro r
    rcases le_total r₀ r with h | h
    · exact (big r h).ge
    · have q := anti h
      change f r₀ - r₀ ≤ f r - r at q
      rw [big r₀ le_rfl] at q
      linarith
  have low : ∀ r, r ≤ 0 → f r = 1 + c * r := by
    intro r hr
    have q : EqOn μ (fun _ => 0) (uIcc 0 r) := fun x hx => by
      rw [uIcc_of_ge hr] at hx
      exact μz x (hx.2.trans a0.le)
    change 1 + c * r + (1 - c) * ∫ x in (0 : ℝ)..r, μ x = 1 + c * r
    rw [intervalIntegral.integral_congr q, intervalIntegral.integral_zero, mul_zero, add_zero]
  have sur : Surjective f := by
    intro y
    set lo := min 0 ((y - 1) / c) with hlo
    set hi := max r₀ y with hhi
    have l : f lo ≤ y := by
      rw [low lo (min_le_left _ _)]
      have q : c * lo ≤ c * ((y - 1) / c) := mul_le_mul_of_nonneg_left (min_le_right _ _) c0.le
      rw [mul_div_cancel₀ _ c0.ne'] at q
      linarith
    have u : y ≤ f hi := by
      rw [big hi (le_max_left _ _)]
      exact le_max_right _ _
    have lh : lo ≤ hi := (min_le_left _ _).trans (by
      have := le_max_left r₀ y
      linarith)
    obtain ⟨x, -, e⟩ := intermediate_value_Icc lh fs.continuous.continuousOn ⟨l, u⟩
    exact ⟨x, e⟩
  set o := fm.orderIsoOfSurjective f sur with ho
  set H : ℝ ≃ₜ ℝ := o.toHomeomorph with hH
  have gs : ContDiff ℝ ∞ H.symm :=
    H.contDiff_symm_deriv (f' := fun r => c + (1 - c) * μ r) (fun r => (fpos r).ne') fd fs
  exact ⟨f, H.symm, fs, gs, fm, f0, fun x => H.symm_apply_apply x,
    fun x => H.apply_symm_apply x, ge, big⟩

theorem exists_squeeze (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (R δ' : ℝ), 0 < δ' ∧ ∃ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m) × ℝ)
        (EuclideanSpace ℝ (Fin m) × ℝ),
      ψ.source = {z | z ≠ (0, 1)} ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ z ∈ ψ.source, z.2 ∈ Icc (0 : ℝ) 1 → (ψ z).2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ w ∈ ψ.target, w.2 ∈ Icc (0 : ℝ) 1 → (ψ.symm w).2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ ψ.source, ((ψ z).2 = 1 ↔ z.2 = 1)) ∧
      (∀ z, R ≤ ‖z.1‖ ∨ z.2 ≤ δ' → ψ z = z) ∧
      (∀ z ∈ ψ.source, z.2 ∈ Icc (0 : ℝ) 1 → ¬(‖(ψ z).1‖ ≤ 1 ∧ δ ≤ (ψ z).2)) := by
  set r₀ := 1 + δ / 4 with hr₀
  set B := 1 - δ / 2 with hB
  have r1 : 1 < r₀ := by linarith
  have B0 : 0 < B := by linarith
  have Br : B * r₀ < 1 := by
    rw [hB, hr₀]
    nlinarith
  set k := (1 - δ) / B with hk
  have k0 : 0 ≤ k := div_nonneg (by linarith) B0.le
  have k1 : k < 1 := by
    rw [hk, div_lt_one B0]
    linarith
  have k2 : 0 < 1 - k ^ 2 := by nlinarith
  set A := Real.sqrt (1 / (1 - k ^ 2)) with hA
  have A0 : 0 < A := Real.sqrt_pos.2 (div_pos one_pos k2)
  have A2 : A ^ 2 = 1 / (1 - k ^ 2) := Real.sq_sqrt (div_nonneg zero_le_one k2.le)
  obtain ⟨f, g, fs, gs, fm, f0, gf, fg, fge, fbig⟩ := exists_radial_profile r1
  set ρ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ :=
    fun p => Real.sqrt (‖p.1‖ ^ 2 / A ^ 2 + p.2 ^ 2 / B ^ 2) with hρ
  have ρ0 : ∀ p, 0 ≤ ρ p := fun p => Real.sqrt_nonneg _
  have inner0 : ∀ p : EuclideanSpace ℝ (Fin m) × ℝ, 0 ≤ ‖p.1‖ ^ 2 / A ^ 2 + p.2 ^ 2 / B ^ 2 :=
    fun p => add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have ρsq : ∀ p, ρ p ^ 2 = ‖p.1‖ ^ 2 / A ^ 2 + p.2 ^ 2 / B ^ 2 := fun p =>
    Real.sq_sqrt (inner0 p)
  have ρ1 : ∀ p : EuclideanSpace ℝ (Fin m) × ℝ, ‖p.1‖ / A ≤ ρ p := by
    intro p
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have ρ2 : ∀ p : EuclideanSpace ℝ (Fin m) × ℝ, |p.2| / B ≤ ρ p := by
    intro p
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, sq_abs]
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have ρp : ∀ p, p ≠ 0 → 0 < ρ p := by
    intro p hp
    refine lt_of_le_of_ne (ρ0 p) fun e => hp ?_
    have a := ρ1 p
    have b := ρ2 p
    rw [← e] at a b
    have a' : ‖p.1‖ ≤ 0 := by
      rw [div_le_iff₀ A0, zero_mul] at a
      exact a
    have b' : |p.2| ≤ 0 := by
      rw [div_le_iff₀ B0, zero_mul] at b
      exact b
    exact Prod.ext (norm_le_zero_iff.1 a') (abs_nonpos_iff.1 b')
  have ρh : ∀ (a : ℝ), 0 ≤ a → ∀ p, ρ (a • p) = a * ρ p := by
    intro a ha p
    have e : ‖(a • p).1‖ ^ 2 / A ^ 2 + (a • p).2 ^ 2 / B ^ 2
        = a ^ 2 * (‖p.1‖ ^ 2 / A ^ 2 + p.2 ^ 2 / B ^ 2) := by
      rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg ha, smul_eq_mul]
      ring
    change Real.sqrt _ = a * Real.sqrt _
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
  have ρs : ∀ p, p ≠ 0 → ContDiffAt ℝ ∞ ρ p := by
    intro p hp
    have a : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin m) × ℝ =>
        ‖p.1‖ ^ 2 / A ^ 2 + p.2 ^ 2 / B ^ 2 :=
      ((contDiff_fst.norm_sq ℝ).div_const _).add ((contDiff_snd.pow 2).div_const _)
    refine a.contDiffAt.sqrt fun e => ?_
    have q : ρ p = 0 := by
      change Real.sqrt _ = 0
      rw [e, Real.sqrt_zero]
    exact (ρp p hp).ne' q
  set T : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ :=
    fun z => (z.1, 1 - z.2) with hT
  have TT : ∀ z, T (T z) = z := fun z => Prod.ext rfl (sub_sub_cancel 1 z.2)
  have Ts : ContDiff ℝ ∞ T := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have T0 : ∀ z, T z = 0 ↔ z = (0, 1) := by
    intro z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a : z.1 = 0 := (Prod.ext_iff.1 h).1
      have b : 1 - z.2 = 0 := (Prod.ext_iff.1 h).2
      exact Prod.ext a (show z.2 = 1 by linarith)
    · rw [h]
      exact Prod.ext rfl (sub_self 1)
  have f1 : ∀ x, 0 < x → 1 < f x := fun x hx => by
    have := fm hx
    rwa [f0] at this
  have g1 : ∀ y, 1 < y → 0 < g y := fun y hy => by
    by_contra c
    have := fm.monotone (not_lt.1 c)
    rw [fg, f0] at this
    linarith
  have gle : ∀ y, g y ≤ y := fun y => by
    have := fge (g y)
    rwa [fg] at this
  set F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ :=
    fun z => T ((f (ρ (T z)) / ρ (T z)) • T z) with hF
  set G : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ :=
    fun w => T ((g (ρ (T w)) / ρ (T w)) • T w) with hG
  have src : ∀ z : EuclideanSpace ℝ (Fin m) × ℝ, z ≠ (0, 1) → 0 < ρ (T z) := fun z hz =>
    ρp _ fun h => hz ((T0 z).1 h)
  have Fv : ∀ z, z ≠ (0, 1) → ρ (T (F z)) = f (ρ (T z)) := by
    intro z hz
    have a := src z hz
    have b := f1 _ a
    change ρ (T (T _)) = _
    rw [TT, ρh _ (div_nonneg (by linarith) a.le), div_mul_cancel₀ _ a.ne']
  have Gv : ∀ w, 1 < ρ (T w) → ρ (T (G w)) = g (ρ (T w)) := by
    intro w hw
    have a : 0 < ρ (T w) := zero_lt_one.trans hw
    change ρ (T (T _)) = _
    rw [TT, ρh _ (div_nonneg (g1 _ hw).le a.le), div_mul_cancel₀ _ a.ne']
  have maps : ∀ z, z ≠ (0, 1) → 1 < ρ (T (F z)) := fun z hz => by
    rw [Fv z hz]
    exact f1 _ (src z hz)
  have mapt : ∀ w, 1 < ρ (T w) → G w ≠ (0, 1) := by
    intro w hw h
    have a := Gv w hw
    rw [(T0 _).2 h] at a
    have z : ρ 0 = 0 := by
      have := ρh 0 le_rfl 0
      rwa [zero_smul, zero_mul] at this
    rw [z] at a
    exact (g1 _ hw).ne a
  have left : ∀ z, z ≠ (0, 1) → G (F z) = z := by
    intro z hz
    have a := src z hz
    have b := f1 _ a
    change T ((g (ρ (T (F z))) / ρ (T (F z))) • T (F z)) = z
    rw [Fv z hz, gf]
    change T ((ρ (T z) / f (ρ (T z))) • T (T ((f (ρ (T z)) / ρ (T z)) • T z))) = z
    rw [TT, smul_smul]
    have e : ρ (T z) / f (ρ (T z)) * (f (ρ (T z)) / ρ (T z)) = 1 := by
      have : f (ρ (T z)) ≠ 0 := by positivity
      field_simp
    rw [e, one_smul, TT]
  have right : ∀ w, 1 < ρ (T w) → F (G w) = w := by
    intro w hw
    have a : 0 < ρ (T w) := zero_lt_one.trans hw
    have b := g1 _ hw
    change T ((f (ρ (T (G w))) / ρ (T (G w))) • T (G w)) = w
    rw [Gv w hw, fg]
    change T ((ρ (T w) / g (ρ (T w))) • T (T ((g (ρ (T w)) / ρ (T w)) • T w))) = w
    rw [TT, smul_smul]
    have e : ρ (T w) / g (ρ (T w)) * (g (ρ (T w)) / ρ (T w)) = 1 := by
      field_simp
    rw [e, one_smul, TT]
  have So : IsOpen {z : EuclideanSpace ℝ (Fin m) × ℝ | z ≠ (0, 1)} := isOpen_ne
  have ρc : Continuous ρ := Real.continuous_sqrt.comp
    ((((continuous_norm.comp continuous_fst).pow 2).div_const _).add
      ((continuous_snd.pow 2).div_const _))
  have To : IsOpen {w : EuclideanSpace ℝ (Fin m) × ℝ | 1 < ρ (T w)} :=
    isOpen_lt continuous_const (ρc.comp Ts.continuous)
  have Fs : ContDiffOn ℝ ∞ F {z | z ≠ (0, 1)} := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have a := src z hz
    have b : ContDiffAt ℝ ∞ (fun z => ρ (T z)) z :=
      (ρs (T z) fun h => hz ((T0 z).1 h)).comp z Ts.contDiffAt
    exact Ts.contDiffAt.comp z (((fs.contDiffAt.comp z b).div b a.ne').smul Ts.contDiffAt)
  have Gs : ContDiffOn ℝ ∞ G {w | 1 < ρ (T w)} := by
    intro w hw
    refine ContDiffAt.contDiffWithinAt ?_
    have a : 0 < ρ (T w) := zero_lt_one.trans hw
    have nz : T w ≠ 0 := by
      intro h
      have z : ρ 0 = 0 := by
        have := ρh 0 le_rfl 0
        rwa [zero_smul, zero_mul] at this
      rw [h, z] at a
      exact lt_irrefl _ a
    have b : ContDiffAt ℝ ∞ (fun w => ρ (T w)) w := (ρs (T w) nz).comp w Ts.contDiffAt
    exact Ts.contDiffAt.comp w (((gs.contDiffAt.comp w b).div b a.ne').smul Ts.contDiffAt)
  let ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m) × ℝ) (EuclideanSpace ℝ (Fin m) × ℝ) :=
    { toFun := F
      invFun := G
      source := {z | z ≠ (0, 1)}
      target := {w | 1 < ρ (T w)}
      map_source' := fun z hz => maps z hz
      map_target' := fun w hw => mapt w hw
      left_inv' := fun z hz => left z hz
      right_inv' := fun w hw => right w hw
      open_source := So
      open_target := To
      continuousOn_toFun := Fs.continuousOn
      continuousOn_invFun := Gs.continuousOn }
  have F2 : ∀ z, (F z).2 = 1 - f (ρ (T z)) / ρ (T z) * (1 - z.2) := fun _ => rfl
  have G2 : ∀ w, (G w).2 = 1 - g (ρ (T w)) / ρ (T w) * (1 - w.2) := fun _ => rfl
  have far : ∀ z, r₀ ≤ ρ (T z) → F z = z := by
    intro z h
    have a : 0 < ρ (T z) := (zero_lt_one.trans r1).trans_le h
    change T ((f (ρ (T z)) / ρ (T z)) • T z) = z
    rw [fbig _ h, div_self a.ne', one_smul, TT]
  have range01 : ∀ z, z ≠ (0, 1) → z.2 ∈ Icc (0 : ℝ) 1 → (F z).2 ∈ Icc (0 : ℝ) 1 := by
    intro z hz ht
    rcases le_or_gt r₀ (ρ (T z)) with h | h
    · rw [far z h]
      exact ht
    have a := src z hz
    have b := f1 _ a
    have s0 : 0 ≤ 1 - z.2 := by linarith [ht.2]
    have p : 0 ≤ f (ρ (T z)) / ρ (T z) * (1 - z.2) :=
      mul_nonneg (div_nonneg (by linarith) a.le) s0
    have sb : 1 - z.2 ≤ B * ρ (T z) := by
      have q := ρ2 (T z)
      rw [div_le_iff₀ B0] at q
      have e : |(T z).2| = 1 - z.2 := abs_of_nonneg s0
      rw [e, mul_comm] at q
      exact q
    have fb : f (ρ (T z)) ≤ r₀ := by
      have := fm.monotone h.le
      rwa [fbig r₀ le_rfl] at this
    have q : f (ρ (T z)) / ρ (T z) * (1 - z.2) ≤ 1 := by
      have c : f (ρ (T z)) / ρ (T z) * (1 - z.2) ≤ f (ρ (T z)) / ρ (T z) * (B * ρ (T z)) :=
        mul_le_mul_of_nonneg_left sb (div_nonneg (by linarith) a.le)
      have d : f (ρ (T z)) / ρ (T z) * (B * ρ (T z)) = B * f (ρ (T z)) := by
        field_simp
      have e : B * f (ρ (T z)) ≤ B * r₀ := mul_le_mul_of_nonneg_left fb B0.le
      linarith
    rw [F2]
    exact ⟨by linarith, by linarith⟩
  refine ⟨r₀ * A, 1 - B * r₀, by linarith, ψ, rfl, Fs, Gs, range01, ?_, ?_, ?_, ?_⟩
  · intro w hw ht
    change 1 < ρ (T w) at hw
    have a : 0 < ρ (T w) := zero_lt_one.trans hw
    have b := g1 _ hw
    have s0 : 0 ≤ 1 - w.2 := by linarith [ht.2]
    have c0 : 0 ≤ g (ρ (T w)) / ρ (T w) := div_nonneg b.le a.le
    have c1 : g (ρ (T w)) / ρ (T w) ≤ 1 := by
      rw [div_le_one a]
      exact gle _
    have p := mul_nonneg c0 s0
    have q := mul_le_mul_of_nonneg_right c1 s0
    change (G w).2 ∈ Icc (0 : ℝ) 1
    rw [G2]
    exact ⟨by linarith [ht.1], by linarith⟩
  · intro z hz
    change (F z).2 = 1 ↔ z.2 = 1
    have a := src z hz
    have b : 0 < f (ρ (T z)) / ρ (T z) := div_pos (zero_lt_one.trans (f1 _ a)) a
    rw [F2]
    constructor
    · intro h
      have c : f (ρ (T z)) / ρ (T z) * (1 - z.2) = 0 := by linarith
      rcases mul_eq_zero.1 c with d | d
      · exact absurd d b.ne'
      · linarith
    · intro h
      rw [h, sub_self, mul_zero, sub_zero]
  · intro z h
    refine far z ?_
    rcases h with h | h
    · refine le_trans ?_ (ρ1 (T z))
      rw [le_div_iff₀ A0]
      exact h
    · refine le_trans ?_ (ρ2 (T z))
      rw [le_div_iff₀ B0]
      have e : r₀ * B ≤ 1 - z.2 := by
        rw [mul_comm]
        linarith
      exact e.trans (le_abs_self _)
  · intro z hz ht ⟨h1, h2⟩
    change ‖(F z).1‖ ≤ 1 at h1
    change δ ≤ (F z).2 at h2
    have a := maps z hz
    have t := range01 z hz ht
    have s0 : 0 ≤ (T (F z)).2 := sub_nonneg.2 t.2
    have s1 : (T (F z)).2 ≤ 1 - δ := by
      change 1 - (F z).2 ≤ 1 - δ
      linarith
    have n1 : ‖(T (F z)).1‖ ≤ 1 := h1
    have q := ρsq (T (F z))
    have u : ‖(T (F z)).1‖ ^ 2 / A ^ 2 ≤ 1 / A ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_one₀ (norm_nonneg _) n1
    have v : (T (F z)).2 ^ 2 / B ^ 2 ≤ k ^ 2 := by
      rw [hk, div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ s0 s1 2) (sq_nonneg _)
    have w : 1 / A ^ 2 = 1 - k ^ 2 := by
      rw [A2, one_div_one_div]
    have x : 1 < ρ (T (F z)) ^ 2 := one_lt_pow₀ a two_ne_zero
    linarith

end Novikov
