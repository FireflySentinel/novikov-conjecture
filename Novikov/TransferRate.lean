module

public import NovikovDefinitions.KernelEstimates

public import Novikov.Propagation
public import Novikov.BlockNorm

@[expose] public section

noncomputable section

open Filter Bost
open scoped Topology Matrix.Norms.Operator

namespace Novikov.Cut

def truncDegree (n : ℕ) := ⌈Real.log (n : ℝ)⌉₊

theorem truncDegree_tendsto : Tendsto truncDegree atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)



theorem radius_nonneg (n : ℕ) : 0 ≤ radius n := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show 0 < (1/32:ℝ) by norm_num)).comp tendsto_natCast_atTop_atTop

theorem truncDegree_mul_radius :
    Tendsto (fun n => (truncDegree n : ℝ) * radius n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => (truncDegree n : ℝ) / Real.log n) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp hlog
  have hh : Tendsto (fun n : ℕ => Real.log (n:ℝ) / (n:ℝ) ^ (1/32:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show 0 < (1/32:ℝ) by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have ham := hc.mul hh
  rw [mul_zero] at ham
  refine ham.congr' ?_
  filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with n hn
  dsimp [radius]
  rw [Real.rpow_neg (Nat.cast_nonneg _), div_mul_div_cancel₀ hn.ne', div_eq_mul_inv]

def finalRadius (m n : ℕ) := (2 * truncDegree n + 1 : ℝ) * (Real.sqrt (2 * m) * radius n)

theorem finalRadius_tendsto (m : ℕ) : Tendsto (finalRadius m) atTop (𝓝 0) := by
  have h := ((truncDegree_mul_radius.const_mul 2).add radius_tendsto).const_mul
    (Real.sqrt (2 * (m:ℝ)))
  simp only [mul_zero, add_zero] at h
  exact h.congr fun n => by unfold finalRadius; ring

theorem exp_eventually_ge {γ : ℝ} (hγ : 0 < γ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M ≤ Real.exp (γ * n) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (M/γ))] with n hn
  exact le_trans (by linarith [(div_le_iff₀' hγ).mp hn]) (Real.add_one_le_exp (γ * n))

theorem control_small {x e : ℝ} (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (he : 0 ≤ e) (heb : e ≤ Real.exp (-90 * x)) :
    2048 * Real.exp (2*x) ^ 3 * e ≤ 1 := by
  calc
    _ ≤ Real.exp x * Real.exp (2*x) ^ 3 * Real.exp (-90 * x) := by gcongr
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      norm_num
      linarith

theorem control_power {x e : ℝ} (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (he : 0 ≤ e) (heb : e ≤ Real.exp (-90 * x)) (k : ℕ) :
    36 * Real.exp (2*x) ^ 2 * e * (4 * e) ^ k ≤ Real.exp (-(84 + 89 * k) * x) := by
  have h36 : 36 ≤ Real.exp x := by linarith
  have h4 : 4 ≤ Real.exp x := by linarith
  calc
    _ ≤ Real.exp x * Real.exp (2*x) ^ 2 * Real.exp (-90*x) *
          (Real.exp x * Real.exp (-90*x)) ^ k := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      norm_num
      linarith

theorem control_rate {γ : ℝ} (hγ : 0 < γ) (M : ℝ) :
    ∀ᶠ n in atTop, M ≤ (83 + 89 * (truncDegree n : ℝ)) * γ := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp truncDegree_tendsto).eventually
    (eventually_ge_atTop (M / γ))] with n hn
  have ht : M ≤ (truncDegree n : ℝ) * γ := (div_le_iff₀ hγ).mp hn
  have hpos : 0 ≤ (truncDegree n : ℝ) * γ := by positivity
  linarith

theorem littleO_of_exponential_bounds {f : ℕ → ℝ}
    (h : ∀ M : ℝ, ∀ᶠ n in atTop, ‖f n‖ ≤ Real.exp (-M * n)) (c : ℝ) :
    Asymptotics.IsLittleO atTop f (fun n : ℕ => Real.exp (-c * n)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [h (c+1), exp_eventually_ge zero_lt_one (1/ε)] with n hn he
  rw [one_mul, div_le_iff₀ hε] at he
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine hn.trans ?_
  rw [show -(c + 1) * (n:ℝ) = -c * n - n by ring, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
  calc
    _ = Real.exp (-c * n) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-c * n) * (Real.exp (n:ℝ) * ε) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = _ := by ring

variable {X d G A : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
  [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}

local notation "T" => Matrix (X × X) (X × X) (Matrix d d (CutAlgebra α))

theorem trunc_at_scale {x : ℝ} (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (hsize : (Fintype.card d : ℝ)^2 ≤ Real.exp x) {a : T}
    (ha : domNorm a ≤ Real.exp (2*x))
    (hd : domNorm (a - a*a) ≤ Real.exp (-90*x)) (k : ℕ) :
    let w := idemTrunc k a
    pairNorm w ≤ Real.exp (4*x) ∧
      pairNorm (w*w-w) ≤ Real.exp (-(83 + 89 * k) * x) ∧
      4 * domNorm (w-w*w) < 1 ∧ idemFix w = idemFix a := by
  have he := domNorm_nonneg (a - a*a)
  have hsmall := control_small hx hc he hd
  have hp := control_power hx hc he hd k
  have hr : 1 ≤ Real.exp (2*x) := Real.one_le_exp (by positivity)
  obtain ⟨hw,hww,hfix⟩ := domNorm_trunc_bounds hr ha hsmall k
  have hm := hww.trans hp
  let w := idemTrunc k a
  refine ⟨(pairNorm_le_domNorm w).trans ?_, (pairNorm_le_domNorm (w*w-w)).trans ?_, ?_, hfix⟩
  · calc
      _ ≤ Real.exp x * (Real.exp x * Real.exp (2*x)) := by
        have hw' : domNorm w ≤ Real.exp x * Real.exp (2*x) :=
          hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        exact mul_le_mul hsize hw' (domNorm_nonneg _) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · rw [domNorm_sub_rev]
    refine (mul_le_mul hsize hm (domNorm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  · have h4 : 4 < Real.exp x := by linarith
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by norm_num)) ?_
    refine (mul_lt_mul_of_pos_right h4 (Real.exp_pos _)).trans_le ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [show 0 ≤ (k:ℝ) * x by positivity]

end Novikov.Cut
