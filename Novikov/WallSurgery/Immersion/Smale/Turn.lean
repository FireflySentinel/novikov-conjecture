module

public import Novikov.WallSurgery.Immersion.Smale.Families

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n : ℕ}

def unitVector (a : 𝔼 n) : 𝔼 n := ‖a‖⁻¹ • a

theorem norm_unitVector {a : 𝔼 n} (ha : a ≠ 0) : ‖unitVector a‖ = 1 :=
  norm_smul_inv_norm ha

theorem norm_smul_unitVector {a : 𝔼 n} (ha : a ≠ 0) : ‖a‖ • unitVector a = a :=
  smul_inv_smul₀ (norm_ne_zero_iff.2 ha) a

def turn (q : 𝔼 n × 𝔼 n) : 𝔼 n →L[ℝ] 𝔼 n :=
  (‖q.2‖ / ‖q.1‖) • (ContinuousLinearMap.id ℝ (𝔼 n) -
    (1 + inner ℝ (unitVector q.1) (unitVector q.2))⁻¹ •
      (innerSL ℝ (unitVector q.1 + unitVector q.2)).smulRight
        (unitVector q.1 + unitVector q.2) +
    (2 : ℝ) • (innerSL ℝ (unitVector q.1)).smulRight (unitVector q.2))

def Turnable (q : 𝔼 n × 𝔼 n) : Prop :=
  q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ 0 < 1 + inner ℝ (unitVector q.1) (unitVector q.2)

theorem inner_unitVector_self {a : 𝔼 n} (ha : a ≠ 0) :
    inner ℝ (unitVector a) (unitVector a) = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_unitVector ha, one_pow]

theorem turnable_self {a : 𝔼 n} (ha : a ≠ 0) : Turnable (a, a) :=
  ⟨ha, ha, by
    change 0 < 1 + inner ℝ (unitVector a) (unitVector a)
    rw [inner_unitVector_self ha]
    norm_num⟩

theorem turn_self {a : 𝔼 n} (ha : a ≠ 0) : turn (a, a) = ContinuousLinearMap.id ℝ (𝔼 n) := by
  have h1 := inner_unitVector_self ha
  have h2 : ‖a‖ / ‖a‖ = 1 := div_self (norm_ne_zero_iff.2 ha)
  ext1 z
  simp only [turn, h1, h2, one_smul, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_add_left]
  module

theorem turn_apply_left {a b : 𝔼 n} (h : Turnable (a, b)) : turn (a, b) a = b := by
  obtain ⟨ha, hb, hd⟩ := h
  change a ≠ 0 at ha
  change b ≠ 0 at hb
  change 0 < 1 + inner ℝ (unitVector a) (unitVector b) at hd
  set e := unitVector a with he
  set f := unitVector b with hf
  have hee : inner ℝ e e = (1 : ℝ) := inner_unitVector_self ha
  have hunit : turn (a, b) e = (‖b‖ / ‖a‖) • f := by
    have hfe : inner ℝ (e + f) e = 1 + inner ℝ e f := by
      rw [inner_add_left, hee, real_inner_comm]
    simp only [turn, ← he, ← hf, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hee, hfe]
    rw [smul_smul (1 + inner ℝ e f)⁻¹, inv_mul_cancel₀ hd.ne', one_smul]
    congr 1
    module
  refine (congrArg (turn (a, b)) (norm_smul_unitVector ha).symm).trans ?_
  rw [← he, map_smul, hunit, smul_smul, mul_div_cancel₀ _ (norm_ne_zero_iff.2 ha)]
  exact norm_smul_unitVector hb

theorem contDiffAt_turn {q : 𝔼 n × 𝔼 n} (h : Turnable q) : ContDiffAt ℝ ∞ turn q := by
  obtain ⟨ha, hb, hd⟩ := h
  have h1 : ContDiffAt ℝ ∞ (fun q : 𝔼 n × 𝔼 n => ‖q.1‖) q := contDiffAt_fst.norm ℝ ha
  have h2 : ContDiffAt ℝ ∞ (fun q : 𝔼 n × 𝔼 n => ‖q.2‖) q := contDiffAt_snd.norm ℝ hb
  have he : ContDiffAt ℝ ∞ (fun q : 𝔼 n × 𝔼 n => unitVector q.1) q :=
    (h1.inv (norm_ne_zero_iff.2 ha)).smul contDiffAt_fst
  have hf : ContDiffAt ℝ ∞ (fun q : 𝔼 n × 𝔼 n => unitVector q.2) q :=
    (h2.inv (norm_ne_zero_iff.2 hb)).smul contDiffAt_snd
  have hb : ContDiff ℝ ∞ (fun p : (𝔼 n →L[ℝ] ℝ) × 𝔼 n => p.1.smulRight p.2) :=
    isBoundedBilinearMap_smulRight.contDiff
  have hs : ∀ {c d : 𝔼 n × 𝔼 n → 𝔼 n}, ContDiffAt ℝ ∞ c q → ContDiffAt ℝ ∞ d q →
      ContDiffAt ℝ ∞ (fun q => (innerSL ℝ (c q)).smulRight (d q)) q := fun hc hd =>
    hb.contDiffAt.comp q (((innerSL ℝ).contDiff.contDiffAt.comp q hc).prodMk hd)
  exact (h2.div h1 (norm_ne_zero_iff.2 ha)).smul
    ((contDiffAt_const.sub (((contDiffAt_const.add (he.inner ℝ hf)).inv hd.ne').smul
      (hs (he.add hf) (he.add hf)))).add ((hs he hf).const_smul (2 : ℝ)))

theorem eventually_turnable {q : 𝔼 n × 𝔼 n} (h : Turnable q) : ∀ᶠ r in 𝓝 q, Turnable r := by
  obtain ⟨ha, hb, hd⟩ := h
  have he : ContinuousAt (fun q : 𝔼 n × 𝔼 n => unitVector q.1) q :=
    (continuousAt_fst.norm.inv₀ (norm_ne_zero_iff.2 ha)).smul continuousAt_fst
  have hf : ContinuousAt (fun q : 𝔼 n × 𝔼 n => unitVector q.2) q :=
    (continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hb)).smul continuousAt_snd
  filter_upwards [continuousAt_fst.eventually_ne ha, continuousAt_snd.eventually_ne hb,
    (continuousAt_const.add (he.inner hf)).eventually_const_lt hd] with r h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Novikov.WallSurgery.Smale
