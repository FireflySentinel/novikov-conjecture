module

public import Novikov.WallSurgery.Odd.HandleSqueezeModel

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))

def coneGate (c : S) (η : ℝ) (a : S) (w : F₁) : ℝ :=
  Real.smoothTransition
    ((1 - (‖(a : F₁) - c‖ ^ 2 + ‖‖w‖⁻¹ • w - e₀‖ ^ 2) / η ^ 2) * (4 / 3))

def coneRadius (c : S) (η : ℝ) (a : S) (w : F₁) : ℝ := η + 2 * coneGate k c η a w

def coneCap (R η s : ℝ) : ℝ := (R - η / 2) + η / 8 * fibreRadius ((s - (R - η / 2)) / (η / 8))

def coneScale (c : S) (η : ℝ) (a : S) (w : F₁) : ℝ :=
  if ‖w‖ ≤ η / 2 then 1 else coneCap (coneRadius k c η a w) η ‖w‖ / ‖w‖

def coneSqueeze (c : S) (η : ℝ) (q : S × F₁) : S × F₁ := (q.1, coneScale k c η q.1 q.2 • q.2)

theorem coneCap_of_le {R η s : ℝ} (hη : 0 < η) (hs : s ≤ R - 3 * η / 8) : coneCap R η s = s := by
  have h : (s - (R - η / 2)) / (η / 8) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  rw [coneCap, fibreRadius_of_le h, mul_div_cancel₀ _ (by positivity : η / 8 ≠ 0),
    add_sub_cancel]

theorem coneCap_lt (R : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) : coneCap R η s < R := by
  have h := mul_lt_mul_of_pos_left (fibreRadius_lt ((s - (R - η / 2)) / (η / 8)))
    (by positivity : 0 < η / 8)
  unfold coneCap
  linarith

theorem coneCap_le {R η s : ℝ} (hη : 0 < η) (hs : R - η / 2 ≤ s) : coneCap R η s ≤ s := by
  have h0 : 0 ≤ (s - (R - η / 2)) / (η / 8) := div_nonneg (by linarith) (by positivity)
  have h := mul_le_mul_of_nonneg_left (fibreRadius_le_self h0) (by positivity : 0 ≤ η / 8)
  rw [mul_div_cancel₀ _ (by positivity : η / 8 ≠ 0)] at h
  unfold coneCap
  linarith

theorem strictMono_coneCap (R : ℝ) {η : ℝ} (hη : 0 < η) : StrictMono (coneCap R η) := by
  intro a b hab
  have h : (a - (R - η / 2)) / (η / 8) < (b - (R - η / 2)) / (η / 8) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have h' := mul_lt_mul_of_pos_left (strictMono_fibreRadius h) (by positivity : 0 < η / 8)
  unfold coneCap
  linarith

theorem le_coneRadius (c : S) (η : ℝ) (a : S) (w : F₁) : η ≤ coneRadius k c η a w := by
  have h : 0 ≤ coneGate k c η a w := Real.smoothTransition.nonneg _
  unfold coneRadius
  linarith

theorem coneRadius_le (c : S) (η : ℝ) (a : S) (w : F₁) : coneRadius k c η a w ≤ η + 2 := by
  have h : coneGate k c η a w ≤ 1 := Real.smoothTransition.le_one _
  unfold coneRadius
  linarith

theorem coneScale_of_le {c : S} {η : ℝ} (hη : 0 < η) {a : S} {w : F₁}
    (hw : ‖w‖ ≤ coneRadius k c η a w - 3 * η / 8) : coneScale k c η a w = 1 := by
  unfold coneScale
  split_ifs with h
  · rfl
  · rw [coneCap_of_le hη hw, div_self]
    exact (lt_trans (by positivity) (not_le.1 h)).ne'

theorem coneScale_of_norm_le {c : S} {η : ℝ} (hη : 0 < η) {a : S} {w : F₁}
    (hw : ‖w‖ ≤ 5 * η / 8) : coneScale k c η a w = 1 :=
  coneScale_of_le k hη (by linarith [le_coneRadius k c η a w])

theorem coneScale_smul {c : S} {η : ℝ} (hη : 0 < η) (a : S) (w : F₁) :
    ‖coneScale k c η a w • w‖ = if ‖w‖ ≤ η / 2 then ‖w‖
      else coneCap (coneRadius k c η a w) η ‖w‖ := by
  unfold coneScale
  split_ifs with h
  · rw [one_smul]
  · have hw : 0 < ‖w‖ := lt_trans (by positivity) (not_le.1 h)
    have hr := le_coneRadius k c η a w
    have hc : 0 < coneCap (coneRadius k c η a w) η ‖w‖ := by
      have h₁ : coneCap (coneRadius k c η a w) η (η / 2) = η / 2 :=
        coneCap_of_le hη (by linarith)
      have h₂ := strictMono_coneCap (coneRadius k c η a w) hη (not_le.1 h)
      rw [h₁] at h₂
      linarith
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc.le hw.le), div_mul_cancel₀ _ hw.ne']

theorem coneScale_pos {c : S} {η : ℝ} (hη : 0 < η) (a : S) (w : F₁) : 0 < coneScale k c η a w := by
  unfold coneScale
  split_ifs with h
  · exact one_pos
  · have hw : 0 < ‖w‖ := lt_trans (by positivity) (not_le.1 h)
    refine div_pos ?_ hw
    have hr := le_coneRadius k c η a w
    have h₁ : coneCap (coneRadius k c η a w) η (η / 2) = η / 2 := coneCap_of_le hη (by linarith)
    have h₂ := strictMono_coneCap (coneRadius k c η a w) hη (not_le.1 h)
    rw [h₁] at h₂
    linarith

theorem coneScale_le_one {c : S} {η : ℝ} (hη : 0 < η) (a : S) (w : F₁) :
    coneScale k c η a w ≤ 1 := by
  by_cases h : ‖w‖ ≤ coneRadius k c η a w - 3 * η / 8
  · exact (coneScale_of_le k hη h).le
  unfold coneScale
  split_ifs with h'
  · exact le_rfl
  · have hw : 0 < ‖w‖ := lt_trans (by positivity) (not_le.1 h')
    rw [div_le_one hw]
    exact coneCap_le hη (by linarith [not_le.1 h])

theorem norm_coneScale_smul_lt {c : S} {η : ℝ} (hη : 0 < η) (a : S) (w : F₁) :
    ‖coneScale k c η a w • w‖ < coneRadius k c η a w := by
  rw [coneScale_smul k hη]
  split_ifs with h
  · exact h.trans_lt (lt_of_lt_of_le (by linarith) (le_coneRadius k c η a w))
  · exact coneCap_lt _ hη _

theorem coneDirection {c : S} {η : ℝ} (hη : 0 < η) (a : S) (w : F₁) :
    ‖coneScale k c η a w • w‖⁻¹ • (coneScale k c η a w • w) = ‖w‖⁻¹ • w := by
  have h := coneScale_pos k (c := c) hη a w
  rw [norm_smul, Real.norm_of_nonneg h.le, smul_smul, mul_inv, mul_comm (coneScale k c η a w)⁻¹,
    mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

theorem injective_coneSqueeze {c : S} {η : ℝ} (hη : 0 < η) : Injective (coneSqueeze k c η) := by
  rintro ⟨a, w⟩ ⟨b, v⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  change a = b at h₁
  change coneScale k c η a w • w = coneScale k c η b v • v at h₂
  subst h₁
  have hd : ‖w‖⁻¹ • w = ‖v‖⁻¹ • v := by
    rw [← coneDirection k (c := c) hη a w, ← coneDirection k (c := c) hη a v, h₂]
  have hR : coneRadius k c η a w = coneRadius k c η a v := by
    unfold coneRadius coneGate
    rw [hd]
  have hn : ‖w‖ = ‖v‖ := by
    have h := congrArg norm h₂
    rw [coneScale_smul k hη, coneScale_smul k hη, ← hR] at h
    have key : ∀ s, (if s ≤ η / 2 then s else coneCap (coneRadius k c η a w) η s) =
        coneCap (coneRadius k c η a w) η s := fun s => by
      split_ifs with hs
      · exact (coneCap_of_le hη (by linarith [le_coneRadius k c η a w])).symm
      · rfl
    rw [key, key] at h
    exact (strictMono_coneCap _ hη).injective h
  refine Prod.ext rfl ?_
  by_cases hw : w = 0
  · rw [hw, norm_zero] at hn
    rw [hw, norm_eq_zero.1 hn.symm]
  have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [← hn] at hd
  exact smul_right_injective F₁ (inv_ne_zero h0) hd

end Novikov.WallSurgery.Odd
