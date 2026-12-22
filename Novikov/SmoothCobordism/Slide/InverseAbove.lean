module

public import Novikov.SmoothCobordism.Slide.InverseModel
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.InverseNormal
public import Novikov.SmoothCobordism.Slide.InverseBall
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.SmoothCobordism.Rearrange.Values

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

section Above

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g : c.MorseFunction}
  (η : g.GradientLikeField) {E π : Type u} [TopologicalSpace E] [Group π] [MulAction π E]
  [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)

include hp in
theorem subsingleton_above (q : ℕ)
    (h : ∀ y ∈ g.criticalPoints, g y < 13 / 16 ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    (n : ℕ) (hn : n < q + 4) :
    Subsingleton (Relative.Homology ℤ
      (sublevelPair p (g ⁻¹' Iic (13 / 16 : ℝ)) (g ⁻¹' Iic 1)) n) := by
  set ψ : ℕ → ℝ := fun l => 1 - 1 / ((l : ℝ) + 8) with hψ
  have hψmono : StrictMono ψ := by
    intro a b hab
    have h₁ : (a : ℝ) + 8 < (b : ℝ) + 8 := by
      have h₂ : (a : ℝ) < b := by exact_mod_cast hab
      linarith
    have h₃ := one_div_lt_one_div_of_lt (by positivity) h₁
    change 1 - 1 / ((a : ℝ) + 8) < 1 - 1 / ((b : ℝ) + 8)
    linarith
  have hψ1 : ∀ l, ψ l < 1 := by
    intro l
    have h₁ : 0 < 1 / ((l : ℝ) + 8) := by positivity
    change 1 - 1 / ((l : ℝ) + 8) < 1
    linarith
  have hψ0 : 13 / 16 < ψ (q + 4) := by
    have h₁ : (12 : ℝ) ≤ ((q + 4 : ℕ) : ℝ) + 8 := by
      push_cast
      have h₂ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      linarith
    have h₃ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12) h₁
    change 13 / 16 < 1 - 1 / (((q + 4 : ℕ) : ℝ) + 8)
    linarith
  set d : ℕ → ℝ := fun j => if j = 0 then 13 / 16 else (ψ (q + 3 + j) + ψ (q + 4 + j)) / 2 with hd
  have hd0 : d 0 = 13 / 16 := rfl
  have hds : ∀ j, d (j + 1) = (ψ (q + 4 + j) + ψ (q + 5 + j)) / 2 := by
    intro j
    change (if j + 1 = 0 then 13 / 16 else (ψ (q + 3 + (j + 1)) + ψ (q + 4 + (j + 1))) / 2) = _
    rw [ite_eq_right (Nat.succ_ne_zero j), show q + 3 + (j + 1) = q + 4 + j by omega,
      show q + 4 + (j + 1) = q + 5 + j by omega]
  have hlt : ∀ j, d j < ψ (q + 4 + j) := by
    intro j
    cases j with
    | zero => exact hψ0
    | succ j =>
      rw [hds, show q + 4 + (j + 1) = q + 5 + j by omega]
      have := hψmono (show q + 4 + j < q + 5 + j by omega)
      linarith
  have hgt : ∀ j, ψ (q + 4 + j) < d (j + 1) := by
    intro j
    rw [hds]
    have := hψmono (show q + 4 + j < q + 5 + j by omega)
    linarith
  have hgt' : ∀ j, d (j + 1) < ψ (q + 5 + j) := by
    intro j
    rw [hds]
    have := hψmono (show q + 4 + j < q + 5 + j by omega)
    linarith
  have hdmono : StrictMono d := strictMono_nat_of_lt_succ fun j => (hlt j).trans (hgt j)
  have hd13 : ∀ j, 13 / 16 ≤ d j := fun j => hd0 ▸ hdmono.monotone (Nat.zero_le j)
  have hd1 : ∀ j, d j < 1 := fun j => (hlt j).trans (hψ1 _)
  have hlow : ∀ j l, q + 4 ≤ l → l < q + 4 + j → ψ l < d j := by
    intro j l hl hlj
    cases j with
    | zero => omega
    | succ j => exact (hψmono.monotone (show l ≤ q + 4 + j by omega)).trans_lt (hgt j)
  have hreg : ∀ j, ∀ y ∈ g.criticalPoints, g y ≠ d j := by
    intro j y hy e
    rcases h y hy with h' | ⟨l, hl, -, -, hv⟩
    · exact absurd (hd13 j) (not_le.mpr (e ▸ h'))
    have hv' : ψ l = d j := hv.symm.trans e
    rcases lt_or_ge l (q + 4 + j) with h₁ | h₁
    · exact (hlow j l hl h₁).ne hv'
    · exact ((hlt j).trans_le (hψmono.monotone h₁)).ne' hv'
  have hstep : ∀ j, Subsingleton (Relative.Homology ℤ
      (sublevelPair p (g ⁻¹' Iic (d j)) (g ⁻¹' Iic (d (j + 1)))) n) := by
    intro j
    have hb := handleBasis_sublevel η.speedFlow p hp (proj_smul p hp) (l := q + 4 + j) (by omega)
      (a := d j) (b := d (j + 1)) (by linarith [hd13 j]) (hdmono (Nat.lt_succ_self j))
      (hd1 _).le (fun y hy => ⟨hreg j y hy, hreg (j + 1) y hy⟩) fun y hy hv => by
        rcases h y hy with h' | ⟨l, hl, -, hi, hgv⟩
        · exact absurd (hd13 j) (not_le.mpr (hv.1.trans h'))
        have hv' : ψ l ∈ Ioo (d j) (d (j + 1)) := by
          change 1 - 1 / ((l : ℝ) + 8) ∈ Ioo (d j) (d (j + 1))
          rwa [← hgv]
        have h₁ : ¬ l < q + 4 + j := fun h₁ => (hlow j l hl h₁).not_gt hv'.1
        have h₂ : l < q + 5 + j := by
          by_contra h₂
          exact ((hgt' j).trans_le (hψmono.monotone (not_lt.mp h₂))).not_gt hv'.2
        rw [show q + 4 + j = l by omega]
        exact hi
    exact hb.1 n (by omega)
  have hchain : ∀ j, Subsingleton (Relative.Homology ℤ
      (sublevelPair p (g ⁻¹' Iic (d 0)) (g ⁻¹' Iic (d (j + 1)))) n) := by
    intro j
    induction j with
    | zero => exact hstep 0
    | succ j ih =>
      exact subsingleton_trans p (preimage_mono (Iic_subset_Iic.mpr
        (hdmono.monotone (Nat.zero_le _)))) (preimage_mono (Iic_subset_Iic.mpr
        (hdmono (Nat.lt_succ_self _)).le)) n ih (hstep _)
  have htop : Subsingleton (Relative.Homology ℤ
      (sublevelPair p (g ⁻¹' Iic (d (k + 1 + 1))) (g ⁻¹' Iic 1)) n) := by
    refine vanishing_upper η.speedFlow p hp.isCoveringMap (η := d (k + 1 + 1))
      ⟨by linarith [hd13 (k + 1 + 1)], hd1 _⟩ (fun y hy => ?_) n
    rcases h y hy with h' | ⟨l, hl, hlk, -, hv⟩
    · exact h'.trans_le (hd13 _)
    rw [hv]
    exact hlow _ l hl (by omega)
  have h₁ := subsingleton_trans p (preimage_mono (Iic_subset_Iic.mpr
      (hdmono.monotone (Nat.zero_le _)))) (preimage_mono (Iic_subset_Iic.mpr (hd1 _).le)) n
    (hchain (k + 1)) htop
  rwa [hd0] at h₁

end Above

end Novikov.SmoothCobordism.Slide.Inverse
