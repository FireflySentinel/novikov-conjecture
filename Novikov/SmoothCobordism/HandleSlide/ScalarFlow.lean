module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.Support
import Novikov.SmoothCobordism.Whitney.GlobalFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

theorem exists_scalar_flow_lt {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {x₀ p : ℝ} (hx : x₀ < p) (hp : w p = 0) (hpos : ∀ x ∈ Ico x₀ p, 0 < w x) :
    ∃ γ : ℝ → ℝ, γ 0 = x₀ ∧ (∀ t, HasDerivAt γ (w (γ t)) t) ∧ (∀ t, 0 ≤ t → γ t ∈ Ico x₀ p) ∧
      Tendsto γ atTop (𝓝 p) := by
  obtain ⟨Φ, -, hΦ0, hΦ⟩ := Whitney.exists_global_flow (E := ℝ) hw hc
  set γ := Φ x₀ with hγ
  have hd : ∀ t, HasDerivAt γ (w (γ t)) t := hΦ x₀
  have h0 : γ 0 = x₀ := hΦ0 x₀
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  obtain ⟨K, hK⟩ := (hw.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    hc one_ne_zero
  have hne : ∀ t, γ t ≠ p := by
    intro t ht
    have h : γ = fun _ => p :=
      ODE_solution_unique_univ (v := fun _ => w) (s := fun _ => univ) (K := K)
        (fun _ => hK.lipschitzOnWith) (t₀ := t) (fun s => ⟨hd s, mem_univ _⟩)
        (fun s => ⟨by rw [hp]; exact hasDerivAt_const s p, mem_univ _⟩) ht
    have h' := congrFun h 0
    rw [h0] at h'
    exact hx.ne h'
  have hlt : ∀ t, γ t < p := by
    intro t
    by_contra hge
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcont.continuousOn
      (show p ∈ uIcc (γ 0) (γ t) from
        mem_uIcc_of_le (by rw [h0]; exact hx.le) (not_lt.1 hge))
    exact hne s hs
  have hge : ∀ t, 0 ≤ t → x₀ ≤ γ t := by
    intro t ht
    have h := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -γ s)
      (f' := fun s => -w (γ s)) (a := 0) (b := t) hcont.neg.continuousOn
      (fun s _ => (hd s).neg.hasDerivWithinAt) (B := fun _ => -x₀) (B' := fun _ => 0)
      (by rw [h0]) (fun s => hasDerivAt_const s _)
      (fun s _ hs => by
        have hs' : γ s = x₀ := neg_injective hs
        rw [hs', neg_lt_zero]
        exact hpos x₀ ⟨le_rfl, hx⟩)
      (right_mem_Icc.2 ht)
    exact neg_le_neg_iff.1 h
  have hmem : ∀ t, 0 ≤ t → γ t ∈ Ico x₀ p := fun t ht => ⟨hge t ht, hlt t⟩
  have hmono : MonotoneOn γ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact (hpos _ (hmem t ht.le)).le
  set m : ℝ → ℝ := fun t => γ (max t 0) with hm
  have hmm : Monotone m := fun s t h =>
    hmono (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max h le_rfl)
  have hbdd : BddAbove (range m) := ⟨p, by
    rintro _ ⟨t, rfl⟩
    exact (hlt _).le⟩
  have hlim : Tendsto m atTop (𝓝 (⨆ t, m t)) := tendsto_atTop_ciSup hmm hbdd
  set l := ⨆ t, m t with hl
  have hlp : l ≤ p := ciSup_le fun t => (hlt _).le
  have hx0l : x₀ ≤ l := by
    have h := le_ciSup hbdd 0
    rwa [show m 0 = x₀ by rw [hm]; simp [h0]] at h
  have hγl : Tendsto γ atTop (𝓝 l) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    change γ (max t 0) = γ t
    rw [max_eq_left ht]
  rcases hlp.eq_or_lt with h | h
  · exact ⟨γ, h0, hd, hmem, h ▸ hγl⟩
  exfalso
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hx0l)
    hw.continuous.continuousOn
  have hzpos : 0 < w z := hpos z ⟨hz.1, hz.2.trans_lt h⟩
  have hgrow : ∀ t, 0 ≤ t → x₀ + w z * t ≤ γ t := by
    intro t ht
    have h₁ := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := γ) (C := w z)
      hcont.continuousOn (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hd s).deriv]
        refine hzmin ⟨hge s hs.le, ?_⟩
        have h₂ := le_ciSup hbdd s
        change γ (max s 0) ≤ l at h₂
        rwa [max_eq_left hs.le] at h₂)
      0 self_mem_Ici t ht ht
    rw [h0, sub_zero] at h₁
    linarith
  have ht : 0 ≤ (p - x₀) / w z := div_nonneg (sub_nonneg.2 hx.le) hzpos.le
  have h₁ := hgrow _ ht
  rw [mul_div_cancel₀ _ hzpos.ne', add_sub_cancel] at h₁
  exact absurd (hlt ((p - x₀) / w z)) (not_lt.2 h₁)

theorem exists_scalar_flow {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {x₀ p : ℝ} (hp : w p = 0) (hpos : ∀ x ∈ uIcc x₀ p, x ≠ p → 0 < w x * (p - x)) :
    ∃ γ : ℝ → ℝ, γ 0 = x₀ ∧ (∀ t, HasDerivAt γ (w (γ t)) t) ∧ (∀ t, 0 ≤ t → γ t ∈ uIcc x₀ p) ∧
      Tendsto γ atTop (𝓝 p) := by
  rcases lt_trichotomy x₀ p with h | h | h
  · obtain ⟨γ, h0, hd, hmem, hlim⟩ := exists_scalar_flow_lt hw hc h hp fun x hx => by
      have h₁ := hpos x (by rw [uIcc_of_le h.le]; exact ⟨hx.1, hx.2.le⟩) hx.2.ne
      exact pos_of_mul_pos_left h₁ (sub_nonneg.2 hx.2.le)
    refine ⟨γ, h0, hd, fun t ht => ?_, hlim⟩
    rw [uIcc_of_le h.le]
    exact Ico_subset_Icc_self (hmem t ht)
  · refine ⟨fun _ => p, h.symm, fun t => by rw [hp]; exact hasDerivAt_const t p,
      fun t _ => right_mem_uIcc, tendsto_const_nhds⟩
  · have hw' : ContDiff ℝ ∞ fun x => -w (-x) := (hw.comp contDiff_neg).neg
    have hc' : HasCompactSupport fun x => -w (-x) :=
      (hc.comp_homeomorph (Homeomorph.neg ℝ)).neg
    obtain ⟨γ, h0, hd, hmem, hlim⟩ := exists_scalar_flow_lt hw' hc' (neg_lt_neg h)
      (by rw [neg_neg, hp, neg_zero]) fun x hx => by
        have hx₁ : -x ≤ x₀ := neg_le.1 hx.1
        have hx₂ : p < -x := lt_neg_of_lt_neg hx.2
        have h₁ := hpos (-x) (by rw [uIcc_of_ge h.le]; exact ⟨hx₂.le, hx₁⟩) hx₂.ne'
        have h₂ : p - -x < 0 := by linarith
        exact neg_pos.2 (neg_of_mul_pos_left h₁ h₂.le)
    refine ⟨fun t => -γ t, show -γ 0 = x₀ by rw [h0, neg_neg], fun t => ?_, fun t ht => ?_, ?_⟩
    · exact (hd t).neg.congr_deriv (neg_neg _)
    · rw [uIcc_of_ge h.le]
      obtain ⟨h₁, h₂⟩ := hmem t ht
      exact ⟨(lt_neg_of_lt_neg h₂).le, neg_le.1 h₁⟩
    · have h₁ := hlim.neg
      rwa [neg_neg] at h₁

end Novikov.SmoothCobordism.HandleSlide
