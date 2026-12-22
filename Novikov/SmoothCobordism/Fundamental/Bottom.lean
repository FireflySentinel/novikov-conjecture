module

public import Novikov.SmoothCobordism.HandleHomology
public import Novikov.SmoothCobordism.Rearrange.Values

@[expose] public section

noncomputable section

open Set Function Filter Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism.HandleHomology

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem value_lt_of_link (ξ : f.GradientLikeField) {p q : c.total}
    (h : Rearrange.Link ξ p q) : f p < f q := by
  obtain ⟨hp, hq, hne, x, hx, hb, ht⟩ := h
  have hc : x ∉ f.criticalPoints := fun hc => by
    exact hne ((Rearrange.eq_of_tendsto_criticalPoint hc hb).symm.trans
      (Rearrange.eq_of_tendsto_criticalPoint hc ht))
  exact (Rearrange.value_lt_of_tendsto_atBot hx hc hb).trans
    (Rearrange.value_lt_of_tendsto_atTop hx hc ht)

theorem exists_lowest (ξ : f.GradientLikeField) {p : c.total} (hp : p ∈ f.criticalPoints)
    (hfree : ∀ q ∈ f.criticalPoints, ¬Rearrange.Link ξ q p) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints ∧ η.toFun = ξ.toFun ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ g p = 1 / 4 ∧
      (∀ q ∈ f.criticalPoints, q ≠ p → g q ∈ Ioo (1 / 2 : ℝ) 1) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  classical
  have hI : ∀ q ∈ f.criticalPoints, f q ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    Rearrange.mem_Ioo_of_mem_criticalPoints hq
  set a : c.total → ℝ := fun q => if q = p then 1 / 4 else (f q + 1) / 2 with ha
  have hap : a p = 1 / 4 := ite_eq_left rfl
  have haq : ∀ q ∈ f.criticalPoints, q ≠ p → a q ∈ Ioo (1 / 2 : ℝ) 1 := by
    intro q hq hne
    have h := hI q hq
    have e : a q = (f q + 1) / 2 := ite_eq_right hne
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨g, η, hc, hη, hidx, hv, hbd⟩ := ξ.exists_values_fixing a
    (fun q hq => by
      by_cases h : q = p
      · rw [h, hap]
        norm_num
      · exact ⟨by linarith [(haq q hq h).1], (haq q hq h).2⟩)
    (fun q hq r hr hne h => by
      have hL := ξ.link_of_nonempty hq hr hne h
      by_cases hrp : r = p
      · exact absurd (hrp ▸ hL) (hfree q hq)
      by_cases hqp : q = p
      · rw [hqp, hap]
        linarith [(haq r hr hrp).1]
      have h₁ := ξ.value_lt_of_link hL
      have e₁ : a q = (f q + 1) / 2 := ite_eq_right hqp
      have e₂ : a r = (f r + 1) / 2 := ite_eq_right hrp
      linarith)
  exact ⟨g, η, hc, hη, hidx, (hv p hp).trans hap, fun q hq hne => by
    rw [hv q hq]
    exact haq q hq hne, hbd⟩

theorem preimage_Iic_zero (f : c.MorseFunction) : f ⁻¹' Iic 0 = range c.lower := by
  ext x
  exact ⟨fun h => (f.eq_zero_iff x).1 (le_antisymm h (f.mem_Icc x).1),
    fun h => ((f.eq_zero_iff x).2 h).le⟩

theorem exists_single_handle (ξ : f.GradientLikeField) {p : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hl : 2 ≤ l)
    (hfree : ∀ q ∈ f.criticalPoints, ¬Rearrange.Link ξ q p)
    {E : Type u} [TopologicalSpace E] {π : Type u} [Group π] [MulAction π E]
    [ContinuousConstSMul π E] (P : C(E, c.total)) (hP : IsQuotientCoveringMap P π) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints ∧ η.toFun = ξ.toFun ∧
      (∀ n, η.criticalOfIndex n = ξ.criticalOfIndex n) ∧ g p = 1 / 4 ∧
      (∀ q ∈ f.criticalPoints, q ≠ p → g q ∈ Ioo (1 / 2 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x) ∧
      HandleBasis P (fun g _ => hP.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) (range c.lower)
        (g ⁻¹' Iic (1 / 2)) l PUnit := by
  obtain ⟨g, η, hc, hη, hidx, hgp, hgq, hbd⟩ := ξ.exists_lowest hp.1 hfree
  have hpg : p ∈ g.criticalPoints := hc ▸ hp.1
  have hreg : ∀ q ∈ g.criticalPoints, g q ≠ 0 ∧ g q ≠ 1 / 2 := by
    intro q hq
    rw [hc] at hq
    by_cases h : q = p
    · rw [h, hgp]
      norm_num
    · have := (hgq q hq h).1
      exact ⟨by positivity, this.ne'⟩
  have honly : ∀ q ∈ g.criticalPoints, g q ∈ Ioo (0 : ℝ) (1 / 2) → q = p := by
    intro q hq h
    by_contra hne
    exact (h.2.trans (hgq q (hc ▸ hq) hne).1).false
  have H := handleBasis_sublevel η.speedFlow P hP
    (fun g x => hP.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) hl (a := 0) (b := 1 / 2)
    le_rfl (by norm_num) (by norm_num) hreg
    (fun q hq h => by
      rw [honly q hq h, hidx]
      exact hp)
  refine ⟨g, η, hc, hη, hidx, hgp, hgq, hbd, ?_⟩
  rw [preimage_Iic_zero] at H
  have : Unique {q // q ∈ g.criticalPoints ∧ g q ∈ Ioo (0 : ℝ) (1 / 2)} :=
    { default := ⟨p, hpg, by
        rw [hgp]
        norm_num⟩
      uniq := fun q => Subtype.ext (honly q.1 q.2.1 q.2.2) }
  exact H.congr P _ (Equiv.ofUnique _ _)

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
