module

public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.MorseReverse
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Novikov.SmoothCobordism.Fundamental.Lowest
import Novikov.SmoothCobordism.Slide.Eliminate.One.Interior
import Novikov.SmoothCobordism.Slide.Eliminate.One.Step

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_eliminate_one [ConnectedSpace c.total] (hk : 4 ≤ k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered)
    (h₀ : ξ.criticalOfIndex 0 = ∅) (htop : ξ.criticalOfIndex (k + 2) = ∅)
    (hH : Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) 1)) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      (∀ l ≤ 1, η.criticalOfIndex l = ∅) ∧
      (∀ l, l ≠ 3 → ξ.criticalOfIndex l = ∅ → η.criticalOfIndex l = ∅) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  have hrtop : ξ.reverse.criticalOfIndex (k + 2) = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨hy, e⟩ => ?_
    have hy' : y ∈ f.criticalPoints := by rwa [criticalPoints_reverse] at hy
    rw [ξ.index_reverse y hy hy'] at e
    have h0 : ξ.index y hy' = 0 := by
      have := ξ.index_le y hy'
      omega
    exact h₀.le (show y ∈ ξ.criticalOfIndex 0 from ⟨hy', h0⟩)
  have : ConnectedSpace c.reverse.total := inferInstanceAs (ConnectedSpace c.total)
  have hV : Nonempty V := Slide.nonempty_upper (c := c.reverse) ξ.reverse hrtop
  have : PathConnectedSpace V := by
    set A : Set E := p ⁻¹' range c.lower with hA
    have hAne : A.Nonempty := by
      obtain ⟨v⟩ := hV
      obtain ⟨e, he⟩ := hp.surjective (c.lower v)
      exact ⟨e, v, he.symm⟩
    have : PathConnectedSpace A := pathConnectedSpace_of_subsingleton_homology_one A hAne hH
    let σ : A → range c.lower := fun a => ⟨p a.1, a.2⟩
    have hσ : Continuous σ := (p.continuous.comp continuous_subtype_val).subtype_mk _
    have hσs : Surjective σ := by
      rintro ⟨y, hy⟩
      obtain ⟨e, he⟩ := hp.surjective y
      have h₁ : e ∈ A := by
        change p e ∈ range c.lower
        rw [he]
        exact hy
      exact ⟨⟨e, h₁⟩, Subtype.ext he⟩
    have : PathConnectedSpace (range c.lower) := hσs.pathConnectedSpace hσ
    let e := c.lower_isSmoothEmbedding.isEmbedding.toHomeomorph
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hlr : LevelGroup.Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ := by
    intro v q hq
    have h1 := (injective_iff_map_eq_one _).1 (hπ v).1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
      (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hq))
    exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h1)
  induction hn : (ξ.criticalOfIndex 1).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    rcases eq_empty_or_nonempty (ξ.criticalOfIndex 1) with h | ⟨z, hz⟩
    · refine ⟨f, ξ, hξ, fun l hl => ?_, fun _ _ h => h, Eventually.of_forall fun _ => rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
      · exact h₀
      · exact h
    obtain ⟨g, η, hη, hlt, hsub, hbd⟩ := Slide.exists_trade_one hk hlr (fun v => (hπ v).2) ξ hξ h₀
      htop hz
    have hkeep : ∀ l, l ≠ 3 → ξ.criticalOfIndex l = ∅ → η.criticalOfIndex l = ∅ :=
      fun l hl h => subset_empty_iff.mp (h ▸ hsub l hl)
    obtain ⟨g', η', hη', h1, hsub', hbd'⟩ := ih _ (hn ▸ hlt) η hη (hkeep 0 (by omega) h₀)
      (hkeep _ (by omega) htop) (by
        refine eq_empty_of_forall_notMem fun y ⟨hy, e⟩ => ?_
        have hy' : y ∈ g.criticalPoints := by rwa [criticalPoints_reverse] at hy
        rw [η.index_reverse y hy hy'] at e
        have h0 : η.index y hy' = 0 := by
          have := η.index_le y hy'
          omega
        exact (hkeep 0 (by omega) h₀).le (show y ∈ η.criticalOfIndex 0 from ⟨hy', h0⟩)) rfl
    refine ⟨g', η', hη', h1, fun l hl h => hsub' l hl (hkeep l hl h), ?_⟩
    filter_upwards [hbd', hbd] with x h₁ h₂ using h₁.trans h₂

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
