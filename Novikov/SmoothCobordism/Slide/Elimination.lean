module

public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.MorseReverse
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Novikov.SmoothCobordism.Slide.Zero
import Novikov.SmoothCobordism.Slide.Eliminate.Zero
import Novikov.SmoothCobordism.Slide.Eliminate.One
import Novikov.SmoothCobordism.Slide.Eliminate.High
import Novikov.SmoothCobordism.Rearrange.Order
import Novikov.SmoothCobordism.MorseExistence.GradientField

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace RelativeCobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

namespace MorseFunction.GradientLikeField

variable {f : c.MorseFunction}

theorem criticalOfIndex_eq_empty_of_lt (ξ : f.GradientLikeField) {l : ℕ} (hl : k + 2 < l) :
    ξ.criticalOfIndex l = ∅ := by
  refine eq_empty_of_forall_notMem fun p ⟨hp, h⟩ => ?_
  have := ξ.index_le p hp
  omega

theorem criticalOfIndex_reverse (ξ : f.GradientLikeField) {l : ℕ} (hl : l ≤ k + 2) :
    ξ.reverse.criticalOfIndex l = ξ.criticalOfIndex (k + 2 - l) := by
  ext p
  constructor
  · rintro ⟨hp, h⟩
    have hp' : p ∈ f.criticalPoints := by rwa [criticalPoints_reverse] at hp
    have := ξ.index_reverse p hp hp'
    have := ξ.index_le p hp'
    exact ⟨hp', by omega⟩
  · rintro ⟨hp', h⟩
    have hp : p ∈ f.reverse.criticalPoints := by rwa [criticalPoints_reverse]
    refine ⟨hp, ?_⟩
    rw [ξ.index_reverse p hp hp']
    omega

theorem IsOrdered.reverse {ξ : f.GradientLikeField} (h : ξ.IsOrdered) : ξ.reverse.IsOrdered := by
  intro l m p q hp hq hne htraj
  have hl : l ≤ k + 2 := by
    by_contra hl
    rw [ξ.reverse.criticalOfIndex_eq_empty_of_lt (not_le.mp hl)] at hp
    exact hp
  have hm : m ≤ k + 2 := by
    by_contra hm
    rw [ξ.reverse.criticalOfIndex_eq_empty_of_lt (not_le.mp hm)] at hq
    exact hq
  rw [ξ.criticalOfIndex_reverse hl] at hp
  rw [ξ.criticalOfIndex_reverse hm] at hq
  rw [ξ.rightHandSet_reverse, ξ.leftHandSet_reverse, inter_comm] at htraj
  have := h _ _ q p hq hp hne.symm htraj
  omega

theorem exists_eliminate_top (hk : 4 ≤ k) [ConnectedSpace c.total] (hV' : Nonempty V')
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    {f : c.MorseFunction} (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      η.criticalOfIndex (k + 2) = ∅ ∧ (∀ l, η.criticalOfIndex l ⊆ ξ.criticalOfIndex l) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  have : ConnectedSpace c.reverse.total := ‹ConnectedSpace c.total›
  obtain ⟨g, η, hη, h₀, hsub, hbd⟩ :=
    exists_eliminate_zero (c := c.reverse) (f := f.reverse) hk p hp hV' ξ.reverse hξ.reverse
  have hbdg : ∀ x ∈ (cobordismModel (k + 1)).boundary c.total,
      ∀ᶠ y in 𝓝 x, (g.toFun : c.total → ℝ) y = 1 - f y :=
    eventually_nhdsSet_iff_forall.1 hbd
  have back : ∀ d : RelativeCobordism V V' B, c.reverse.reverse = d →
      ∀ F : d.total → ℝ, HEq F (f.toFun : c.total → ℝ) →
      ∀ S : ℕ → Set d.total, HEq S (fun l => ξ.criticalOfIndex l) →
      ∃ (g : d.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
        η.criticalOfIndex (k + 2) = ∅ ∧ (∀ l, η.criticalOfIndex l ⊆ S l) ∧
        ∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary d.total), g y = F y := by
    rintro _ rfl F hF S hS
    obtain rfl : F = f.toFun := eq_of_heq hF
    obtain rfl : S = fun l => ξ.criticalOfIndex l := eq_of_heq hS
    refine ⟨g.reverse, η.reverse, hη.reverse, ?_, fun l => ?_,
      eventually_nhdsSet_iff_forall.2 fun x hx => by
        filter_upwards [hbdg x hx] with y h
        change 1 - g.toFun y = f.toFun y
        exact (congrArg (1 - ·) h).trans (sub_sub_cancel _ _)⟩
    · rw [η.criticalOfIndex_reverse le_rfl, Nat.sub_self]
      exact h₀
    rcases Nat.lt_or_ge (k + 2) l with hl | hl
    · rw [η.reverse.criticalOfIndex_eq_empty_of_lt hl]
      exact empty_subset _
    rw [η.criticalOfIndex_reverse hl]
    refine (hsub _).trans ?_
    rw [ξ.criticalOfIndex_reverse (by omega), show k + 2 - (k + 2 - l) = l by omega]
  exact back c c.reverse_reverse f.toFun HEq.rfl _ HEq.rfl

theorem exists_eliminate_of_homology [ConnectedSpace c.total] (hk : 4 ≤ k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    (hV' : Nonempty V')
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    {f : c.MorseFunction} (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered) {q : ℕ} (hq : q ≤ k - 2)
    (hlow : ∀ l < q, ξ.criticalOfIndex l = ∅)
    (hH : Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) q)) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      (∀ l ≤ q, η.criticalOfIndex l = ∅) ∧
      (∀ l, l ≠ q + 2 → ξ.criticalOfIndex l = ∅ → η.criticalOfIndex l = ∅) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  obtain ⟨f₁, ξ₁, hξ₁, htop, hsub₁, hbd₁⟩ := exists_eliminate_top hk hV' p hp ξ hξ
  have hsub₀ : ∀ l, ξ.criticalOfIndex l = ∅ → ξ₁.criticalOfIndex l = ∅ := fun l h =>
    subset_empty_iff.mp (h ▸ hsub₁ l)
  obtain ⟨g, η, hη, hzero, hkeep, hbd⟩ : ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      η.IsOrdered ∧ (∀ l ≤ q, η.criticalOfIndex l = ∅) ∧
      (∀ l, l ≠ q + 2 → ξ₁.criticalOfIndex l = ∅ → η.criticalOfIndex l = ∅) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f₁ x := by
    have hlow₁ : ∀ l < q, ξ₁.criticalOfIndex l = ∅ := fun l hl => hsub₀ l (hlow l hl)
    match q, hq, hlow₁, hH with
    | 0, _, _, hH =>
      have hV : Nonempty V := by
        obtain ⟨x⟩ := (inferInstance : Nonempty c.total)
        obtain ⟨e, -⟩ := hp.surjective x
        obtain ⟨a, ⟨v, -⟩, -⟩ := Slide.exists_joined_of_subsingleton_homology_zero _ hH e
        exact ⟨v⟩
      obtain ⟨g, η, hη, h₀, hsub, hbd⟩ := exists_eliminate_zero hk p hp hV ξ₁ hξ₁
      refine ⟨g, η, hη, fun l hl => ?_, fun l _ h => ?_, hbd⟩
      · rwa [Nat.le_zero.mp hl]
      · exact subset_empty_iff.mp (h ▸ hsub l)
    | 1, _, hlow₁, hH =>
      exact ξ₁.exists_eliminate_one hk hπ p hp hξ₁ (hlow₁ 0 one_pos) htop hH
    | q + 2, hq, hlow₁, hH =>
      exact ξ₁.exists_eliminate_high hk hπ p hp hξ₁ htop (by omega) hq hlow₁ hH
  refine ⟨g, η, hη, hzero, fun l hl h => hkeep l hl (hsub₀ l h), ?_⟩
  filter_upwards [hbd, hbd₁] with x h₁ h₂ using h₁.trans h₂

theorem exists_eliminate_le_of_homology [ConnectedSpace c.total] (hk : 4 ≤ k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    (hV' : Nonempty V')
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    {f : c.MorseFunction} (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered) {q : ℕ} (hq : q ≤ k - 2)
    (hH : ∀ i ≤ q, Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) i)) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      (∀ l ≤ q, η.criticalOfIndex l = ∅) ∧
      (∀ l, q + 2 < l → ξ.criticalOfIndex l = ∅ → η.criticalOfIndex l = ∅) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  induction q with
  | zero =>
    obtain ⟨g, η, hη, hlow, hkeep, hbd⟩ :=
      ξ.exists_eliminate_of_homology hk hπ hV' p hp hξ hq (by simp) (hH 0 le_rfl)
    exact ⟨g, η, hη, hlow, fun l hl => hkeep l (by omega), hbd⟩
  | succ q ih =>
    obtain ⟨g, η, hη, hlow, hkeep, hbd⟩ := ih (by omega) fun i hi => hH i (by omega)
    obtain ⟨g', η', hη', hlow', hkeep', hbd'⟩ := η.exists_eliminate_of_homology hk hπ hV' p hp hη hq
      (fun l hl => hlow l (by omega)) (hH _ le_rfl)
    refine ⟨g', η', hη', hlow', fun l hl h => hkeep' l (by omega) (hkeep l (by omega) h), ?_⟩
    filter_upwards [hbd', hbd] with x h₁ h₂ using h₁.trans h₂

end MorseFunction.GradientLikeField

open MorseFunction MorseFunction.GradientLikeField

theorem exists_two_index_of_homology [ConnectedSpace c.total] (hk : 4 ≤ k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    (hπ' : ∀ x : V', Bijective (FundamentalGroup.map
      ⟨c.upper, c.upper_isSmoothEmbedding.contMDiff.continuous⟩ x))
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ k - 1)
    (hlow : ∀ i < s, Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) i))
    (hupp : ∀ i < k + 1 - s, Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.upper) i)) :
    ∃ (f : c.MorseFunction) (ξ : f.GradientLikeField), ξ.IsOrdered ∧
      ∀ l, l ≠ s → l ≠ s + 1 → ξ.criticalOfIndex l = ∅ := by
  have hne : ∀ (W : CompactManifold.{u} (manifoldModel (k + 1))) (ι : W → c.total),
      Subsingleton (Relative.Homology ℤ (p ⁻¹' range ι) 0) → Nonempty W := by
    intro W ι h
    obtain ⟨x⟩ := (inferInstance : Nonempty c.total)
    obtain ⟨e, -⟩ := hp.surjective x
    obtain ⟨a, ⟨v, -⟩, -⟩ := Slide.exists_joined_of_subsingleton_homology_zero _ h e
    exact ⟨v⟩
  have hV : Nonempty V := hne V c.lower (hlow 0 (by omega))
  have hV' : Nonempty V' := hne V' c.upper (hupp 0 (by omega))
  obtain ⟨f₀⟩ := c.nonempty_morseFunction
  obtain ⟨ξ₀⟩ := f₀.nonempty_gradientLikeField
  obtain ⟨ξ₁, -, hξ₁⟩ := ξ₀.exists_field_transverse_order
  obtain ⟨f₂, ξ₂, hξ₂, hzero₂, -⟩ := ξ₁.exists_eliminate_le_of_homology hk hπ hV' p hp hξ₁
    (q := s - 1) (by omega) fun i hi => hlow i (by omega)
  have key : ∀ d : RelativeCobordism V' V B, d = c.reverse →
      ∃ (g : d.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
        ∀ l, l ≠ k + 1 - s → l ≠ k + 2 - s → η.criticalOfIndex l = ∅ := by
    rintro d rfl
    have : ConnectedSpace c.reverse.total := ‹ConnectedSpace c.total›
    obtain ⟨g, η, hη, hzero, hkeep, -⟩ :=
      MorseFunction.GradientLikeField.exists_eliminate_le_of_homology (c := c.reverse)
        (f := f₂.reverse) (ξ := ξ₂.reverse) hk hπ' hV p hp hξ₂.reverse (q := k - s) (by omega)
        fun i hi => hupp i (by omega)
    refine ⟨g, η, hη, fun l h₁ h₂ => ?_⟩
    rcases Nat.lt_or_ge l (k + 1 - s) with hl | hl
    · exact hzero l (by omega)
    rcases Nat.lt_or_ge (k + 2) l with hl' | hl'
    · exact η.criticalOfIndex_eq_empty_of_lt hl'
    refine hkeep l (by omega) ?_
    rw [ξ₂.criticalOfIndex_reverse hl']
    exact hzero₂ _ (by omega)
  obtain ⟨g, η, hη, hzero⟩ := key _ rfl
  have back : ∀ d : RelativeCobordism V V' B, d = c.reverse.reverse →
      ∃ (f : d.MorseFunction) (ξ : f.GradientLikeField), ξ.IsOrdered ∧
        ∀ l, l ≠ s → l ≠ s + 1 → ξ.criticalOfIndex l = ∅ := by
    rintro d rfl
    refine ⟨g.reverse, η.reverse, hη.reverse, fun l h₁ h₂ => ?_⟩
    rcases Nat.lt_or_ge (k + 2) l with hl | hl
    · exact η.reverse.criticalOfIndex_eq_empty_of_lt hl
    rw [η.criticalOfIndex_reverse hl]
    exact hzero _ (by omega) (by omega)
  exact back c c.reverse_reverse.symm

end RelativeCobordism

end Novikov.SmoothCobordism
