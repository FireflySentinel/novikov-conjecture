module

public import Novikov.SmoothCobordism.Fundamental.Nice
public import Novikov.SmoothCobordism.Slide.Elimination
public import Novikov.SmoothCobordism.Rearrange.Order
public import Novikov.SmoothCobordism.MorseExistence.GradientField
import Novikov.SmoothCobordism.Slide.Zero

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.SmoothCobordism.RelativeCobordism

universe u

open MorseFunction MorseFunction.GradientLikeField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_nice_of_homology [ConnectedSpace c.total] (hk : 4 ≤ k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    (hπ' : ∀ x : V', Bijective (FundamentalGroup.map
      ⟨c.upper, c.upper_isSmoothEmbedding.contMDiff.continuous⟩ x))
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (P : C(E, c.total)) (hP : IsQuotientCoveringMap P π)
    {q : ℕ} (hq : q ≤ k - 3)
    (hlow : ∀ i ≤ q, Subsingleton (Relative.Homology ℤ (P ⁻¹' range c.lower) i))
    (hupp : ∀ i ≤ 1, Subsingleton (Relative.Homology ℤ (P ⁻¹' range c.upper) i))
    (f₀ : c.MorseFunction) :
    ∃ (f : c.MorseFunction) (ξ : f.GradientLikeField), ξ.IsNice ∧ ξ.IsOrdered ∧
      (∀ l ≤ q, ξ.criticalOfIndex l = ∅) ∧ (∀ l, k < l → ξ.criticalOfIndex l = ∅) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), f x = f₀ x := by
  have hne : ∀ (W : CompactManifold.{u} (manifoldModel (k + 1))) (ι : W → c.total),
      Subsingleton (Relative.Homology ℤ (P ⁻¹' range ι) 0) → Nonempty W := by
    intro W ι h
    obtain ⟨x⟩ := (inferInstance : Nonempty c.total)
    obtain ⟨e, -⟩ := hP.surjective x
    obtain ⟨a, ⟨v, -⟩, -⟩ := Slide.exists_joined_of_subsingleton_homology_zero _ h e
    exact ⟨v⟩
  have hV : Nonempty V := hne V c.lower (hlow 0 (by omega))
  have hV' : Nonempty V' := hne V' c.upper (hupp 0 (by omega))
  obtain ⟨ξ₀⟩ := f₀.nonempty_gradientLikeField
  obtain ⟨ξ₁, -, hξ₁⟩ := ξ₀.exists_field_transverse_order
  obtain ⟨f₂, ξ₂, hξ₂, hzero₂, -, hbd₂⟩ :=
    ξ₁.exists_eliminate_le_of_homology hk hπ hV' P hP hξ₁ (q := q) (by omega) hlow
  have key : ∃ (g : c.reverse.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      (∀ l ≤ 1, η.criticalOfIndex l = ∅) ∧ (∀ l ≤ q, η.criticalOfIndex (k + 2 - l) = ∅) ∧
      ∀ x ∈ (cobordismModel (k + 1)).boundary c.total,
        ∀ᶠ y in 𝓝 x, (g.toFun : c.total → ℝ) y = 1 - f₂ y := by
    have : ConnectedSpace c.reverse.total := ‹ConnectedSpace c.total›
    obtain ⟨g, η, hη, hzero, hkeep, hbd⟩ :=
      MorseFunction.GradientLikeField.exists_eliminate_le_of_homology (c := c.reverse)
        (f := f₂.reverse) (ξ := ξ₂.reverse) hk hπ' hV P hP hξ₂.reverse (q := 1) (by omega)
        hupp
    refine ⟨g, η, hη, hzero, fun l hl => hkeep _ (by omega) ?_,
      eventually_nhdsSet_iff_forall.1 hbd⟩
    rw [ξ₂.criticalOfIndex_reverse (by omega),
      show k + 2 - (k + 2 - l) = l by omega]
    exact hzero₂ l hl
  obtain ⟨g, η, hη, hzero, hlowg, hbdg⟩ := key
  have back : ∀ d : RelativeCobordism V V' B, c.reverse.reverse = d →
      ∀ F : d.total → ℝ, HEq F (f₀.toFun : c.total → ℝ) →
      ∃ (f : d.MorseFunction) (ξ : f.GradientLikeField), ξ.IsOrdered ∧
        (∀ l ≤ q, ξ.criticalOfIndex l = ∅) ∧ (∀ l, k < l → ξ.criticalOfIndex l = ∅) ∧
        ∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary d.total), f y = F y := by
    rintro _ rfl F hF
    have hF' : F = f₀.toFun := eq_of_heq hF
    refine ⟨g.reverse, η.reverse, hη.reverse, fun l hl => ?_, fun l hl => ?_,
      eventually_nhdsSet_iff_forall.2 fun x hx => by
        filter_upwards [hbdg x hx, eventually_nhdsSet_iff_forall.1 hbd₂ x hx] with y h₁ h₂
        change 1 - g.toFun y = F y
        rw [hF']
        exact (congrArg (1 - ·) h₁).trans ((sub_sub_cancel _ _).trans h₂)⟩
    · rw [η.criticalOfIndex_reverse (by omega)]
      exact hlowg l hl
    rcases Nat.lt_or_ge (k + 2) l with h | h
    · exact η.reverse.criticalOfIndex_eq_empty_of_lt h
    rw [η.criticalOfIndex_reverse h]
    exact hzero _ (by omega)
  obtain ⟨f₃, ξ₃, hξ₃, hlow₃, hhigh₃, hbd₃⟩ := back c c.reverse_reverse f₀.toFun HEq.rfl
  obtain ⟨f, ξ, -, -, hidx, hnice, hord, hbd⟩ := ξ₃.exists_nice hξ₃
  refine ⟨f, ξ, hnice, hord, fun l hl => (hidx l).trans (hlow₃ l hl),
    fun l hl => (hidx l).trans (hhigh₃ l hl), ?_⟩
  filter_upwards [hbd, hbd₃] with x h₁ h₂ using h₁.trans h₂

end Novikov.SmoothCobordism.RelativeCobordism
