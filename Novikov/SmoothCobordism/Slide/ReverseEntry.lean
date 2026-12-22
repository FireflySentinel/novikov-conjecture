module

public import Novikov.SmoothCobordism.Slide.ReverseSign
public import Novikov.SmoothCobordism.Slide.ReverseTerm
public import Novikov.WallSurgery.LGroup.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix Novikov.Fibering Novikov.Wall
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s : ℕ} {x : c.total}

theorem Marking.exists_reverse {α β : ℕ} [ConnectedSpace c.total] {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (honly : ∀ l, l ≠ q + 2 → l ≠ q + 3 → ξ.criticalOfIndex l = ∅) (hq : 1 ≤ q) :
    ∃ (g : c.reverse.MorseFunction) (η : g.GradientLikeField)
      (m' : Marking η (s + 1) (q - 1) β α x),
      η.IsOrdered ∧ g.criticalPoints = range m'.low ∪ range m'.high ∧
        (∀ l, l ≠ s + 3 → l ≠ s + 4 → η.criticalOfIndex l = ∅) ∧
        ∃ (σ : MonoidAlgebra ℤ (FundamentalGroup c.total x) ≃+
            MonoidAlgebra ℤ (FundamentalGroup c.total x)) (ε : Fin β → ℤˣ) (δ : Fin α → ℤˣ),
          (∀ a b, σ (a * b) = σ b * σ a) ∧ σ 1 = 1 ∧ (∀ a, σ (σ a) = a) ∧
            ∀ j i, m'.entry j i = ε j • δ i • σ (m.entry i j) := by
  obtain ⟨q₀, rfl⟩ : ∃ q₀, q = q₀ + 1 := ⟨q - 1, by omega⟩
  have hk := m.dim_eq
  have hcrit : ∀ p ∈ f.criticalPoints, p ∈ range m.low ∨ p ∈ range m.high := by
    intro p hp
    have hmem : p ∈ ξ.criticalOfIndex (ξ.index p hp) := ⟨hp, rfl⟩
    rw [m.range_low, m.range_high]
    by_cases h₂ : ξ.index p hp = q₀ + 1 + 2
    · exact .inl (h₂ ▸ hmem)
    by_cases h₃ : ξ.index p hp = q₀ + 1 + 3
    · exact .inr (h₃ ▸ hmem)
    rw [honly _ h₂ h₃] at hmem
    exact hmem.elim
  have honly' : ∀ l, l ≠ s + 3 → l ≠ s + 4 → ξ.reverse.criticalOfIndex l = ∅ := by
    intro l h₃ h₄
    rcases Nat.lt_or_ge (k + 2) l with hl | hl
    · exact ξ.reverse.criticalOfIndex_eq_empty_of_lt hl
    rw [ξ.criticalOfIndex_reverse hl]
    exact honly _ (by omega) (by omega)
  obtain ⟨w, oB, nA, δ, η, hsign⟩ := m.exists_reverse_sign hcrit
  let σ : MonoidAlgebra ℤ (FundamentalGroup c.total x) ≃+
      MonoidAlgebra ℤ (FundamentalGroup c.total x) :=
    (starAddEquiv : OrientedGroupRing w ≃+ OrientedGroupRing w)
  have hσ : ∀ g n, σ (MonoidAlgebra.single g n) =
      MonoidAlgebra.single g⁻¹ ((w g : ℤ) * n) := by
    intro g n
    change (OrientedGroupRing.bar w (MonoidAlgebra.single g n)).unop = _
    rw [OrientedGroupRing.bar_single]
    rfl
  refine ⟨f.reverse, ξ.reverse, m.reverse oB nA, hord.reverse, ?_, honly', σ, η, δ,
    fun a b => star_mul (R := OrientedGroupRing w) a b, star_one (OrientedGroupRing w),
    fun a => star_star (R := OrientedGroupRing w) a, fun j i => ?_⟩
  · rw [f.criticalPoints_reverse]
    refine Subset.antisymm (fun p hp => (hcrit p hp).symm) (union_subset ?_ ?_)
    · change range m.high ⊆ _
      rw [m.range_high]
      exact fun p hp => hp.1
    · change range m.low ⊆ _
      rw [m.range_low]
      exact fun p hp => hp.1
  rw [← mul_smul]
  exact m.reverse_entry oB nA w δ η hsign σ hσ j i

theorem Marking.exists_rightInverse {α β : ℕ} [ConnectedSpace c.total] {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (honly : ∀ l, l ≠ q + 2 → l ≠ q + 3 → ξ.criticalOfIndex l = ∅) (hq : 1 ≤ q)
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total))
    (hp : IsQuotientCoveringMap p π)
    (hH : Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.upper) (s + 3))) :
    ∃ N : Matrix (Fin β) (Fin α) (MonoidAlgebra ℤ (FundamentalGroup c.total x)),
      Matrix.of m.entry * N = 1 := by
  obtain ⟨g, η, m', hη, -, hcrit, σ, ε, δ, hmul, hone, hσ, hentry⟩ :=
    m.exists_reverse hord honly hq
  have hk := m.dim_eq
  have h0 : ∀ l < s + 1 + 2, η.criticalOfIndex l = ∅ := fun l hl =>
    hcrit l (by omega) (by omega)
  have : ConnectedSpace c.reverse.total := inferInstanceAs (ConnectedSpace c.total)
  obtain ⟨N', hN'⟩ := m'.exists_leftInverse hη h0 (E := E) (π := π) p hp hH
  exact exists_rightInverse_of_anti σ hmul hone hσ (Matrix.of m.entry) (Matrix.of m'.entry) N' ε δ
    hentry hN'

end Novikov.SmoothCobordism.Slide
