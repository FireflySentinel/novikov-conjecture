module

public import Novikov.WallSurgery.Odd.StablyBasedTraceLower
public import Novikov.WallSurgery.Odd.StablyBasedTraceUpper

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k}
  {s : Surgery T V'} {c : RelativeCobordism V V' B}

theorem subsingleton_relativeHomology_trace_lower (τ : SurgeryTrace T s c)
    {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ) (n : ℕ) (hn : n ≠ k + 1) :
    Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) n) := by
  have hm : ∀ g : Γ, MapsTo (deckMap (E := E) g) (p ⁻¹' range c.lower) (p ⁻¹' range c.lower) :=
    fun g e he => by
      change p (g • e) ∈ range c.lower
      rw [hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit e g)]
      exact he
  obtain ⟨Θ, -⟩ := exists_lowerSheetEquiv τ p hp hm n
  have := subsingleton_lowerLocal k n hn
  exact subsingleton_of_local Θ

theorem subsingleton_relativeHomology_trace_upper (τ : SurgeryTrace T s c)
    {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ) (n : ℕ) (hn : n ≠ k + 1) :
    Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.upper) n) := by
  have hm : ∀ g : Γ, MapsTo (deckMap (E := E) g) (p ⁻¹' range c.upper) (p ⁻¹' range c.upper) :=
    fun g e he => by
      change p (g • e) ∈ range c.upper
      rw [hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit e g)]
      exact he
  obtain ⟨Θ, -⟩ := exists_sheetEquiv_upper τ p hp hm n
  have := subsingleton_upperLocal k n hn
  exact subsingleton_of_local Θ

end Novikov.WallSurgery.Odd
