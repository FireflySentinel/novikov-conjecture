module

public import Novikov.WallSurgery.Odd.StablyBased
public import Novikov.WallSurgery.Normal.Trace
public import Novikov.WallSurgery.Odd.StablyBasedTraceRetraction
public import Novikov.WallSurgery.Odd.StablyBasedTraceLower
public import Novikov.WallSurgery.Odd.StablyBasedTraceUpper
public import Novikov.WallSurgery.Odd.StablyBasedTraceVanish

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery
  HandleSphere)

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k}
  {s : Surgery T V'} {c : RelativeCobordism V V' B}

theorem exists_retraction_surgeryTrace (τ : SurgeryTrace T s c)
    (h : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, V))
    (hh : ∀ z, h (sphereToBall z) = T.toFun (z, 0)) :
    ∃ r : C(c.total, V), ∀ x, r (c.lower x) = x :=
  exists_retraction_of_surgeryTrace τ h hh

theorem exists_basis_relativeHomology_surgeryTrace_lower (τ : SurgeryTrace T s c)
    {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ)
    (hm : ∀ g : Γ, MapsTo (⟨fun e => g • e, continuous_const_smul g⟩ : C(E, E))
      (p ⁻¹' range c.lower) (p ⁻¹' range c.lower)) :
    ∃ y : Relative.Homology ℤ (p ⁻¹' range c.lower) (k + 1),
      Bijective (Finsupp.linearCombination ℤ fun g : Γ =>
        (Relative.inducedMap ℤ _ _ ⟨fun e => g • e, continuous_const_smul g⟩ (hm g)).homologyMap
          (k + 1) y) := by
  obtain ⟨Θ, hΘ⟩ := exists_lowerSheetEquiv τ p hp hm (k + 1)
  exact exists_basis_of_local (lowerLocalEquiv k) Θ
    (fun g => (Relative.inducedMap ℤ _ _ (deckMap g) (hm g)).homologyMap (k + 1)) hΘ

theorem exists_basis_relativeHomology_surgeryTrace_upper (τ : SurgeryTrace T s c)
    {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ)
    (hm : ∀ g : Γ, MapsTo (⟨fun e => g • e, continuous_const_smul g⟩ : C(E, E))
      (p ⁻¹' range c.upper) (p ⁻¹' range c.upper)) :
    ∃ y : Relative.Homology ℤ (p ⁻¹' range c.upper) (k + 1),
      Bijective (Finsupp.linearCombination ℤ fun g : Γ =>
        (Relative.inducedMap ℤ _ _ ⟨fun e => g • e, continuous_const_smul g⟩ (hm g)).homologyMap
          (k + 1) y) :=
  exists_basis_relativeHomology_upper_of_trace τ p hp hm

theorem subsingleton_relativeHomology_surgeryTrace_lower (τ : SurgeryTrace T s c)
    {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ) (n : ℕ) (hn : n ≠ k + 1) :
    Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) n) :=
  subsingleton_relativeHomology_trace_lower τ p hp n hn

theorem subsingleton_relativeHomology_surgeryTrace_upper (τ : SurgeryTrace T s c)
    {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ) (n : ℕ) (hn : n ≠ k + 1) :
    Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.upper) n) :=
  subsingleton_relativeHomology_trace_upper τ p hp n hn

end Novikov.WallSurgery.Odd
