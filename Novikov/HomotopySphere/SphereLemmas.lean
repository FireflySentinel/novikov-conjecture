module

public import Novikov.HomotopySphere.ArcSum
public import Novikov.HomotopySphere.ContractibleBound
public import Novikov.HomotopySphere.StandardSphere
public import Novikov.HomotopySphere.UnitSum
public import Novikov.HomotopySphere.SumDefinition
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere)

variable {n : ℕ}

def IsStandardSphere (S : OrientedHomotopySphere.{u} n) : Prop :=
  Nonempty (S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))

theorem exists_standardSphere (hn : 5 ≤ n) :
    ∃ S : OrientedHomotopySphere.{u} n, IsStandardSphere S :=
  exists_standardSphere_data (by omega)

theorem nonempty_connectedSum_standardSphere (hn : 5 ≤ n) {S : OrientedHomotopySphere.{u} n}
    (hS : IsStandardSphere S) (M : OrientedHomotopySphere.{u} n) :
    Nonempty (ConnectedSum S M M) := by
  obtain ⟨Φ⟩ := hS
  exact nonempty_connectedSum_of_diffeomorph_sphere hn S Φ M

theorem hCobordant_connectedSum (hn : 5 ≤ n)
    {M₁ M₁' M₂ M M' : OrientedHomotopySphere.{u} n} (h : HCobordant M₁ M₁')
    (hM : ConnectedSum M₁ M₂ M) (hM' : ConnectedSum M₁' M₂ M') : HCobordant M M' := by
  obtain ⟨P, P', ⟨cP⟩, ⟨cP'⟩, hPP⟩ := exists_hCobordant_connectedSum (M₂ := M₂) hn h
  obtain ⟨φ⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn hM cP
  obtain ⟨ψ⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn hM' cP'
  exact ((hCobordant_of_orientedDiffeomorph φ).trans hPP).trans
    ((hCobordant_equivalence n).symm (hCobordant_of_orientedDiffeomorph ψ))

theorem exists_contractible_bound_connectedSum_neg (hn : 5 ≤ n)
    {M P : OrientedHomotopySphere.{u} n} (h : ConnectedSum M M.neg P) :
    ∃ (V : CompactManifold.{u} (manifoldModel (n + 1)))
      (_ : BoundaryParametrization P.toCompactManifold V), ContractibleSpace V := by
  exact exists_contractible_bound_of_neg hn h

theorem hCobordant_standardSphere_of_contractible (hn : 5 ≤ n)
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) [ContractibleSpace V]
    {S : OrientedHomotopySphere.{u} n} (hS : IsStandardSphere S) : HCobordant M S := by
  obtain ⟨Φ⟩ := hS
  exact hCobordant_of_contractible_bound hn M S V β Φ

end Novikov.HomotopySphere
