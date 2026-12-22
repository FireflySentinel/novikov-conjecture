module

public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.HomotopySphere.ConnectedSum

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere)

variable {n : ℕ}

theorem theta_mk_standardSphere (hn : 5 ≤ n) {S : OrientedHomotopySphere.{u} n}
    (hS : IsStandardSphere S) :
    letI := thetaAddCommGroup.{u} n hn
    Theta.mk S = 0 := by
  let := thetaAddCommGroup.{u} n hn
  have h : Theta.mk S = Theta.mk S + Theta.mk S :=
    (exists_addCommGroup_theta.{u} n hn).choose_spec S S S
      (nonempty_connectedSum_standardSphere hn hS S)
  exact left_eq_add.1 h

theorem theta_mk_eq_zero_of_boundsContractible (hn : 5 ≤ n)
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) [ContractibleSpace V] :
    letI := thetaAddCommGroup.{u} n hn
    Theta.mk M = 0 := by
  let := thetaAddCommGroup.{u} n hn
  obtain ⟨S, hS⟩ := exists_standardSphere.{u} hn
  have h : Theta.mk M = Theta.mk S :=
    Quotient.sound (s := hCobordismSetoid n)
      (hCobordant_standardSphere_of_contractible hn M V β hS)
  exact h.trans (theta_mk_standardSphere hn hS)

end Novikov.HomotopySphere
