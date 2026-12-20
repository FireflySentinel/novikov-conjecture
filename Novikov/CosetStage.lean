module

public import NovikovDefinitions.FiniteSubgroup
public import Mathlib.Topology.Algebra.Group.Quotient
public import Bost.KK.Orbit.Object

@[expose] public section

noncomputable section

open Bost.KK

namespace Novikov.KK

universe u

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

local instance cosetCountable (H : Subgroup G) : Countable (G ⧸ H) :=
  Function.Surjective.countable (QuotientGroup.mk_surjective (s := H))

local instance cosetDiscrete (H : Subgroup G) : DiscreteTopology (G ⧸ H) :=
  QuotientGroup.discreteTopology (isOpen_discrete _)

def cosetStage (X : Obj.{u} ℂ G) (H : FiniteSubgroup G) : Obj.{u} ℂ G :=
  Bost.KK.Orbit.obj (G ⧸ H.1) X

end Novikov.KK
