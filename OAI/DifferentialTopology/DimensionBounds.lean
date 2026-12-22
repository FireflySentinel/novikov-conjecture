module

public import OAI.DifferentialTopology.TriplePoints

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {W X Y Z : Type}
 [TopologicalSpace W] [SmoothRetract W] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]

structure ParametrizedMap (Y : Type) where
 source : Type
 [topology : TopologicalSpace source]
 [smoothRetract : SmoothRetract source]
 map : source → Y

attribute [instance] ParametrizedMap.topology ParametrizedMap.smoothRetract

def HasParametrizedCover (n : ℕ) (K : Set Y) (A : Set (ParametrizedMap Y)) : Prop :=
 ∀ y ∈ K, ∃ a ∈ A,∃ u : a.source, SmoothAt a.map u ∧ localDim u ≤ n ∧ a.map u = y

def CountablyParametrized (n : ℕ) (K : Set Y) : Prop :=∃ A : Set
    (ParametrizedMap Y), A.Countable ∧ HasParametrizedCover n K A

variable {n m : ℕ} {K L : Set Y}

end DifferentialTopology

end

end

end OAI

namespace Set.Countable


end Set.Countable
