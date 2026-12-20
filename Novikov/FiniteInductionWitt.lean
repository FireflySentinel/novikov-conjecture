module

public import Novikov.BaseTransportCorner
public import Novikov.MatchingOrbitMorita
public import Novikov.ResolvedWittSystem
public import Novikov.BaseInductionWitt

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S] [Fintype S]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

theorem baseResolvedStageMapOfMem_bijective (L : Finset (DiscreteCosets H)) (h : coset H 1 ∈ L) :
    Function.Bijective (reducedRationalWittMap (baseResolvedStageMapOfMem H β (id : S → S) L h)) := by
  exact matchingCorner_bijective β (baseCosetEmbeddingOfMem H L h) id
    (reducedPoint H ∘ positionedCosets H id L) (fun i => reducedPoint_base H i)
    (fun k => ⟨reducedPoint H (k.1,k.2.val),1, one_smul _ _⟩)

theorem finiteInductionCorner_bijective :
    Function.Bijective (reducedRationalWittMap (baseTransportMatrixMap H β (id : S → S))) :=
  inductionCornerWitt_bijective_ofStages H β (baseResolvedStageMapOfMem_bijective H β)

def finiteInductionCornerWittEquiv : ReducedRationalWitt (matchingAlgebra β (id : S → S)) ≃+
    ReducedRationalWitt (matchingAlgebra (inducedAction H β) (id : S → S)) :=
  AddEquiv.ofBijective (reducedRationalWittMap (baseTransportMatrixMap H β id)) (finiteInductionCorner_bijective H β)

end Novikov
