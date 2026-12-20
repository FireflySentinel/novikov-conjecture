module

public import Novikov.ProjectiveLMapPeriodicity
public import Novikov.InducedCrossedWitt

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov

section Induction

variable {G A : Type} [Group G] [NonUnitalCStarAlgebra A]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

theorem inductionReducedProjectiveLMap_zero_bijective :
    Function.Bijective (inductionReducedProjectiveLMap H β 0) := by
  apply (reducedProjectiveMap_bijective_zero (cornerCrossedStarAlgMap H β)).mp
  have h : (⇑(inducedCrossedRationalWittEquiv H β))=⇑(reducedRationalWittMap (cornerCrossedStarAlgMap H β)) :=
    funext (inducedCrossedRationalWittEquiv_apply H β)
  rw [← h]
  exact (inducedCrossedRationalWittEquiv H β).bijective

theorem inductionReducedProjectiveLMap_even_bijective (k : ℤ) :
    Function.Bijective (inductionReducedProjectiveLMap H β (2*k)) :=
  (reducedProjectiveMap_bijective_even (cornerCrossedStarAlgMap H β) k).mp
    (inductionReducedProjectiveLMap_zero_bijective H β)

def inductionReducedProjectiveLEvenEquiv (k : ℤ) :
    ReducedProjectiveRationalL (CrossedProduct β) (2*k) ≃ₗ[ℤ]
      ReducedProjectiveRationalL (CrossedProduct (inducedAction H β)) (2*k) :=
  LinearEquiv.ofBijective (inductionReducedProjectiveLMap H β (2*k))
    (inductionReducedProjectiveLMap_even_bijective H β k)

variable {S : Type} [MulAction G S] [Fintype S]

theorem finiteInductionCornerProjective_zero_bijective :
    Function.Bijective (reducedProjectiveRationalLMap (baseTransportMatrixMap H β (id : S → S)) 0) :=
  (reducedProjectiveMap_bijective_zero (baseTransportMatrixMap H β (id : S → S))).mp
    (finiteInductionCorner_bijective H β)

theorem finiteInductionCornerProjective_even_bijective (k : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (baseTransportMatrixMap H β (id : S → S)) (2*k)) :=
  (reducedProjectiveMap_bijective_even (baseTransportMatrixMap H β (id : S → S)) k).mp
    (finiteInductionCornerProjective_zero_bijective (S:=S) H β)

def finiteInductionCornerProjectiveLEvenEquiv (k : ℤ) :
    ReducedProjectiveRationalL (matchingAlgebra β (id : S → S)) (2*k) ≃ₗ[ℤ]
      ReducedProjectiveRationalL (matchingAlgebra (inducedAction H β) (id : S → S)) (2*k) :=
  LinearEquiv.ofBijective (reducedProjectiveRationalLMap (baseTransportMatrixMap H β (id : S → S)) (2*k))
    (finiteInductionCornerProjective_even_bijective (S:=S) H β k)

end Induction

end Novikov
