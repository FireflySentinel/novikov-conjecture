module

public import Novikov.ResolvedWittLimit
public import Novikov.ReducedProductEquiv

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem positionedCosetEmbedding_id (L : Finset (DiscreteCosets H)) :
    positionedCosetEmbedding H (ι := ι) (K := L) (L := L) (fun _ h => h) = Function.Embedding.refl _ := by
  apply Function.Embedding.ext
  intro i
  exact Prod.ext rfl (Subtype.ext rfl)

omit [Fintype ι] in
theorem positionedCosetEmbedding_comp {J K L : Finset (DiscreteCosets H)} (hJK : J ⊆ K) (hKL : K ⊆ L) :
    (positionedCosetEmbedding H (ι := ι) hJK).trans (positionedCosetEmbedding H hKL) =
      positionedCosetEmbedding H (hJK.trans hKL) := by
  apply Function.Embedding.ext
  intro i
  exact Prod.ext rfl (Subtype.ext rfl)

theorem resolvedStageTransition_id (x : ι → S) (L : Finset (DiscreteCosets H)) :
    resolvedStageTransition H β x (K := L) (L := L) (fun _ h => h) = NonUnitalStarAlgHom.id ℂ _ := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  change extendMatrix (positionedCosetEmbedding H (fun _ h => h)) M.val = M.val
  rw [positionedCosetEmbedding_id, extendMatrix_id]

theorem resolvedStageTransition_comp (x : ι → S) {J K L : Finset (DiscreteCosets H)} (hJK : J ⊆ K) (hKL : K ⊆ L) :
    (resolvedStageTransition H β x hKL).comp (resolvedStageTransition H β x hJK) =
      resolvedStageTransition H β x (hJK.trans hKL) := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  change extendMatrix (positionedCosetEmbedding H hKL) (extendMatrix (positionedCosetEmbedding H hJK) M.val) =
    extendMatrix (positionedCosetEmbedding H (hJK.trans hKL)) M.val
  rw [extendMatrix_comp, positionedCosetEmbedding_comp]

instance (x : ι → S) : DirectedSystem
    (fun L : Finset (DiscreteCosets H) => ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)))
    (fun i j h => resolvedWittStageTransition H β x i j h) where
  map_self := by
    intro i a
    change reducedRationalWittMap (resolvedStageTransition H β x (fun _ h => h)) a = a
    exact reducedWittMap_of_id (resolvedStageTransition H β x (K := i) (L := i) (fun _ h => h))
      (resolvedStageTransition_id H β x i) a
  map_map := by
    intro k j i hij hjk a
    change reducedRationalWittMap (resolvedStageTransition H β x hjk)
      (reducedRationalWittMap (resolvedStageTransition H β x hij) a) =
      reducedRationalWittMap (resolvedStageTransition H β x (hij.trans hjk)) a
    exact reducedWittMap_comp_apply_eq (resolvedStageTransition H β x hij)
      (resolvedStageTransition H β x hjk) (resolvedStageTransition H β x (hij.trans hjk))
      (resolvedStageTransition_comp H β x hij hjk) a

end Novikov
