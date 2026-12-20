module

public import Novikov.FiniteTransportStageRing
public import Novikov.AdjointMapFromFunctor
public import Novikov.TransportCoefficientFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open FiniteCategoryProjectives FiniteTransportProjectives ProjectiveLFunctor

variable {G S A : Type} [Group G] [MulAction G S] [CStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] {ι : Type} [Fintype ι] (x : ι → S)

abbrev labelledTransportCategory := InducedCategory (TransportCategory.Obj α S) (fun i : ι => ⟨x i⟩)

instance labelledTransportFintype : Fintype (labelledTransportCategory α x) := inferInstanceAs (Fintype ι)

def labelledTransportAdjoint : AdditiveAdjoint (labelledTransportCategory α x) where
  adj _ _ := {
    toFun f := InducedCategory.homMk (TransportCategory.adjoint f.hom)
    map_zero' := InducedCategory.hom_ext (Subtype.ext (star_zero _))
    map_add' f g := InducedCategory.hom_ext (TransportCategory.adjoint_add f.hom g.hom) }
  adj_id _ := InducedCategory.hom_ext (TransportCategory.adjoint_id _)
  adj_comp f g := InducedCategory.hom_ext (TransportCategory.adjoint_comp f.hom g.hom)
  adj_adj f := InducedCategory.hom_ext (TransportCategory.adjoint_adjoint f.hom)

set_option backward.isDefEq.respectTransparency false in
def labelledGeneratorMatchingEquiv :
    GeneratorRing (labelledTransportAdjoint α x) ≃⋆+* matchingUnitalAlgebra α x := by
  let d := labelledTransportAdjoint α x
  refine {
    toFun a := ⟨fun i j => ((generatorHom d a) j i).hom.val,fun i j g h => ((generatorHom d a) j i).hom.property g h⟩
    invFun a := ofGeneratorHom d (fun i j => InducedCategory.homMk ⟨a.val j i,a.property j i⟩)
    left_inv a := by
      apply (Function.LeftInverse.injective (ofGeneratorHom_hom d))
      apply Mat_.hom_ext
      intro i j
      rfl
    right_inv a := Subtype.ext rfl
    map_add' a b := Subtype.ext rfl
    map_mul' a b := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      let j' : labelledTransportCategory α x := j
      let i' : labelledTransportCategory α x := i
      let m : (j' ⟶ i') →+ CrossedProduct α := {toFun := fun f => f.hom.val,map_zero' := rfl,map_add' := fun _ _ => rfl}
      change m (∑ k, (generatorHom d b) j k≫(generatorHom d a) k i)=
        ∑ k, ((generatorHom d a) k i).hom.val * ((generatorHom d b) j k).hom.val
      rw [map_sum]
      rfl
    map_star' a := Subtype.ext rfl }

def labelledTransportLEquiv (n : ℤ) :
    (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n ≃+
      RingProjectiveL (matchingUnitalAlgebra α x) n :=
  (finiteCategoryProjectiveLEquiv (labelledTransportAdjoint α x) n).trans
    (projectiveRingLStarEquiv (labelledGeneratorMatchingEquiv α x) n)

end Novikov
