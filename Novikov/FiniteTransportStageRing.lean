module

public import Novikov.FiniteCategoryLimit
public import Novikov.FiniteTransportProjectives

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open FiniteCategoryProjectives FiniteTransportProjectives

variable {G S A : Type} [Group G] [MulAction G S] [CStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar]

abbrev FiniteTransportStage (F : Finset (TransportCategory.Obj α S)) := finiteFullSubcategory F

instance finiteTransportStageFintype (F : Finset (TransportCategory.Obj α S)) : Fintype (FiniteTransportStage α F) :=
  Fintype.ofEquiv {x // x∈F} ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.obj,x.property⟩,fun _ => rfl,fun _ => rfl⟩

abbrev finiteTransportStageLabels {F : Finset (TransportCategory.Obj α S)} (x : FiniteTransportStage α F) : S := x.obj.point

set_option backward.isDefEq.respectTransparency false in
def finiteStageGeneratorMatchingEquiv (F : Finset (TransportCategory.Obj α S)) :
    GeneratorRing (finiteFullAdjoint (transportAdjointData α) F) ≃⋆+*
      matchingUnitalAlgebra α (finiteTransportStageLabels α (F:=F)) := by
  let d := finiteFullAdjoint (transportAdjointData α) F
  refine {
    toFun a := ⟨fun i j => ((generatorHom d a) j i).hom.val,fun i j g h => ((generatorHom d a) j i).hom.property g h⟩
    invFun a := ofGeneratorHom d (fun i j => ObjectProperty.homMk ⟨a.val j i,a.property j i⟩)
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
      let m : (j ⟶ i) →+ CrossedProduct α := { toFun := fun f => f.hom.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change m (∑ k, (generatorHom d b) j k≫(generatorHom d a) k i) =
        ∑ k, ((generatorHom d a) k i).hom.val * ((generatorHom d b) j k).hom.val
      rw [map_sum]
      rfl
    map_star' a := Subtype.ext rfl }

def finiteStageTransportLEquiv (F : Finset (TransportCategory.Obj α S)) (n : ℤ) :
    (finiteFullAdjoint (transportAdjointData α) F).matrixAdjointData.ProjectiveSymmetricL n ≃+
      RingProjectiveL (matchingUnitalAlgebra α (finiteTransportStageLabels α (F:=F))) n :=
  (finiteCategoryProjectiveLEquiv (finiteFullAdjoint (transportAdjointData α) F) n).trans
    (projectiveRingLStarEquiv (finiteStageGeneratorMatchingEquiv α F) n)

def finiteStageTransportRationalLEquiv (F : Finset (TransportCategory.Obj α S)) (n : ℤ) :
    (ℚ ⊗[ℤ] (finiteFullAdjoint (transportAdjointData α) F).matrixAdjointData.ProjectiveSymmetricL n) ≃ₗ[ℤ]
      rationalProjectiveRingL (matchingUnitalAlgebra α (finiteTransportStageLabels α (F:=F))) n :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (finiteStageTransportLEquiv α F n).toIntLinearEquiv

end Novikov
