module

public import Novikov.ProjectiveSplitKernelEven
public import Novikov.ReducedTransportCoefficient

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical

namespace Novikov

variable {G A : Type} [Group G] [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem crossedUnitizationInclusion_equivariant (g : G) (a : A) :
    Unitization.inrNonUnitalStarAlgHom ℂ A (α g a)=
      cstarUnitizationAction α g (Unitization.inrNonUnitalStarAlgHom ℂ A a) := by
  symm
  exact Unitization.starMap_inr (actionStarHom α g) a

def crossedCStarUnitizationInclusion : CrossedProduct α →⋆ₙₐ[ℂ] CrossedProduct (cstarUnitizationAction α) :=
  mapStarCoefficients (Unitization.inrNonUnitalStarAlgHom ℂ A) (fun a => (Unitization.norm_inr a).le)
    (crossedUnitizationInclusion_equivariant α)

def crossedCStarUnitizationAugmentation : CrossedProduct (cstarUnitizationAction α) →⋆ₐ[ℂ]
    CrossedProduct (AlgebraicTransport.trivialAction (G:=G)) where
  toFun := unitalCrossedCoefficientMap (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G))
    transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α)
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := map_mul _
  map_one' := unitalCrossedCoefficientMap_one _ _ _ _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change unitalCrossedCoefficientMap (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G))
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α)
      (r • (1 : CrossedProduct (cstarUnitizationAction α)))=_
    rw [map_smul,unitalCrossedCoefficientMap_one]
  map_star' := map_star _

def crossedCStarUnitizationSection : CrossedProduct (AlgebraicTransport.trivialAction (G:=G)) →⋆ₐ[ℂ]
    CrossedProduct (cstarUnitizationAction α) where
  toFun := unitalCrossedCoefficientMap (AlgebraicTransport.trivialAction (G:=G)) (cstarUnitizationAction α)
    transportUnitizationScalar (transportUnitizationScalar_equivariant α)
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := map_mul _
  map_one' := unitalCrossedCoefficientMap_one _ _ _ _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change unitalCrossedCoefficientMap (AlgebraicTransport.trivialAction (G:=G)) (cstarUnitizationAction α)
      transportUnitizationScalar (transportUnitizationScalar_equivariant α)
      (r • (1 : CrossedProduct (AlgebraicTransport.trivialAction (G:=G))))=_
    rw [map_smul,unitalCrossedCoefficientMap_one]
  map_star' := map_star _

theorem crossedCStarUnitization_split :
    (crossedCStarUnitizationAugmentation α).comp (crossedCStarUnitizationSection α)=StarAlgHom.id ℂ _ := by
  ext a g
  rfl

theorem crossedCStarUnitizationInclusion_injective : Function.Injective (crossedCStarUnitizationInclusion α) :=
  mapCoefficients_injective (Unitization.inrNonUnitalStarAlgHom ℂ A).toNonUnitalAlgHom
    (fun a => Unitization.norm_inr a) (crossedUnitizationInclusion_equivariant α)

theorem crossedCStarUnitizationInclusion_range :
    Set.range (crossedCStarUnitizationInclusion α)={a | crossedCStarUnitizationAugmentation α a=0} := by
  refine mapCoefficients_range_eq_ker (transportUnitizationAugmentation (A:=A)).toNonUnitalStarAlgHom.toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (transportUnitizationAugmentation (A:=A)))
    (transportUnitizationAugmentation_equivariant α)
    (Unitization.inrNonUnitalStarAlgHom ℂ A).toNonUnitalAlgHom
    (fun a => Unitization.norm_inr a) (crossedUnitizationInclusion_equivariant α) ?_
  intro a
  constructor
  · intro h
    exact ⟨a.snd,Unitization.ext h.symm rfl⟩
  · rintro ⟨b,rfl⟩
    rfl


def crossedCStarUnitizationKernelHom : CrossedProduct α →⋆ₙₐ[ℂ] LTheory.kernelAlgebra (crossedCStarUnitizationAugmentation α) where
  toFun a := ⟨crossedCStarUnitizationInclusion α a,
    by exact (crossedCStarUnitizationInclusion_range α).le ⟨a,rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_smul' r a := Subtype.ext (map_smul _ r a)
  map_star' a := Subtype.ext (map_star _ a)

def crossedCStarUnitizationKernelEquiv :
    CrossedProduct α ≃⋆ₐ[ℂ] LTheory.kernelAlgebra (crossedCStarUnitizationAugmentation α) := by
  let f := crossedCStarUnitizationKernelHom α
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact crossedCStarUnitizationInclusion_injective α (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := (crossedCStarUnitizationInclusion_range α).ge y.property
      exact ⟨x,Subtype.ext hx⟩
  exact {
    Equiv.ofBijective f hf with
    map_add' := map_add f
    map_mul' := map_mul f
    map_smul' := map_smul f
    map_star' := map_star f }

end Novikov
