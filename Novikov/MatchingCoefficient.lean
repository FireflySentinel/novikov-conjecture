module

public import Novikov.CrossedUnitizationKernel
public import Novikov.FiniteTransportProjectives

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical

namespace Novikov

open FiniteTransportProjectives

variable {G S A B : Type} [Group G] [MulAction G S] {ι : Type} [Fintype ι]

section NonUnital

variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (x : ι → S)

def matchingCoefficientHom (f : CrossedProduct α →⋆ₙₐ[ℂ] CrossedProduct β)
    (hf : ∀ a g, a g=0 → f a g=0) :
    matchingAlgebra α x →⋆ₙₐ[ℂ] matchingAlgebra β x where
  toFun a := ⟨fun i j => f (a.val i j),fun i j g h => hf _ _ (a.property i j g h)⟩
  map_zero' := Subtype.ext (Matrix.ext (fun _ _ => map_zero f))
  map_add' a b := Subtype.ext (Matrix.ext (fun i j => map_add f (a.val i j) (b.val i j)))
  map_mul' a b := Subtype.ext (Matrix.ext (fun i j => by
    change f (∑ k, a.val i k*b.val k j)=∑ k, f (a.val i k)*f (b.val k j)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => map_mul f _ _)))
  map_smul' r a := Subtype.ext (Matrix.ext (fun i j => map_smul f r (a.val i j)))
  map_star' a := Subtype.ext (Matrix.ext (fun i j => map_star f (a.val j i)))

end NonUnital

section Unital

variable [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (x : ι → S) (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

def matchingUnitalCoefficientHom : matchingUnitalAlgebra α x →⋆ₐ[ℂ] matchingUnitalAlgebra β x := by
  let m := unitalCrossedCoefficientMap α β f hf
  let F : matchingUnitalAlgebra α x →⋆ₙₐ[ℂ] matchingUnitalAlgebra β x :=
    matchingCoefficientHom α β x m (fun a g h => by
    change f (a g)=0
    rw [h,map_zero])
  have hone : F 1=1 := by
    apply Subtype.ext
    exact Matrix.map_one m (map_zero m) (unitalCrossedCoefficientMap_one α β f hf)
  exact {
    toFun := F
    map_zero' := map_zero F
    map_add' := map_add F
    map_mul' := map_mul F
    map_one' := hone
    commutes' r := by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
      exact (map_smul F r 1).trans (congrArg (r • ·) hone)
    map_star' := map_star F }

end Unital

section Unitization

variable [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar] (x : ι → S)

def matchingUnitizationAugmentation : matchingUnitalAlgebra (cstarUnitizationAction α) x →⋆ₐ[ℂ]
    matchingUnitalAlgebra (AlgebraicTransport.trivialAction (G:=G)) x :=
  matchingUnitalCoefficientHom _ _ x transportUnitizationAugmentation
    (transportUnitizationAugmentation_equivariant α)

def matchingUnitizationScalar : matchingUnitalAlgebra (AlgebraicTransport.trivialAction (G:=G)) x →⋆ₐ[ℂ]
    matchingUnitalAlgebra (cstarUnitizationAction α) x :=
  matchingUnitalCoefficientHom _ _ x transportUnitizationScalar
    (transportUnitizationScalar_equivariant α)

theorem matchingUnitization_split :
    (matchingUnitizationAugmentation α x).comp (matchingUnitizationScalar α x)=StarAlgHom.id ℂ _ := by
  ext a i j g
  rfl

def matchingUnitizationInclusion : matchingAlgebra α x →⋆ₙₐ[ℂ]
    matchingUnitalAlgebra (cstarUnitizationAction α) x :=
  matchingCoefficientHom α _ x (crossedCStarUnitizationInclusion α) (fun a g h => by
    change Unitization.inrNonUnitalStarAlgHom ℂ A (a g)=0
    rw [h,map_zero])

theorem matchingUnitizationInclusion_injective : Function.Injective (matchingUnitizationInclusion α x) := by
  intro a b h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact crossedCStarUnitizationInclusion_injective α (congrArg (fun z => z.val i j) h)

theorem matchingUnitizationInclusion_range :
    Set.range (matchingUnitizationInclusion α x)={a | matchingUnitizationAugmentation α x a=0} := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change crossedCStarUnitizationAugmentation α (crossedCStarUnitizationInclusion α (a.val i j))=0
    exact (crossedCStarUnitizationInclusion_range α).le ⟨_,rfl⟩
  · intro hy
    have h (i j : ι) : crossedCStarUnitizationAugmentation α (y.val i j)=0 :=
      congrArg (fun z => z.val i j) hy
    have h' (i j : ι) := (crossedCStarUnitizationInclusion_range α).ge (h i j)
    let a (i j : ι) := Classical.choose (h' i j)
    have ha (i j : ι) : crossedCStarUnitizationInclusion α (a i j)=y.val i j :=
      Classical.choose_spec (h' i j)
    refine ⟨⟨a,?_⟩,?_⟩
    · intro i j g h
      have he := congrArg (fun z : CrossedProduct (cstarUnitizationAction α) => z g) (ha i j)
      change Unitization.inrNonUnitalStarAlgHom ℂ A (a i j g)=y.val i j g at he
      rw [y.property i j g h] at he
      exact congrArg (fun z : Unitization ℂ A => z.snd) he
    · exact Subtype.ext (Matrix.ext ha)

def matchingUnitizationKernelHom : matchingAlgebra α x →⋆ₙₐ[ℂ]
    LTheory.kernelAlgebra (matchingUnitizationAugmentation α x) where
  toFun a := ⟨matchingUnitizationInclusion α x a,
    (matchingUnitizationInclusion_range α x).le ⟨a,rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_smul' r a := Subtype.ext (map_smul _ r a)
  map_star' a := Subtype.ext (map_star _ a)

def matchingUnitizationKernelEquiv : matchingAlgebra α x ≃⋆ₐ[ℂ]
    LTheory.kernelAlgebra (matchingUnitizationAugmentation α x) := by
  let f := matchingUnitizationKernelHom α x
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact matchingUnitizationInclusion_injective α x (congrArg Subtype.val h)
    · intro y
      obtain ⟨a,ha⟩ := (matchingUnitizationInclusion_range α x).ge y.property
      exact ⟨a,Subtype.ext ha⟩
  exact {
    Equiv.ofBijective f hf with
    map_add' := map_add f
    map_mul' := map_mul f
    map_smul' := map_smul f
    map_star' := map_star f }

end Unitization
end Novikov
