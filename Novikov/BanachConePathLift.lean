module

public import Novikov.BanachConeBasic

@[expose] public section

noncomputable section

open scoped Classical unitInterval

namespace Novikov.Banach

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]
  (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f)

def mappingConePathLift : PathCone A →⋆ₙₐ[ℂ] MappingCone f where
  toFun v := ⟨(v.val 0,pathBoundaryMap {1} f hf v),rfl⟩
  map_zero' := Subtype.ext (Prod.ext rfl (map_zero _))
  map_add' v w := Subtype.ext (Prod.ext rfl (map_add _ v w))
  map_mul' v w := Subtype.ext (Prod.ext rfl (map_mul _ v w))
  map_smul' r v := Subtype.ext (Prod.ext rfl (map_smul _ r v))
  map_star' v := Subtype.ext (Prod.ext rfl (map_star _ v))

section Algebraic

open LTheory

variable {C D E : Type*} [NonUnitalRing C] [Module ℂ C] [StarRing C] [StarModule ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
  [NonUnitalRing D] [Module ℂ D] [StarRing D] [StarModule ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  [NonUnitalRing E] [Module ℂ E] [StarRing E] [StarModule ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]

def kernelLift (p : D →⋆ₙₐ[ℂ] E) (j : C →⋆ₙₐ[ℂ] D) (hj : ∀ x, p (j x)=0) : C →⋆ₙₐ[ℂ] nonUnitalKernel p where
  toFun x := ⟨j x,hj x⟩
  map_zero' := Subtype.ext (map_zero j)
  map_add' a b := Subtype.ext (map_add j a b)
  map_mul' a b := Subtype.ext (map_mul j a b)
  map_smul' r a := Subtype.ext (map_smul j r a)
  map_star' a := Subtype.ext (map_star j a)

def starAlgEquivOfInverse (j : C →⋆ₙₐ[ℂ] D) (i : D → C) (hji : Function.LeftInverse i j) (hij : Function.RightInverse i j) : C ≃⋆ₐ[ℂ] D where
  toFun := j
  invFun := i
  left_inv := hji
  right_inv := hij
  map_add' := map_add j
  map_mul' := map_mul j
  map_smul' := map_smul j
  map_star' := map_star j

end Algebraic

end Novikov.Banach
