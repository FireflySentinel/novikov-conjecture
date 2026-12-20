module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace Novikov.KK

section Pullback

variable {A B D : Type*}
  [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]
  (f : A →⋆ₙₐ[ℂ] D) (g : B →⋆ₙₐ[ℂ] D)

def pullbackAlgebra : NonUnitalStarSubalgebra ℂ (A×B) where
  carrier := {a | f a.1 = g a.2}
  zero_mem' := by change f 0 = g 0; rw [map_zero,map_zero]
  add_mem' := by intro a b ha hb; change f (a.1+b.1)=g (a.2+b.2); rw [map_add,map_add,ha,hb]
  mul_mem' := by intro a b ha hb; change f (a.1*b.1)=g (a.2*b.2); rw [map_mul,map_mul,ha,hb]
  smul_mem' := by intro c a ha; change f (c • a.1)=g (c • a.2); rw [map_smul,map_smul,ha]
  star_mem' := by intro a ha; change f (star a.1)=g (star a.2); rw [map_star,map_star,ha]

def pullbackFst : pullbackAlgebra f g →⋆ₙₐ[ℂ] A where
  toFun a := a.val.1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def pullbackSnd : pullbackAlgebra f g →⋆ₙₐ[ℂ] B where
  toFun a := a.val.2
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

end Pullback

end Novikov.KK
