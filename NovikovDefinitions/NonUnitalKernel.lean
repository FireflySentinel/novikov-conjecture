module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace Novikov.LTheory

variable {A D : Type*}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

def nonUnitalKernel (f : A →⋆ₙₐ[ℂ] D) : NonUnitalStarSubalgebra ℂ A where
  carrier := {a | f a=0}
  zero_mem' := map_zero _
  add_mem' := by intro a b ha hb; change f (a+b)=0; rw [map_add,ha,hb,add_zero]
  mul_mem' := by intro a b ha hb; change f (a*b)=0; rw [map_mul,ha,hb,mul_zero]
  smul_mem' := by intro r b hb; change f (r • b)=0; rw [map_smul,hb,smul_zero]
  star_mem' := by intro b hb; change f (star b)=0; rw [map_star,hb,star_zero]

def nonUnitalKernelInclusion (f : A →⋆ₙₐ[ℂ] D) : nonUnitalKernel f →⋆ₙₐ[ℂ] A :=
  NonUnitalStarSubalgebraClass.subtype _

end Novikov.LTheory
