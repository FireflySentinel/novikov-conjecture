module

public import Novikov.LZeroWittComparison
public import Novikov.Assembly

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Novikov

section Ring

universe v

variable (R : Type v) [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]

def wittSymmetricLEquiv : Witt R ≃+ RingProjectiveL R 0 :=
  AddEquiv.ofBijective (wittToSymmetricL (R := R))
    ⟨wittToSymmetricL_injective,realWittToSymmetricL_surjective⟩

def rationalWittSymmetricLEquiv : RationalWitt R ≃ₗ[ℤ] rationalProjectiveRingL R 0 :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (wittSymmetricLEquiv R).toIntLinearEquiv

theorem rationalWittSymmetricLEquiv_toLinearMap :
    (rationalWittSymmetricLEquiv R).toLinearMap=rationalWittToSymmetricL R := rfl

end Ring

section Reduced

variable (X : Type) [NonUnitalRing X] [StarRing X] [Module ℂ X] [IsScalarTower ℂ X X]
    [SMulCommClass ℂ X X] [StarModule ℂ X]

local instance unitizationRealAlgebra : Algebra ℝ (Unitization ℂ X) :=
  Algebra.compHom _ (algebraMap ℝ ℂ)

local instance unitizationRealStarModule : StarModule ℝ (Unitization ℂ X) :=
  ⟨fun r a=>by
      change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
      rw [star_smul,algebraMap_star_comm]⟩

theorem rationalWittSymmetricLEquiv_aug (x : RationalWitt (Unitization ℂ X)) :
    projectiveAugmentationMap X 0 (rationalWittSymmetricLEquiv (Unitization ℂ X) x) =
      rationalWittSymmetricLEquiv ℂ (RationalWitt.map (augmentation X) x) :=
  DFunLike.congr_fun (rationalWittToSymmetricL_natural (Unitization.fstHom ℂ X).toRingHom Unitization.fst_star) x

def reducedWittSymmetricLEquiv : ReducedRationalWitt X ≃ₗ[ℤ] ReducedProjectiveRationalL X 0 where
  toFun x := ⟨rationalWittSymmetricLEquiv (Unitization ℂ X) x.val,by
    rw [LinearMap.mem_ker,rationalWittSymmetricLEquiv_aug,LinearMap.mem_ker.mp x.property,map_zero]⟩
  invFun x := ⟨(rationalWittSymmetricLEquiv (Unitization ℂ X)).symm x.val,by
    apply LinearMap.mem_ker.mpr
    apply (rationalWittSymmetricLEquiv ℂ).injective
    rw [← rationalWittSymmetricLEquiv_aug,LinearEquiv.apply_symm_apply,LinearMap.mem_ker.mp x.property,map_zero]⟩
  left_inv x := Subtype.ext ((rationalWittSymmetricLEquiv (Unitization ℂ X)).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((rationalWittSymmetricLEquiv (Unitization ℂ X)).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (rationalWittSymmetricLEquiv (Unitization ℂ X)) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (rationalWittSymmetricLEquiv (Unitization ℂ X)) r x.val)

theorem reducedWittSymmetricLEquiv_toLinearMap :
    (reducedWittSymmetricLEquiv X).toLinearMap=reducedWittToSymmetricL X := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

end Reduced

end Novikov
