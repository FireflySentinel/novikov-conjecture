module

public import Novikov.ProjectiveLPeriodicityNaturality
public import Novikov.Assembly

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Novikov

universe v

section Rings

variable {R S : Type v} [Ring R] [StarRing R] [Ring S] [StarRing S]

def projectiveRingLPeriodicity (R : Type v) [Ring R] [StarRing R] (n : ℤ) :
    RingProjectiveL R n ≃+ RingProjectiveL R (n+4) :=
  (singleObjAdjointData R).matrixAdjointData.projectiveLPeriodicityFour n

theorem projectiveRingLPeriodicity_natural (f : R →+* S)
    (h : ∀ r : R, f (star r) = star (f r)) (n : ℤ) :
    (projectiveRingLMap f h (n+4)).comp (projectiveRingLPeriodicity R n).toAddMonoidHom =
      (projectiveRingLPeriodicity S n).toAddMonoidHom.comp (projectiveRingLMap f h n) :=
  projectiveLPeriodicityFour_natural (ringFunctor f) (singleObjAdjointData R)
    (singleObjAdjointData S) (fun g=>h g) n

def rationalRingLPeriodicity (R : Type v) [Ring R] [StarRing R] (n : ℤ) :
    rationalProjectiveRingL R n ≃ₗ[ℤ] rationalProjectiveRingL R (n+4) :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (projectiveRingLPeriodicity R n).toIntLinearEquiv

theorem rationalRingLPeriodicity_natural (f : R →+* S)
    (h : ∀ r : R, f (star r) = star (f r)) (n : ℤ) :
    (rationalProjectiveRingLMap f h (n+4)).comp (rationalRingLPeriodicity R n).toLinearMap =
      (rationalRingLPeriodicity S n).toLinearMap.comp (rationalProjectiveRingLMap f h n) := by
  apply TensorProduct.ext'
  intro q x
  change q ⊗ₜ[ℤ] projectiveRingLMap f h (n+4) (projectiveRingLPeriodicity R n x) =
    q ⊗ₜ[ℤ] projectiveRingLPeriodicity S n (projectiveRingLMap f h n x)
  exact congrArg (fun y=>q ⊗ₜ[ℤ] y) (DFunLike.congr_fun (projectiveRingLPeriodicity_natural f h n) x)

end Rings

section Reduced

variable (X : Type) [NonUnitalRing X] [StarRing X] [Module ℂ X]
  [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X]

theorem rationalRingLPeriodicity_aug (n : ℤ) (x : rationalProjectiveRingL (Unitization ℂ X) n) :
    projectiveAugmentationMap X (n+4) (rationalRingLPeriodicity (Unitization ℂ X) n x) =
      rationalRingLPeriodicity ℂ n (projectiveAugmentationMap X n x) :=
  DFunLike.congr_fun (rationalRingLPeriodicity_natural (Unitization.fstHom ℂ X).toRingHom
    Unitization.fst_star n) x

def reducedProjectiveLPeriodicity (n : ℤ) :
    ReducedProjectiveRationalL X n ≃ₗ[ℤ] ReducedProjectiveRationalL X (n+4) where
  toFun x := ⟨rationalRingLPeriodicity (Unitization ℂ X) n x.val, by
    rw [LinearMap.mem_ker,rationalRingLPeriodicity_aug,LinearMap.mem_ker.mp x.property,map_zero]⟩
  invFun x := ⟨(rationalRingLPeriodicity (Unitization ℂ X) n).symm x.val, by
    apply LinearMap.mem_ker.mpr
    apply (rationalRingLPeriodicity ℂ n).injective
    rw [← rationalRingLPeriodicity_aug,LinearEquiv.apply_symm_apply,
      LinearMap.mem_ker.mp x.property,map_zero]⟩
  left_inv x := Subtype.ext ((rationalRingLPeriodicity (Unitization ℂ X) n).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((rationalRingLPeriodicity (Unitization ℂ X) n).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (rationalRingLPeriodicity (Unitization ℂ X) n) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (rationalRingLPeriodicity (Unitization ℂ X) n) r x.val)

variable {Y : Type} [NonUnitalRing Y] [StarRing Y] [Module ℂ Y]
  [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y] [StarModule ℂ Y]

theorem reducedProjectiveLPeriodicity_natural (f : X →⋆ₙₐ[ℂ] Y) (n : ℤ) :
    (reducedProjectiveRationalLMap f (n+4)).comp (reducedProjectiveLPeriodicity X n).toLinearMap =
      (reducedProjectiveLPeriodicity Y n).toLinearMap.comp (reducedProjectiveRationalLMap f n) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (rationalRingLPeriodicity_natural (Unitization.starMap f).toRingHom
    (map_star (Unitization.starMap f)) n) x.val

end Reduced

end Novikov
