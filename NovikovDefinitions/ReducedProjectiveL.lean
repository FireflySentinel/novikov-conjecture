module

public import NovikovDefinitions.ProjectiveLMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Classical TensorProduct

namespace Novikov

universe v

section Rings

variable {R S : Type v} [Ring R] [StarRing R] [Ring S] [StarRing S]

abbrev RingProjectiveL (R : Type v) [Ring R] [StarRing R] (n : ℤ) :=
  (singleObjAdjointData R).matrixAdjointData.ProjectiveSymmetricL n

def ringFunctor (f : R →+* S) : SingleObj R ⥤ SingleObj S :=
  SingleObj.mapHom R S f.toMonoidHom

instance ringFunctor_additive (f : R →+* S) : (ringFunctor f).Additive where
  map_add {_ _} x y := f.map_add x y

def projectiveRingLMap (f : R →+* S) (h : ∀ r : R, f (star r) = star (f r)) (n : ℤ) :
    RingProjectiveL R n →+ RingProjectiveL S n :=
  projectiveSymmetricLMap (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
    (fun g => h g) n

def rationalProjectiveRingL (R : Type v) [Ring R] [StarRing R] (n : ℤ) :=
  ℚ ⊗[ℤ] RingProjectiveL R n

instance (n : ℤ) : AddCommGroup (rationalProjectiveRingL R n) := inferInstanceAs
  (AddCommGroup (ℚ ⊗[ℤ] RingProjectiveL R n))

instance (n : ℤ) : Module ℤ (rationalProjectiveRingL R n) := inferInstanceAs
  (Module ℤ (ℚ ⊗[ℤ] RingProjectiveL R n))

def rationalProjectiveRingLMap (f : R →+* S) (h : ∀ r : R, f (star r) = star (f r)) (n : ℤ) :
    rationalProjectiveRingL R n →ₗ[ℤ] rationalProjectiveRingL S n :=
  TensorProduct.map LinearMap.id (projectiveRingLMap f h n).toIntLinearMap

end Rings

def projectiveAugmentationMap (X : Type) [NonUnitalRing X] [StarRing X] [Module ℂ X]
    [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X] (n : ℤ) :
    rationalProjectiveRingL (Unitization ℂ X) n →ₗ[ℤ] rationalProjectiveRingL ℂ n :=
  rationalProjectiveRingLMap (Unitization.fstHom (R := ℂ) (A := X)).toRingHom
    (fun x => Unitization.fst_star x) n

abbrev ReducedProjectiveRationalL (X : Type) [NonUnitalRing X] [StarRing X] [Module ℂ X]
    [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X] (n : ℤ) :=
  LinearMap.ker (projectiveAugmentationMap X n)

end Novikov
