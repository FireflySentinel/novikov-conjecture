module

public import Mathlib
public import NovikovDefinitions.Witt

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov

variable {K S : Type*} [CommRing K] [Ring S] [Algebra K S] [StarRing K] [StarRing S] [StarModule K S]

def scalarTensor {i j k l : Type*} (a : Matrix i j K) (b : Matrix k l S) :
    Matrix (i×k) (j×l) S :=
  Matrix.kroneckerMapBilinear (LinearMap.lsmul K S) a b

namespace HermitianFormData

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def exteriorProduct (a : HermitianFormData K ι) (b : HermitianFormData S κ) :
    HermitianFormData S (ι×κ) := by
  have scalarTensor_mul (a b : Matrix ι ι K) (c d : Matrix κ κ S) :
      scalarTensor (a*b) (c*d) = scalarTensor a c * scalarTensor b d :=
    Matrix.kroneckerMapBilinear_mul_mul _ (fun _ _ _ _ => (smul_mul_smul_comm _ _ _ _).symm) _ _ _ _
  have scalarTensor_star (a : Matrix ι ι K) (b : Matrix κ κ S) :
      (scalarTensor a b)ᴴ = scalarTensor aᴴ bᴴ := by
    ext x y
    change star (a y.1 x.1 • b y.2 x.2) = (star (a y.1 x.1)) • star (b y.2 x.2)
    exact star_smul _ _
  exact {
    projection := scalarTensor a.projection b.projection
    gram := scalarTensor a.gram b.gram
    inverse := scalarTensor a.inverse b.inverse
    projection_sq := by rw [← scalarTensor_mul,a.projection_sq,b.projection_sq]
    gram_corner := by rw [scalarTensor_star,← scalarTensor_mul,← scalarTensor_mul,a.gram_corner,b.gram_corner]
    gram_selfAdjoint := by rw [scalarTensor_star,a.gram_selfAdjoint,b.gram_selfAdjoint]
    inverse_corner := by rw [scalarTensor_star,← scalarTensor_mul,← scalarTensor_mul,a.inverse_corner,b.inverse_corner]
    inverse_gram := by rw [← scalarTensor_mul,a.inverse_gram,b.inverse_gram]
    gram_inverse := by rw [← scalarTensor_mul,a.gram_inverse,b.gram_inverse,scalarTensor_star] }

end HermitianFormData

namespace Witt

variable {ι : Type*} [Fintype ι]

def exteriorAux (a : HermitianFormData K ι) : FreeAbelianGroup (HermitianForm S) →+ Witt S :=
  FreeAbelianGroup.lift fun b => Witt.ofData (a.exteriorProduct b.data)

def exterior (a : HermitianFormData K ι) : Witt S →+ Witt S :=
  if h : HermitianForm.relations S ≤ (exteriorAux a).ker then
    QuotientAddGroup.lift _ (exteriorAux a) h
  else 0

end Witt

section ContinuousFunctionAlgebra

variable {Y R : Type*} [TopologicalSpace Y] [NormedRing R] [NormedAlgebra ℂ R]
  [StarRing R] [StarModule ℂ R] [ContinuousStar R]

instance continuousFunctionAlgebra : Algebra C(Y,ℂ) C(Y,R) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun a => ⟨fun y => algebraMap ℂ R (a y),
        (continuous_algebraMap ℂ R).comp a.continuous⟩
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' := by intros; ext; simp
      map_mul' := by intros; ext; simp }
  commutes' a b := by ext y; exact Algebra.commutes _ _
  smul_def' a b := by ext y; exact Algebra.smul_def _ _

instance continuousFunctionStarModule : StarModule C(Y,ℂ) C(Y,R) where
  star_smul a b := by ext y; exact star_smul _ _

end ContinuousFunctionAlgebra

end Novikov
