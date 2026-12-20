module

public import Novikov.OperatorStar
public import Novikov.CoefficientLift

@[expose] public section

noncomputable section

namespace Novikov.Cut

open Bost Bost.Analytic Bost.CrossedProduct WithLp PathCalculus
open scoped Matrix Matrix.Norms.Operator Classical

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]

abbrev WordMatrix (A : Type*) [NonUnitalCStarAlgebra A] (d : Type) :=
  Matrix d d (BanachUnitization ℂ A)

local instance realWordMatrix : NormedAlgebra ℝ (WordMatrix A d) := NormedAlgebra.restrictScalars ℝ ℂ _

def coefficientPairing (A : Type*) [NonUnitalCStarAlgebra A] (J : Matrix d d ℂ) : WordMatrix A d :=
  (algebraMap ℂ (BanachUnitization ℂ A)).mapMatrix J

theorem coefficientPairing_sq {J : Matrix d d ℂ} (hJ : J*J=1) :
    coefficientPairing A J * coefficientPairing A J = 1 := by
  rw [coefficientPairing,← map_mul,hJ,map_one]

theorem coefficientPairing_star {J : Matrix d d ℂ} (hJ : Jᴴ=J) :
    (coefficientPairing A J)ᴴ = coefficientPairing A J := by
  apply Matrix.ext
  intro i j
  change star (algebraMap ℂ (BanachUnitization ℂ A) (J j i)) = algebraMap ℂ _ (J i j)
  have h : star (J j i) = J i j := congrFun (congrFun hJ i) j
  rw [Algebra.algebraMap_eq_smul_one,star_smul,star_one,h,Algebra.algebraMap_eq_smul_one]

theorem wordAction_pairing (J : Matrix d d ℂ) (g : G) :
    wordAction α d g (coefficientPairing A J) = coefficientPairing A J := by
  apply Matrix.ext
  intro i j
  change unitizationAction α g (algebraMap ℂ _ (J i j)) = algebraMap ℂ _ (J i j)
  rw [Algebra.algebraMap_eq_smul_one,(unitizationAction α).map_smul,map_one]

theorem coefficientLift_pairing (J : Matrix d d ℂ) :
    coefficientLift α d (Moment.scalarPairing J) = single 1 (coefficientPairing A J) := by
  apply CrossedProduct.ext
  intro g
  apply Matrix.ext
  intro i j
  rw [coefficientLift_apply]
  change crossedUnitizationLift α (algebraMap ℂ _ (J i j)) g = _
  rw [AlgHom.commutes,algebraMap_eq_single,single_apply,single_apply]
  split <;> rfl

theorem wordAction_star [α.PreservesStar] (g : G) (a : WordMatrix A d) :
    wordAction α d g aᴴ = (wordAction α d g a)ᴴ := by
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  apply Unitization.ext
  · rfl
  · exact IsometricAction.PreservesStar.map_star g (ofLp (a j i)).snd

theorem wordMatrixSharp_involutive {K : WordMatrix A d} (hs : Kᴴ=K) (hu : K*K=1) :
    Function.Involutive (fun x : WordMatrix A d => K*xᴴ*K) := by
  intro x
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hs]
  rw [← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]

def wordMatrixSharp (K : WordMatrix A d) (hs : Kᴴ=K) (hu : K*K=1) : WordMatrix A d ≃L[ℝ] WordMatrix A d where
  toFun x := K*xᴴ*K
  invFun x := K*xᴴ*K
  left_inv := wordMatrixSharp_involutive hs hu
  right_inv := wordMatrixSharp_involutive hs hu
  map_add' x y := by simp [Matrix.conjTranspose_add,mul_add,add_mul]
  map_smul' r a := by
    change K*((r:ℂ) • a)ᴴ*K = (r:ℂ) • (K*aᴴ*K)
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,mul_smul_comm,smul_mul_assoc]
  continuous_toFun := (continuous_const.mul continuous_star).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_star).mul continuous_const

theorem coefficientLift_orthogonal [α.PreservesStar] (p : Matrix d d (CutAlgebra α))
    (J : Matrix d d ℂ) (hJJ : J*J=1) (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (g : G) :
    coefficientLift α d p g⁻¹ = wordAction α d g⁻¹
      (coefficientPairing A J * (coefficientLift α d p g)ᴴ * coefficientPairing A J) := by
  have hs := congrArg (fun z => coefficientLift α d z g⁻¹) hp
  rw [map_mul,map_mul,coefficientLift_pairing,mul_single_apply,single_mul_apply,IsometricAction.one_apply,
    inv_one,mul_one,one_mul,wordAction_pairing,coefficientLift_star,inv_inv] at hs
  rw [map_mul,map_mul,wordAction_pairing,mul_assoc,hs,← mul_assoc,coefficientPairing_sq hJJ,one_mul]

def pathCoefficientAdjoint [α.PreservesStar] (p : Matrix d d (CutAlgebra α))
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) :
    CoefficientAdjoint (wordAction α d) (coefficientLift α d p) where
  sharp := wordMatrixSharp (coefficientPairing A J) (coefficientPairing_star hJ) (coefficientPairing_sq hJJ)
  one := by
    change coefficientPairing A J * (1: WordMatrix A d)ᴴ * coefficientPairing A J = _
    rw [Matrix.conjTranspose_one,mul_one,coefficientPairing_sq hJJ]
  mul a b := by
    let K := coefficientPairing A J
    have hK : K*K=1 := coefficientPairing_sq hJJ
    change K*(a*b)ᴴ*K = K*bᴴ*K*(K*aᴴ*K)
    rw [Matrix.conjTranspose_mul]
    simp only [mul_assoc]
    rw [← mul_assoc K K,hK,one_mul]
  equivariant g a := by
    let K := coefficientPairing A J
    change K*(wordAction α d g a)ᴴ*K = wordAction α d g (K*aᴴ*K)
    rw [map_mul,map_mul,wordAction_star,wordAction_pairing]
  selfAdjoint := coefficientLift_orthogonal p J hJJ hp

theorem operator_test_star [α.PreservesStar] (p : Matrix d d (CutAlgebra α))
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p)
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) :
    TestStarCongruence R τ (wordAction α d) (coefficientLift α d p) :=
  (pathCoefficientAdjoint p J hJ hJJ hp).starCongruence R τ

end Novikov.Cut
