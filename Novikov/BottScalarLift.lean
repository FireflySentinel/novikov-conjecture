module

public import Novikov.BottExchange
public import Novikov.BottPhase

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open Matrix

namespace Novikov.BottIndex

section ScalarLift

variable {D ι κ μ : Type*} [Ring D] [Algebra ℂ D]

def coefficientMatrix (a : Matrix ι κ ℂ) (p : D) : Matrix ι κ D :=
  fun i j => a i j • p

theorem coefficientMatrix_mul [Fintype κ] (a : Matrix ι κ ℂ) (b : Matrix κ μ ℂ)
    (p q : D) :
    coefficientMatrix (a*b) (p*q)=coefficientMatrix a p*coefficientMatrix b q := by
  ext i j
  change (∑ k, a i k*b k j) • (p*q)=∑ k,(a i k • p)*(b k j • q)
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  exact (smul_mul_smul_comm _ _ _ _).symm

theorem coefficientMatrix_add (a : Matrix ι κ ℂ) (p q : D) :
    coefficientMatrix a (p+q)=coefficientMatrix a p+coefficientMatrix a q := by
  ext
  simp [coefficientMatrix,smul_add]

theorem coefficientMatrix_add_left (a b : Matrix ι κ ℂ) (p : D) :
    coefficientMatrix (a+b) p=coefficientMatrix a p+coefficientMatrix b p := by
  ext
  simp [coefficientMatrix,add_smul]

@[simp] theorem coefficientMatrix_zero (a : Matrix ι κ ℂ) :
    coefficientMatrix a (0:D)=0 := by ext; simp [coefficientMatrix]

@[simp] theorem coefficientMatrix_zero_left (p : D) :
    coefficientMatrix (0 : Matrix ι κ ℂ) p=0 := by ext; simp [coefficientMatrix]

@[simp] theorem coefficientMatrix_one [DecidableEq ι] :
    coefficientMatrix (1 : Matrix ι ι ℂ) (1:D)=1 := by
  ext i j
  by_cases hij : i=j <;> simp [coefficientMatrix,Matrix.one_apply,hij]

theorem coefficientMatrix_smul (c : ℂ) (a : Matrix ι κ ℂ) (p : D) :
    coefficientMatrix (c • a) p=c • coefficientMatrix a p := by
  ext i j
  simp [coefficientMatrix,smul_smul]

theorem coefficientMatrix_star [StarRing D] [StarModule ℂ D]
    (a : Matrix ι κ ℂ) (p : D) : (coefficientMatrix a p)ᴴ=coefficientMatrix aᴴ (star p) := by
  ext i j
  simp [coefficientMatrix,Matrix.conjTranspose_apply,star_smul]

def supportedMatrix [DecidableEq ι] (a : Matrix ι ι ℂ) (p : D) : Matrix ι ι D :=
  coefficientMatrix a p + coefficientMatrix (1 : Matrix ι ι ℂ) (1-p)

theorem supportedMatrix_mul [Fintype ι] [DecidableEq ι] (a b : Matrix ι ι ℂ)
    (p : D) (hp : p*p=p) :
    supportedMatrix (a*b) p=supportedMatrix a p*supportedMatrix b p := by
  have hq : (1-p)*(1-p)=1-p := by simp [mul_sub,sub_mul,hp]
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  unfold supportedMatrix
  simp only [add_mul,mul_add,← coefficientMatrix_mul,hp,hq,hpq,hqp,coefficientMatrix_zero,
    Matrix.mul_one,Matrix.one_mul,add_zero,zero_add]

theorem supportedMatrix_one [DecidableEq ι] (p : D) :
    supportedMatrix (1 : Matrix ι ι ℂ) p=1 := by
  rw [supportedMatrix,← coefficientMatrix_add,add_comm,sub_add_cancel,coefficientMatrix_one]

theorem supportedMatrix_idempotent_transport [Fintype ι] [DecidableEq ι]
    (u P Q : Matrix ι ι ℂ) (p : D) (hp : p*p=p) (h : u*P=Q*u) :
    supportedMatrix u p*coefficientMatrix P p=coefficientMatrix Q p*supportedMatrix u p := by
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  simp [supportedMatrix,add_mul,mul_add,← coefficientMatrix_mul,hp,hpq,hqp,h]

theorem supportedMatrix_unitary [Fintype ι] [DecidableEq ι] [StarRing D] [StarModule ℂ D]
    (u K : Matrix ι ι ℂ) (p J : D)
    (hp : p*p=p) (hpJ : star p*J=J*p) (hu : uᴴ*K*u=K) :
    (supportedMatrix u p)ᴴ*coefficientMatrix K J*supportedMatrix u p=coefficientMatrix K J := by
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hqJ : star (1-p)*J=J*(1-p) := by rw [star_sub,star_one,sub_mul,one_mul,hpJ,mul_sub,mul_one]
  have h₁ : star p*J*p=J*p := by rw [hpJ,mul_assoc,hp]
  have h₂ : star p*J*(1-p)=0 := by rw [hpJ,mul_assoc,hpq,mul_zero]
  have h₃ : star (1-p)*J*p=0 := by rw [hqJ,mul_assoc,hqp,mul_zero]
  have h₄ : star (1-p)*J*(1-p)=J*(1-p) := by
    rw [hqJ,mul_assoc]
    simp [mul_sub,sub_mul,hp]
  unfold supportedMatrix
  simp only [Matrix.conjTranspose_add,coefficientMatrix_star,Matrix.conjTranspose_one,
    Matrix.add_mul,Matrix.mul_add,← coefficientMatrix_mul,Matrix.one_mul,h₁,h₂,h₃,h₄,
    coefficientMatrix_zero,zero_add,add_zero,hu,← coefficientMatrix_add,← mul_add,add_comm p,sub_add_cancel,mul_one]

theorem coefficientMatrix_projection [Fintype ι] (P : Matrix ι ι ℂ) (hP : P*P=P)
    (p : D) (hp : p*p=p) :
    coefficientMatrix P p*coefficientMatrix P p=coefficientMatrix P p := by
  rw [← coefficientMatrix_mul,hP,hp]

theorem coefficientMatrix_orthogonal [Fintype ι] [StarRing D] [StarModule ℂ D]
    (P K : Matrix ι ι ℂ) (hP : Pᴴ*K=K*P)
    (p J : D) (hp : star p*J=J*p) :
    (coefficientMatrix P p)ᴴ*coefficientMatrix K J=coefficientMatrix K J*coefficientMatrix P p := by
  rw [coefficientMatrix_star,← coefficientMatrix_mul,← coefficientMatrix_mul,hP,hp]

end ScalarLift

section Continuity

variable {D X ι κ : Type*} [NormedRing D] [NormedAlgebra ℂ D] [TopologicalSpace X]

theorem coefficientMatrix_continuous (p : D) {a : X → Matrix ι κ ℂ} (ha : Continuous a) :
    Continuous fun x => coefficientMatrix (a x) p :=
  continuous_matrix (fun i j => (ha.matrix_elem i j).smul continuous_const)

theorem supportedMatrix_continuous [DecidableEq ι] (p : D)
    {a : X → Matrix ι ι ℂ} (ha : Continuous a) :
    Continuous fun x => supportedMatrix (a x) p := by
  unfold supportedMatrix
  exact (coefficientMatrix_continuous p ha).add continuous_const

end Continuity

end Novikov.BottIndex
