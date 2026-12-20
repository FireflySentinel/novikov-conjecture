module

public import Novikov.BottIteration
public import Novikov.BottExactClass
public import Novikov.WittHomotopy

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.Cut

open BottPeriodicity HermitianFormData

variable {R ι Y Z : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [NormedStarGroup R] [ContinuousStar R] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z]

def familyMatrix (F : Z×Y → Matrix ι ι R) (hF : Continuous F) (z : Z) :
    Matrix ι ι C(Y,R) :=
  fun i j => (⟨fun p => F p i j,hF.matrix_elem i j⟩ : C(Z×Y,R)).curry z

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℝ R] [NormedStarGroup R] [ContinuousStar R] [Fintype ι] [DecidableEq ι] [CompactSpace Y] in
theorem familyMatrix_continuous (F : Z×Y → Matrix ι ι R) (hF : Continuous F) :
    Continuous (familyMatrix F hF) :=
  continuous_matrix fun i j => (⟨fun p => F p i j,hF.matrix_elem i j⟩ : C(Z×Y,R)).curry.continuous

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℝ R] [NormedStarGroup R] [ContinuousStar R] [Fintype ι] [DecidableEq ι] [CompactSpace Y] in
@[simp] theorem familyMatrix_apply (F : Z×Y → Matrix ι ι R) (hF : Continuous F)
    (z : Z) (i j : ι) (y : Y) : familyMatrix F hF z i j y = F (z,y) i j := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℝ R] [NormedStarGroup R] [ContinuousStar R] [DecidableEq ι] [CompactSpace Y] in
theorem familyMatrix_idem (F : Z×Y → Matrix ι ι R) (hF : Continuous F)
    (hp : ∀ p, F p*F p=F p) (z : Z) :
    familyMatrix F hF z * familyMatrix F hF z = familyMatrix F hF z := by
  ext i j y
  simpa [Matrix.mul_apply] using congrArg (fun M : Matrix ι ι R => M i j) (hp (z,y))

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [NormedStarGroup R] [Fintype ι] [DecidableEq ι] [CompactSpace Y] in
theorem constantMatrix_star {J : Matrix ι ι R} (hJ : Jᴴ=J) :
    (constantMatrix J Y)ᴴ=constantMatrix J Y := by
  unfold constantMatrix
  rw [← HermitianFormData.map_conjTranspose,hJ]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [NormedStarGroup R] [CompactSpace Y] in
theorem constantMatrix_sq {J : Matrix ι ι R} (hJJ : J*J=1) :
    constantMatrix J Y*constantMatrix J Y=1 := by
  unfold constantMatrix
  rw [← Matrix.map_mul,hJJ]
  ext i j y
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [NormedStarGroup R] [DecidableEq ι] [CompactSpace Y] in
theorem familyMatrix_orthogonal (F : Z×Y → Matrix ι ι R) (hF : Continuous F)
    (J : Matrix ι ι R) (horth : ∀ p, (F p)ᴴ*J=J*F p) (z : Z) :
    (familyMatrix F hF z)ᴴ * constantMatrix J Y =
      constantMatrix J Y * familyMatrix F hF z := by
  ext i j y
  simpa [constantMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,ContinuousMap.star_apply] using
    congrArg (fun M : Matrix ι ι R => M i j) (horth (z,y))

def familyProjectionForm (F : Z×Y → Matrix ι ι R) (hF : Continuous F)
    (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : ∀ p, F p*F p=F p) (horth : ∀ p, (F p)ᴴ*J=J*F p) (z : Z) :
    HermitianFormData C(Y,R) ι :=
  projectionForm (familyMatrix F hF z) (constantMatrix J Y) (familyMatrix_idem F hF hp z)
    (constantMatrix_star hJ) (constantMatrix_sq hJJ) (familyMatrix_orthogonal F hF J horth z)

theorem familyProjectionClass_constant [PreconnectedSpace Z]
    (F : Z×Y → Matrix ι ι R) (hF : Continuous F)
    (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1) (hp : ∀ p, F p*F p=F p)
    (horth : ∀ p, (F p)ᴴ*J=J*F p) (x y : Z) :
    Witt.ofData (familyProjectionForm F hF J hJ hJJ hp horth x) =
      Witt.ofData (familyProjectionForm F hF J hJ hJJ hp horth y) :=
  projectionForm_class_constant (familyMatrix F hF) (familyMatrix_continuous F hF)
    (constantMatrix J Y) (familyMatrix_idem F hF hp) (constantMatrix_star hJ) (constantMatrix_sq hJJ)
    (familyMatrix_orthogonal F hF J horth) x y

end Novikov.Cut
