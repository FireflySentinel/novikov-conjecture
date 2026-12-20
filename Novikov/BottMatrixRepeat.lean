module

public import Novikov.BottReduction
public import Novikov.MatrixSections
public import Novikov.WittMorita

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct
open Matrix

namespace Novikov.BottIndex

section Repeat

variable {R d : Type*} [Ring R] [StarRing R] [Fintype d]

def diagonalRepeatStar (n : ℕ) : R →⋆ₙ+* Matrix (Fin n) (Fin n) R where
  toFun a := diagonal fun _=>a
  map_zero' := by simp
  map_add' _ _ := by simp [Matrix.diagonal_add]
  map_mul' _ _ := by simp [Matrix.diagonal_mul_diagonal]
  map_star' _ := by ext i j; by_cases hij : i=j <;> simp [hij,Matrix.star_apply,Ne.symm]

@[simp] theorem diagonalRepeatStar_apply (n : ℕ) (a : R) (i j : Fin n) :
    diagonalRepeatStar n a i j = if i=j then a else 0 := by
  change diagonal (fun _ : Fin n => a) i j = _
  simp [Matrix.diagonal_apply]

def repeatForm (n : ℕ) (a : HermitianFormData R d) : HermitianFormData R (d×Fin n) :=
  (a.map (diagonalRepeatStar n)).flatten

def repeatFormEquiv (d : Type*) (n : ℕ) : d×Fin (n+1) ≃ (d×Fin n)⊕d :=
  ((Equiv.refl d).prodCongr (finSumFinEquiv : Fin n⊕Fin 1 ≃ Fin (n+1)).symm).trans
    ((Equiv.prodSumDistrib d (Fin n) (Fin 1)).trans
      ((Equiv.refl (d×Fin n)).sumCongr ((Equiv.prodComm d (Fin 1)).trans (oneProdEquiv d))))

theorem repeatForm_zero (a : HermitianFormData R d) : Witt.ofData (repeatForm 0 a)=0 := by
  have h : repeatForm 0 a=HermitianFormData.zeroForm _ :=
    HermitianFormData.ext' (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [h,Witt.ofData_zeroForm]

theorem repeatForm_succ (n : ℕ) (a : HermitianFormData R d) :
    (repeatForm (n+1) a).reindex (repeatFormEquiv d n)=(repeatForm n a).orthogonalSum a := by
  have hne (k : Fin n) : Fin.castAdd 1 k ≠ Fin.natAdd n (0:Fin 1) := by
    intro h
    have hv := congrArg Fin.val h
    change k.val=n+0 at hv
    omega
  apply HermitianFormData.ext' <;> ext (⟨i,k⟩|i) (⟨j,l⟩|j) <;>
    simp [repeatForm,repeatFormEquiv,HermitianFormData.reindex,HermitianFormData.orthogonalSum,
      HermitianFormData.flatten,HermitianFormData.map,Matrix.comp_apply,
      Matrix.submatrix,finSumFinEquiv,oneProdEquiv,hne,Ne.symm]

theorem repeatForm_class (n : ℕ) (a : HermitianFormData R d) : Witt.ofData (repeatForm n a)=n • Witt.ofData a := by
  induction n with
  | zero => rw [repeatForm_zero,zero_nsmul]
  | succ n hn =>
    rw [← Witt.ofData_reindex _ (repeatFormEquiv d n),repeatForm_succ,Witt.ofData_sum,hn,succ_nsmul]

variable [Algebra ℝ R] [StarModule ℝ R]

theorem flatten_repeatClass (n : ℕ) (x : Witt R) :
    Witt.flatten R (Fin n) (Witt.map (diagonalRepeatStar n) x)=n • x := by
  obtain ⟨a,rfl⟩ := Witt.exists_form x
  rw [← Witt.ofData_fin a,Witt.map_ofData,Witt.flatten_ofData]
  exact repeatForm_class n a.data

end Repeat

end Novikov.BottIndex

namespace Novikov.BottIndex

open BottPeriodicity

section ContinuousRepeat

variable {R : Type*} [NormedRing R] [StarRing R] [ContinuousStar R]

set_option backward.isDefEq.respectTransparency false

omit [ContinuousStar R] in
theorem diagonalRepeatStar_continuous (n : ℕ) : Continuous (diagonalRepeatStar (R:=R) n) := by
  apply continuous_matrix
  intro i j
  by_cases h : i=j
  · simp only [diagonalRepeatStar_apply,h,ite_true]
    fun_prop
  · simp [diagonalRepeatStar_apply,h,continuous_const]

omit [ContinuousStar R] in
theorem diagonalRepeatStar_smul {K : Type*} [SMulZeroClass K R] (n : ℕ) (c : K) (x : R) :
    diagonalRepeatStar n (c • x)=c • diagonalRepeatStar n x := by
  ext i j
  by_cases h : i=j <;> simp [diagonalRepeatStar_apply,h]

variable {Y : Type*} [TopologicalSpace Y]

local instance repeatMatrixTopology (n : ℕ) : TopologicalSpace (Matrix (Fin n) (Fin n) R) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix (Fin n) (Fin n) R))))))

local instance repeatMatrixContinuousStar (n : ℕ) : ContinuousStar (Matrix (Fin n) (Fin n) R) :=
  inferInstanceAs (@ContinuousStar (Matrix (Fin n) (Fin n) R) instTopologicalSpaceMatrix inferInstance)

variable [NormedAlgebra ℂ R] [StarModule ℂ R]

def repeatFunctionStar (n : ℕ) : C(Y,R) →⋆ₙ+* C(Y,Matrix (Fin n) (Fin n) R) :=
  functionStarMap Y (diagonalRepeatStar n) (diagonalRepeatStar_continuous n)

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem repeatFunctionStar_eq (n : ℕ) :
    (Cut.sectionMatrixEquiv (Y:=Y) (R:=R) (d:=Fin n)).toNonUnitalStarRingHom.comp
      (diagonalRepeatStar (R:=C(Y,R)) n)=repeatFunctionStar (Y:=Y) (R:=R) n := by
  ext a y i j
  change ((diagonalRepeatStar n a) i j) y=diagonalRepeatStar n (a y) i j
  by_cases h : i=j <;> simp [diagonalRepeatStar_apply,h]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem repeatFunctionStar_continuous [CompactSpace Y] (n : ℕ) : Continuous (repeatFunctionStar (Y:=Y) (R:=R) n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (diagonalRepeatStar_continuous (R:=R) n).comp (continuous_eval : Continuous (fun w : C(Y,R)×Y => w.1 w.2))

end ContinuousRepeat

end Novikov.BottIndex
