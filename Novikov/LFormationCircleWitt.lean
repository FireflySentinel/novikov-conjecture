module

public import Novikov.LFormationCircleClutch

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval TensorProduct
open Matrix

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
  [ContinuousStar A]

local notation "M" => Matrix (Fin 2) (Fin 2) A
local notation "D" => C(LoopCircle,M)

variable {J : A} (x : RelativePair J)

def circleClutchPairedForm (hJ : star J=J) (hJJ : J*J=1) : HermitianFormData D (Fin 1) :=
  oneDimForm (circleClutch x) (ContinuousMap.const LoopCircle (circleClutchPairing J))
    (circleClutch_idem x)
    (by apply ContinuousMap.ext; intro t; change star (circleClutchPairing J)=_; simp [blockTwo_star,hJ])
    (by apply ContinuousMap.ext; intro t; change circleClutchPairing J*circleClutchPairing J=1; simp [blockTwo_mul,blockTwo_one,hJJ])
    (circleClutch_orthogonal x)

def circleClutchReferenceForm (J : A) (hJ : star J=J) (hJJ : J*J=1) : HermitianFormData D (Fin 1) :=
  oneDimForm (ContinuousMap.const LoopCircle (circleClutchBase : M))
    (ContinuousMap.const LoopCircle (circleClutchPairing J))
    (by apply ContinuousMap.ext; intro t; change (circleClutchBase : M)*circleClutchBase=_; simp [blockTwo_mul])
    (by apply ContinuousMap.ext; intro t; change star (circleClutchPairing J)=_; simp [blockTwo_star,hJ])
    (by apply ContinuousMap.ext; intro t; change circleClutchPairing J*circleClutchPairing J=1; simp [blockTwo_mul,blockTwo_one,hJJ])
    (by apply ContinuousMap.ext; intro t; change star (circleClutchBase : M)*circleClutchPairing J=
      circleClutchPairing J*circleClutchBase; simp [blockTwo_star,blockTwo_mul])

def circleClutchWitt (hJ : star J=J) (hJJ : J*J=1) : Witt D :=
  Witt.ofData (circleClutchPairedForm x hJ hJJ)-Witt.ofData (circleClutchReferenceForm J hJ hJJ)

def circleClutchEvaluation : D →⋆ₙ+* M where
  toFun f := f 0
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem circleClutchWitt_eval_zero (hJ : star J=J) (hJJ : J*J=1) :
    Witt.map (circleClutchEvaluation (A:=A)) (circleClutchWitt x hJ hJJ)=0 := by
  unfold circleClutchWitt
  rw [map_sub,Witt.map_ofData,Witt.map_ofData]
  apply sub_eq_zero.mpr
  apply congrArg Witt.ofData
  apply HermitianFormData.ext'
  · change (Matrix.diagonal (fun _ : Fin 1 => circleClutch x)).map (circleClutchEvaluation (A:=A))=
      (Matrix.diagonal (fun _ : Fin 1 => ContinuousMap.const LoopCircle (circleClutchBase : M))).map
        (circleClutchEvaluation (A:=A))
    ext i j : 1
    fin_cases i
    fin_cases j
    simp only [Matrix.map_apply,Matrix.diagonal_apply_eq]
    exact circleClutch_zero x
  · change (Matrix.diagonal (fun _ : Fin 1 => ContinuousMap.const LoopCircle (circleClutchPairing J))*
        Matrix.diagonal (fun _ : Fin 1 => circleClutch x)).map (circleClutchEvaluation (A:=A))=
      (Matrix.diagonal (fun _ : Fin 1 => ContinuousMap.const LoopCircle (circleClutchPairing J))*
        Matrix.diagonal (fun _ : Fin 1 => ContinuousMap.const LoopCircle (circleClutchBase : M))).map
          (circleClutchEvaluation (A:=A))
    simp only [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i
    fin_cases j
    simp only [Matrix.map_apply,Matrix.diagonal_apply_eq]
    change circleClutchPairing J*circleClutch x 0=circleClutchPairing J*circleClutchBase
    rw [circleClutch_zero]
  · change (Matrix.diagonal (fun _ : Fin 1 => circleClutch x)*
      Matrix.diagonal (fun _ : Fin 1 => ContinuousMap.const LoopCircle (circleClutchPairing J))).map
        (circleClutchEvaluation (A:=A))=
      (Matrix.diagonal (fun _ : Fin 1 => ContinuousMap.const LoopCircle (circleClutchBase : M))*
      Matrix.diagonal (fun _ : Fin 1 => ContinuousMap.const LoopCircle (circleClutchPairing J))).map
        (circleClutchEvaluation (A:=A))
    simp only [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i
    fin_cases j
    simp only [Matrix.map_apply,Matrix.diagonal_apply_eq]
    change circleClutch x 0*circleClutchPairing J=circleClutchBase*circleClutchPairing J
    rw [circleClutch_zero]

end Novikov.BottIndex
