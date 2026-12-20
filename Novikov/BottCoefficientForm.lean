module

public import Novikov.BottLineIndex
public import Novikov.BottExteriorClutch
public import Novikov.BottDoubleSphere

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix

namespace Novikov.BottIndex

open BottPeriodicity HermitianFormData

set_option backward.isDefEq.respectTransparency false

section Algebra

variable {K A d : Type*} [CommRing K] [Ring A] [Algebra K A] [StarRing K] [StarRing A] [StarModule K A]
    [Fintype d] [DecidableEq d]

def coefficientForm (a : HermitianFormData K d) (b : HermitianFormData A (Fin 1)) : HermitianFormData A d :=
  (a.exteriorProduct b).reindex ((Equiv.prodComm d (Fin 1)).trans (oneProdEquiv d))

omit [DecidableEq d] in
theorem coefficientForm_class (a : HermitianFormData K d) (b : HermitianFormData A (Fin 1)) :
    Witt.ofData (coefficientForm a b)=Witt.ofData (a.exteriorProduct b) :=
  Witt.ofData_reindex _ _

omit [DecidableEq d] in
theorem coefficientForm_projection (a : HermitianFormData K d) (p J : A)
    (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    (coefficientForm a (oneDimForm p J hp hJ hJJ hpJ)).projection=scalarCoefficient a.projection p := by
  ext i j
  rfl

omit [DecidableEq d] in
theorem coefficientForm_gram (a : HermitianFormData K d) (p J : A)
    (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    (coefficientForm a (oneDimForm p J hp hJ hJJ hpJ)).gram=scalarCoefficient a.gram (J*p) := by
  ext i j
  change a.gram i j • (diagonal (fun _ : Fin 1=>J)*diagonal (fun _ : Fin 1=>p)) 0 0=_
  rw [Matrix.diagonal_mul_diagonal]
  rfl

omit [DecidableEq d] in
theorem coefficientForm_inverse (a : HermitianFormData K d) (p J : A)
    (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    (coefficientForm a (oneDimForm p J hp hJ hJJ hpJ)).inverse=scalarCoefficient a.inverse (p*J) := by
  ext i j
  change a.inverse i j • (diagonal (fun _ : Fin 1=>p)*diagonal (fun _ : Fin 1=>J)) 0 0=_
  rw [Matrix.diagonal_mul_diagonal]
  rfl

theorem coefficientForm_projectionForm
    (e L : Matrix d d K) (he : e*e=e) (hL : Lᴴ=L) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    coefficientForm (projectionForm e L he hL hLL heL) (oneDimForm p J hp hJ hJJ hpJ)=
      projectionForm (scalarCoefficient e p) (scalarCoefficient L J)
        (by rw [← scalarCoefficient_mul,he,hp])
        (by rw [scalarCoefficient_star,hL,hJ])
        (by rw [← scalarCoefficient_mul,hLL,hJJ,scalarCoefficient_one])
        (by rw [scalarCoefficient_star,← scalarCoefficient_mul,heL,hpJ,scalarCoefficient_mul]) := by
  apply HermitianFormData.ext'
  · exact coefficientForm_projection _ p J hp hJ hJJ hpJ
  · rw [coefficientForm_gram]
    exact scalarCoefficient_mul _ _ _ _
  · rw [coefficientForm_inverse]
    exact scalarCoefficient_mul _ _ _ _

end Algebra

section Line

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]

omit [ContinuousStar A] in
theorem lineLiftBase_class (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    Witt.ofData (projectionForm (lineLiftBase p) (lineLiftPairing J)
      (lineLiftBase_idem p hp) (lineLiftPairing_star J hJ) (lineLiftPairing_sq J hJJ)
      (lineLiftBase_orthogonal p J hpJ))=Witt.ofData (oneDimForm p J hp hJ hJJ hpJ) := by
  have he := coefficientForm_projectionForm lineBaseProjection linePairing lineBaseProjection_idem
    linePairing_star linePairing_sq lineBaseProjection_orthogonal p J hp hJ hJJ hpJ
  change coefficientForm scalarBaseForm (oneDimForm p J hp hJ hJJ hpJ)=
    projectionForm (lineLiftBase p) (lineLiftPairing J)
      (lineLiftBase_idem p hp) (lineLiftPairing_star J hJ) (lineLiftPairing_sq J hJJ)
      (lineLiftBase_orthogonal p J hpJ) at he
  rw [← he,coefficientForm_class]
  rw [← Witt.ofData_isometry _ _ (scalarBaseForm_isometry.exteriorProduct (HermitianFormData.Isometry.refl _))]
  exact scalarUnit_exterior_class _

end Line

end Novikov.BottIndex

namespace Novikov.BottIndex

open Matrix HermitianFormData

variable {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]

theorem oneDim_map (f : A →⋆ₙ+* B)
    (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (hP : f p*f p=f p) (hL : star (f J)=f J) (hLL : f J*f J=1) (hPL : star (f p)*f J=f J*f p) :
    (oneDimForm p J hp hJ hJJ hpJ).map f=oneDimForm (f p) (f J) hP hL hLL hPL := by
  apply HermitianFormData.ext'
  · apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    rfl
  · change (diagonal (fun _ : Fin 1=>J)*diagonal (fun _ : Fin 1=>p)).map f=
      diagonal (fun _ : Fin 1=>f J)*diagonal (fun _ : Fin 1=>f p)
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    exact map_mul f J p
  · change (diagonal (fun _ : Fin 1=>p)*diagonal (fun _ : Fin 1=>J)).map f=
      diagonal (fun _ : Fin 1=>f p)*diagonal (fun _ : Fin 1=>f J)
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    exact map_mul f p J

end Novikov.BottIndex
