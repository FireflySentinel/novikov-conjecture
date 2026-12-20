module

public import Novikov.BottFiniteIndex
public import Novikov.BottIndexCommute

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct
open Matrix Bost

namespace Novikov.BottIndex

section Form

variable {R d : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R] [Fintype d] [DecidableEq d]

theorem form_double_zero_of_antiunitary (a : HermitianFormData R d) (F : Matrix d d R)
    (hF : F*F=1) (hP : Commute F a.projection) (hG : Fᴴ*a.gram*F=-a.gram) :
    Witt.ofData a+Witt.ofData a=0 := by
  let p := a.projection
  have hp : p*p=p := a.projection_sq
  have hFp : F*p=p*F := hP.eq
  have hcorner : p*(F*p)*p=F*p := by
    calc
      _ = (p*F)*p*p := by noncomm_ring
      _ = F*(p*p)*p := by rw [← hFp]; noncomm_ring
      _ = _ := by rw [hp,Matrix.mul_assoc,hp]
  have hsquare : (F*p)*(F*p)=p := by
    calc
      _ = F*(p*F)*p := by noncomm_ring
      _ = (F*F)*(p*p) := by rw [← hFp]; noncomm_ring
      _ = _ := by rw [hF,hp,Matrix.one_mul]
  have hg : (F*p)ᴴ*(-a.gram)*(F*p)=a.gram := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = -(pᴴ*(Fᴴ*a.gram*F)*p) := by noncomm_ring
      _ = pᴴ*a.gram*p := by rw [hG]; simp
      _ = _ := a.gram_corner
  let e : a.Isometry a.negative := ⟨F*p,F*p,hcorner,hcorner,hsquare,hsquare,hg⟩
  have he := Witt.ofData_isometry _ _ e
  rw [Witt.ofData_negative] at he
  exact eq_neg_iff_add_eq_zero.mp he

end Form

section Index

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

def indexFlip (m : ℕ) (F : A) : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) A) :=
  diagonal fun _ => diag m F

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem indexFlip_sq (m : ℕ) (F : A) (hF : F*F=1) : indexFlip m F*indexFlip m F=1 := by
  simp [indexFlip,Matrix.diagonal_mul_diagonal,diag_sq m F hF,Matrix.diagonal_one]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem indexFlip_adjoint (m : ℕ) (F J : A) (hFJ : star F*J*F=-J) :
    (indexFlip m F)ᴴ*Cut.signedPairing (diag m J)*indexFlip m F=-Cut.signedPairing (diag m J) := by
  have hdiag : (diag m F)ᴴ*diag m J*diag m F= -diag m J := by
    unfold diag
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    ext i j : 1
    by_cases hij : i=j <;> simp [hij,hFJ]
  unfold indexFlip Cut.signedPairing
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext i j : 1
  by_cases hij : i=j
  · subst j
    fin_cases i
    · change (diag m F)ᴴ*diag m J*diag m F=-diag m J
      exact hdiag
    · change (diag m F)ᴴ*(-diag m J)*diag m F=-(-diag m J)
      rw [Matrix.mul_neg,Matrix.neg_mul,hdiag]
    · change (diag m F)ᴴ*diag m J*diag m F=-diag m J
      exact hdiag
  · simp [hij]

theorem finiteIndexForm_double_zero (m : ℕ) (F J : A) (hF : F*F=1) (hFJ : star F*J*F=-J)
    (hJ : star J=J) (hJJ : J*J=1) (a : Laurent A) (ha : indexAdmissible m J a)
    (hc : ∀ k, Commute F (coeff a k)) (hc' : ∀ k, Commute F (coeff (sharpLaurent J a) k)) :
    Witt.ofData (finiteIndexForm m J hJ hJJ a ha)+Witt.ofData (finiteIndexForm m J hJ hJJ a ha)=0 := by
  let P := finiteIndexForm m J hJ hJJ a ha
  let U := indexFlip m F
  have hP : Commute U P.projection := correctedColumn_commute m F a (sharpLaurent J a) hc hc'
  apply form_double_zero_of_antiunitary P U (indexFlip_sq m F hF) hP
  change Uᴴ*(Cut.signedPairing (diag m J)*P.projection)*U=-(Cut.signedPairing (diag m J)*P.projection)
  calc
    _ = (Uᴴ*Cut.signedPairing (diag m J)*U)*P.projection := by
      calc
        _ = Uᴴ*Cut.signedPairing (diag m J)*(P.projection*U) := by noncomm_ring
        _ = _ := by rw [← hP.eq]; noncomm_ring
    _ = _ := by rw [indexFlip_adjoint m F J hFJ,Matrix.neg_mul]

omit [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [ContinuousStar A] in
theorem endpointReference_double_zero (m : ℕ) (F J : A) (hF : F*F=1) (hFJ : star F*J*F=-J)
    (hJ : star J=J) (hJJ : J*J=1) :
    Witt.ofData (endpointReference m J hJ hJJ)+Witt.ofData (endpointReference m J hJ hJJ)=0 := by
  let P := endpointReference m J hJ hJJ
  let U := indexFlip m F
  have hP : Commute U P.projection := by
    change diagonal (fun _ : Fin 3 => diag m F)*diagonal ![0,0,1]=diagonal ![0,0,1]*diagonal (fun _ : Fin 3 => diag m F)
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
  apply form_double_zero_of_antiunitary P U (indexFlip_sq m F hF) hP
  change Uᴴ*(Cut.signedPairing (diag m J)*P.projection)*U=-(Cut.signedPairing (diag m J)*P.projection)
  calc
    _ = (Uᴴ*Cut.signedPairing (diag m J)*U)*P.projection := by
      calc
        _ = Uᴴ*Cut.signedPairing (diag m J)*(P.projection*U) := by noncomm_ring
        _ = _ := by rw [← hP.eq]; noncomm_ring
    _ = _ := by rw [indexFlip_adjoint m F J hFJ,Matrix.neg_mul]

theorem finiteIndexClass_antiunitary_zero (m : ℕ) (F J : A) (hF : F*F=1) (hFJ : star F*J*F=-J)
    (hJ : star J=J) (hJJ : J*J=1) (a : Laurent A) (ha : indexAdmissible m J a)
    (hc : ∀ k, Commute F (coeff a k)) (hc' : ∀ k, Commute F (coeff (sharpLaurent J a) k)) :
    (1:ℚ) ⊗ₜ[ℤ] finiteIndexClass m J hJ hJJ a ha=0 := by
  have h₁ := finiteIndexForm_double_zero m F J hF hFJ hJ hJJ a ha hc hc'
  have h₂ := endpointReference_double_zero m F J hF hFJ hJ hJJ
  have h₃ : finiteIndexClass m J hJ hJJ a ha+finiteIndexClass m J hJ hJJ a ha=0 := by
    unfold finiteIndexClass
    rw [← map_add,show Witt.ofData (finiteIndexForm m J hJ hJJ a ha)-Witt.ofData (endpointReference m J hJ hJJ)+
      (Witt.ofData (finiteIndexForm m J hJ hJJ a ha)-Witt.ofData (endpointReference m J hJ hJJ))=
      (Witt.ofData (finiteIndexForm m J hJ hJJ a ha)+Witt.ofData (finiteIndexForm m J hJ hJJ a ha))-
      (Witt.ofData (endpointReference m J hJ hJJ)+Witt.ofData (endpointReference m J hJ hJJ)) by abel,
      h₁,h₂,sub_self,map_zero]
  calc
    _ = (1/2:ℚ) ⊗ₜ[ℤ] (finiteIndexClass m J hJ hJJ a ha+finiteIndexClass m J hJ hJJ a ha) := by rw [TensorProduct.tmul_add,← TensorProduct.add_tmul]; congr 1; norm_num
    _ = 0 := by rw [h₃,TensorProduct.tmul_zero]

end Index

end Novikov.BottIndex
