module

public import Novikov.BottFiniteIndexMap
public import Novikov.BottIndexAntiunitary
public import Novikov.WittSplitExact

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct
open Matrix Bost

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

def conjugationRingHom (S : A) (hS : S*S=1) : A →+* A where
  toFun a := S*a*S
  map_zero' := by simp
  map_one' := by simp [hS]
  map_add' _ _ := by noncomm_ring
  map_mul' a b := by
    change S*(a*b)*S=(S*a*S)*(S*b*S)
    calc
      _ = S*a*(S*S)*b*S := by rw [hS,mul_one]; noncomm_ring
      _ = _ := by noncomm_ring

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem conjugation_bound (S : A) (hS : S*S=1) : ∃ C : ℝ,∀ x, ‖conjugationRingHom S hS x‖≤C*‖x‖ := by
  refine ⟨‖S‖*‖S‖,fun x => ?_⟩
  change ‖S*x*S‖≤‖S‖*‖S‖*‖x‖
  calc
    _ ≤ ‖S*x‖*‖S‖ := norm_mul_le _ _
    _ ≤ (‖S‖*‖x‖)*‖S‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring

omit [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem conjugation_smul_real (S : A) (hS : S*S=1) (r : ℝ) (a : A) :
    conjugationRingHom S hS (r • a)=r • conjugationRingHom S hS a := by
  change S*(r • a)*S=r • (S*a*S)
  rw [mul_smul_comm,smul_mul_assoc]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem conjugation_smul_complex (S : A) (hS : S*S=1) (r : ℂ) (a : A) :
    conjugationRingHom S hS (r • a)=r • conjugationRingHom S hS a := by
  change S*(r • a)*S=r • (S*a*S)
  rw [mul_smul_comm,smul_mul_assoc]

def conjugateLaurent (S : A) (hS : S*S=1) (a : Laurent A) : Laurent A :=
  ringLaurentMap (conjugationRingHom S hS) (conjugation_bound S hS) a

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem conjugateLaurent_sharp (S J : A) (hS : S*S=1) (hJJ : J*J=1) (hSJ : star S*J*S=J)
    (a : Laurent A) :
    conjugateLaurent S hS (sharpLaurent J a)=sharpLaurent J (conjugateLaurent S hS a) := by
  have h₁ : star S*J=J*S := by
    calc
      _ = (star S*J)*(S*S) := by rw [hS,mul_one]
      _ = _ := by rw [← mul_assoc,hSJ]
  have h₂ : J*star S=S*J := by
    calc
      _ = J*star S*(J*J) := by rw [hJJ,mul_one]
      _ = J*(star S*J)*J := by noncomm_ring
      _ = _ := by rw [h₁,← mul_assoc,hJJ,one_mul]
  ext g
  change S*sharpLaurent J a g*S=sharpLaurent J (conjugateLaurent S hS a) g
  rw [sharpLaurent_apply,sharpLaurent_apply]
  change S*(J*star (a g⁻¹)*J)*S=J*star (S*a g⁻¹*S)*J
  rw [star_mul,star_mul]
  calc
    _ = (S*J)*star (a g⁻¹)*(J*S) := by noncomm_ring
    _ = (J*star S)*star (a g⁻¹)*(star S*J) := by rw [h₂,h₁]
    _ = _ := by noncomm_ring

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem conjugateLaurent_polar (S J : A) (hS : S*S=1) (hJJ : J*J=1) (hSJ : star S*J*S=J)
    (a : Laurent A) (ha : Summable fun n => tc n • quarterDefect a (sharpLaurent J a)^n) :
    conjugateLaurent S hS (polarLaurent J a)=polarLaurent J (conjugateLaurent S hS a) := by
  let f := conjugationRingHom S hS
  change ringLaurentMap f (conjugation_bound S hS) (polarLaurent J a)=_
  unfold polarLaurent polarFactor
  rw [map_mul,map_add,map_one,map_nsmul,ringLaurentMap_hT f _ _ ha,
    ringLaurentMap_quarterDefect f _ (conjugation_smul_complex S hS)]
  change conjugateLaurent S hS a*(1+2 • hT (quarterDefect (conjugateLaurent S hS a) (conjugateLaurent S hS (sharpLaurent J a))))=_
  rw [conjugateLaurent_sharp S J hS hJJ hSJ]

omit [StarModule ℝ A] in
theorem conjugateColumn (m : ℕ) (S J : A) (hS : S*S=1) (hJJ : J*J=1) (hSJ : star S*J*S=J)
    (a : Laurent A) (h : indexAdmissible m J a) :
    correctedColumn m (conjugateLaurent S hS a) (sharpLaurent J (conjugateLaurent S hS a))=
      indexFlip m S*correctedColumn m a (sharpLaurent J a)*indexFlip m S := by
  let f := conjugationRingHom S hS
  have hm := correctedColumn_map f (conjugation_smul_real S hS) (conjugation_bound S hS)
    (Ell1.continuous_of_bounded f.toAddMonoidHom (conjugation_bound S hS)) m a (sharpLaurent J a) h
  change f.mapMatrix.mapMatrix (correctedColumn m a (sharpLaurent J a))=
    correctedColumn m (conjugateLaurent S hS a) (conjugateLaurent S hS (sharpLaurent J a)) at hm
  rw [conjugateLaurent_sharp S J hS hJJ hSJ] at hm
  rw [← hm]
  ext i j : 1
  ext k l : 1
  change S*(correctedColumn m a (sharpLaurent J a) i j k l)*S=
    (indexFlip m S*correctedColumn m a (sharpLaurent J a)*indexFlip m S) i j k l
  simp only [indexFlip,Matrix.mul_diagonal,Matrix.diagonal_mul,diag]

theorem finiteIndexClass_conjugate (m : ℕ) (S J : A) (hS : S*S=1) (hJ : star J=J)
    (hJJ : J*J=1) (hSJ : star S*J*S=J) (a : Laurent A) (h : indexAdmissible m J a)
    (h' : indexAdmissible m J (conjugateLaurent S hS a)) :
    finiteIndexClass m J hJ hJJ (conjugateLaurent S hS a) h'=finiteIndexClass m J hJ hJJ a h := by
  let U := indexFlip m S
  let P := finiteIndexForm m J hJ hJJ a h
  let Q := finiteIndexForm m J hJ hJJ (conjugateLaurent S hS a) h'
  let K := Cut.signedPairing (diag m J)
  have hU : U*U=1 := indexFlip_sq m S hS
  have hUK : Uᴴ*K*U=K := by
    have hdiag : (diag m S)ᴴ*diag m J*diag m S=diag m J := by
      unfold diag
      rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      ext i j : 1
      by_cases hij : i=j <;> simp [hij,hSJ]
    change (indexFlip m S)ᴴ*Cut.signedPairing (diag m J)*indexFlip m S=_
    unfold indexFlip Cut.signedPairing
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    · exact hdiag
    · change (diag m S)ᴴ*(-diag m J)*diag m S=-diag m J
      rw [Matrix.mul_neg,Matrix.neg_mul,hdiag]
    · exact hdiag
  have hQ : Q.projection=U*P.projection*U := conjugateColumn m S J hS hJJ hSJ a h
  have hUQ : U*P.projection=Q.projection*U := by rw [hQ,Matrix.mul_assoc (_*_),hU,Matrix.mul_one]
  have hUK' : Uᴴ*K=K*U := by
    calc
      _ = (Uᴴ*K)*(U*U) := by rw [hU,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,hUK]
  have hK : Kᴴ=K := Cut.signedPairing_star _ (diag_star m J hJ)
  have hKK : K*K=1 := Cut.signedPairing_sq _ (diag_sq m J hJJ)
  have hPorth : P.projectionᴴ*K=K*P.projection := by
    have h := P.gram_selfAdjoint
    change (K*P.projection)ᴴ=K*P.projection at h
    rwa [Matrix.conjTranspose_mul,hK] at h
  have hQorth : Q.projectionᴴ*K=K*Q.projection := by
    have h := Q.gram_selfAdjoint
    change (K*Q.projection)ᴴ=K*Q.projection at h
    rwa [Matrix.conjTranspose_mul,hK] at h
  have he := Witt.ofData_isometry P Q (HermitianFormData.projectionConjugateIsometry P.projection Q.projection K U U
    P.projection_sq Q.projection_sq hK hKK hPorth hQorth hU hU hUQ hUK')
  unfold finiteIndexClass
  change Witt.flatten A (Fin m) (Witt.ofData Q-Witt.ofData (endpointReference m J hJ hJJ))=
    Witt.flatten A (Fin m) (Witt.ofData P-Witt.ofData (endpointReference m J hJ hJJ))
  rw [← he]

end Novikov.BottIndex
