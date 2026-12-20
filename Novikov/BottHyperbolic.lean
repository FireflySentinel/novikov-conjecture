module

public import Novikov.BottClutchTransport

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov.BottIndex

variable {R ι : Type*} [Ring R] [StarRing R] [Fintype ι]

def hyperbolicProjection (p : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks p 0 0 pᴴ

theorem hyperbolicProjection_sq (p : Matrix ι ι R) (hp : p*p=p) :
    hyperbolicProjection p*hyperbolicProjection p=hyperbolicProjection p := by
  simp [hyperbolicProjection,fromBlocks_multiply,← Matrix.conjTranspose_mul,hp]

theorem hyperbolicProjection_orth (p : Matrix ι ι R) :
    (hyperbolicProjection p)ᴴ*freeHyperbolicPairing =
      freeHyperbolicPairing*hyperbolicProjection p := by
  simp [hyperbolicProjection,freeHyperbolicPairing,
    Matrix.fromBlocks_conjTranspose,fromBlocks_multiply]

theorem projectionForm_hyperbolic (p : Matrix ι ι R) (hp : p*p=p) :
    HermitianFormData.projectionForm (hyperbolicProjection p)
      freeHyperbolicPairing (hyperbolicProjection_sq p hp)
      freeHyperbolicPairing_star freeHyperbolicPairing_sq
      (hyperbolicProjection_orth p)=HermitianFormData.hyperbolic p hp := by
  apply HermitianFormData.ext' <;>
    simp [HermitianFormData.projectionForm,HermitianFormData.hyperbolic,
      hyperbolicProjection,freeHyperbolicPairing,fromBlocks_multiply]

theorem hyperbolicProjection_class (p : Matrix ι ι R) (hp : p*p=p) :
    Witt.ofData (HermitianFormData.projectionForm (hyperbolicProjection p)
      freeHyperbolicPairing (hyperbolicProjection_sq p hp)
      freeHyperbolicPairing_star freeHyperbolicPairing_sq
      (hyperbolicProjection_orth p))=0 := by
  rw [projectionForm_hyperbolic p hp,Witt.ofData_hyperbolic p hp]

def firstBlock : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks 1 0 0 0

omit [StarRing R] in
theorem commute_firstBlock {X : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (h : Commute firstBlock X) : X=fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
  rw [← fromBlocks_toBlocks X] at h
  have he := h.eq
  simp only [firstBlock,fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_one,Matrix.mul_zero,add_zero] at he
  have h₁ := congrArg Matrix.toBlocks₁₂ he
  have h₂ := congrArg Matrix.toBlocks₂₁ he
  simp only [toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁] at h₁ h₂
  nth_rw 1 [← fromBlocks_toBlocks X]
  rw [h₁,h₂.symm]

theorem hyperbolicProjection_of_commute {X : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hc : Commute firstBlock X)
    (hJ : Xᴴ*freeHyperbolicPairing=freeHyperbolicPairing*X) :
    X=hyperbolicProjection X.toBlocks₁₁ := by
  rw [commute_firstBlock hc] at hJ
  simp only [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,
    freeHyperbolicPairing,fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,
    Matrix.mul_one,Matrix.mul_zero,add_zero,zero_add] at hJ
  have h := congrArg Matrix.toBlocks₁₂ hJ
  simp only [toBlocks_fromBlocks₁₂] at h
  nth_rw 1 [commute_firstBlock hc]
  rw [hyperbolicProjection,h]

theorem hyperbolic_class_of_commute {X : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hX : X*X=X) (hc : Commute firstBlock X)
    (hJ : Xᴴ*freeHyperbolicPairing=freeHyperbolicPairing*X) :
    Witt.ofData (HermitianFormData.projectionForm X freeHyperbolicPairing
      hX freeHyperbolicPairing_star freeHyperbolicPairing_sq hJ)=0 := by
  let p := X.toBlocks₁₁
  have he : X=hyperbolicProjection p := hyperbolicProjection_of_commute hc hJ
  have hp : p*p=p := by
    rw [he] at hX
    have h := congrArg Matrix.toBlocks₁₁ hX
    simpa [hyperbolicProjection,fromBlocks_multiply] using h
  have hForm : HermitianFormData.projectionForm X freeHyperbolicPairing
      hX freeHyperbolicPairing_star freeHyperbolicPairing_sq hJ =
      HermitianFormData.hyperbolic p hp := by
    apply HermitianFormData.ext' <;>
      simp only [HermitianFormData.projectionForm,HermitianFormData.hyperbolic,he,
        hyperbolicProjection,freeHyperbolicPairing,fromBlocks_multiply,
        Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add]
  rw [hForm,Witt.ofData_hyperbolic]

end Novikov.BottIndex
