module

public import Novikov.BottRelative

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.BottIndex

def blockTwo {A : Type*} (a b c d : A) : Matrix (Fin 2) (Fin 2) A := !![a,b;c,d]

section Block

variable {A : Type*} [Ring A]

theorem blockTwo_mul (a b c d e f g h : A) :
    blockTwo a b c d*blockTwo e f g h=blockTwo (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwo,Matrix.mul_apply,Fin.sum_univ_two]

theorem blockTwo_one : blockTwo (1:A) 0 0 1=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwo]

theorem blockTwo_star [StarRing A] (a b c d : A) :
    star (blockTwo a b c d)=blockTwo (star a) (star c) (star b) (star d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem relative_unitary_mul [StarRing A] {u v J : A}
    (hu : star u*J*u=J) (hv : star v*J*v=J) : star (u*v)*J*(u*v)=J := by
  rw [star_mul]
  calc
    _ = star v*(star u*J*u)*v := by noncomm_ring
    _ = _ := by rw [hu,hv]

end Block

section Rotation

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

def pairRotation (t : I) : Matrix (Fin 2) (Fin 2) A :=
  let θ := Real.pi*(t:ℝ)/2
  blockTwo (Real.cos θ • 1) (-(Real.sin θ • 1)) (Real.sin θ • 1) (Real.cos θ • 1)

def pairRotationInv (t : I) : Matrix (Fin 2) (Fin 2) A :=
  let θ := Real.pi*(t:ℝ)/2
  blockTwo (Real.cos θ • 1) (Real.sin θ • 1) (-(Real.sin θ • 1)) (Real.cos θ • 1)

omit [StarRing A] [StarModule ℝ A] in
theorem pairRotation_inverse (t : I) :
    pairRotation (A:=A) t*pairRotationInv (A:=A) t=1 ∧ pairRotationInv (A:=A) t*pairRotation (A:=A) t=1 := by
  let θ := Real.pi*(t:ℝ)/2
  let c := Real.cos θ
  let s := Real.sin θ
  have hcs : c*c+s*s=1 := by dsimp [c,s]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsc : s*s+c*c=1 := by linarith
  have hcomm : c*s=s*c := mul_comm _ _
  have h₁ : c • c • (1:A)+s • s • 1=1 := by
    rw [smul_smul,smul_smul,← add_smul,hcs,one_smul]
  have h₂ : s • s • (1:A)+c • c • 1=1 := by rw [add_comm,h₁]
  have h₃ : (c • (1:A))*(s • 1)=(s • 1)*(c • 1) := by
    rw [smul_mul_smul_comm,smul_mul_smul_comm,hcomm]
  change blockTwo (c • (1:A)) (-(s • 1)) (s • 1) (c • 1) *
      blockTwo (c • 1) (s • 1) (-(s • 1)) (c • 1)=1 ∧
    blockTwo (c • (1:A)) (s • 1) (-(s • 1)) (c • 1) *
      blockTwo (c • 1) (-(s • 1)) (s • 1) (c • 1)=1
  constructor <;> simp [blockTwo_mul,h₁,h₂,h₃,blockTwo_one]

theorem pairRotation_star (t : I) : star (pairRotation (A:=A) t)=pairRotationInv t := by
  simp [pairRotation,pairRotationInv,blockTwo_star,star_smul]

omit [StarRing A] [StarModule ℝ A] in
theorem pairRotation_commute (J : A) (t : I) :
    Commute (blockTwo J 0 0 J) (pairRotation t) := by
  change blockTwo J 0 0 J*pairRotation t=pairRotation t*blockTwo J 0 0 J
  simp [pairRotation,blockTwo_mul]

theorem pairRotation_unitary (J : A) (t : I) :
    star (pairRotation t)*blockTwo J 0 0 J*pairRotation t=blockTwo J 0 0 J := by
  rw [pairRotation_star,mul_assoc,(pairRotation_commute J t).eq,← mul_assoc,
    (pairRotation_inverse (A:=A) t).2,one_mul]

theorem pairRotationInv_unitary (J : A) (t : I) :
    star (pairRotationInv t)*blockTwo J 0 0 J*pairRotationInv t=blockTwo J 0 0 J := by
  have hstar : star (pairRotationInv (A:=A) t)=pairRotation t := by rw [← pairRotation_star,star_star]
  rw [hstar,← (pairRotation_commute J t).eq,mul_assoc,(pairRotation_inverse (A:=A) t).1,mul_one]

omit [StarRing A] [StarModule ℝ A] in
@[simp] theorem pairRotation_zero : pairRotation (A:=A) 0=1 := by simp [pairRotation,blockTwo_one]

omit [StarRing A] [StarModule ℝ A] in
@[simp] theorem pairRotationInv_zero : pairRotationInv (A:=A) 0=1 := by simp [pairRotationInv,blockTwo_one]

omit [StarRing A] [StarModule ℝ A] in
@[simp] theorem pairRotation_one : pairRotation (A:=A) 1=blockTwo 0 (-1) 1 0 := by
  simp [pairRotation,Real.cos_pi_div_two,Real.sin_pi_div_two]

omit [StarRing A] [StarModule ℝ A] in
@[simp] theorem pairRotationInv_one : pairRotationInv (A:=A) 1=blockTwo 0 1 (-1) 0 := by
  simp [pairRotationInv,Real.cos_pi_div_two,Real.sin_pi_div_two]

def cancelPair (u v : A) (t : I) : Matrix (Fin 2) (Fin 2) A :=
  blockTwo u 0 0 1*pairRotation t*blockTwo 1 0 0 v*pairRotationInv t

def cancelPairInv (u v : A) (t : I) : Matrix (Fin 2) (Fin 2) A :=
  pairRotation t*blockTwo 1 0 0 u*pairRotationInv t*blockTwo v 0 0 1

omit [StarRing A] [StarModule ℝ A] in
theorem cancelPair_inverse (u v : A) (huv : u*v=1) (hvu : v*u=1) (t : I) :
    cancelPair u v t*cancelPairInv u v t=1 ∧ cancelPairInv u v t*cancelPair u v t=1 := by
  have h₁ : blockTwo u 0 0 (1:A)*blockTwo v 0 0 1=1 := by simp [blockTwo_mul,huv,blockTwo_one]
  have h₂ : blockTwo v 0 0 (1:A)*blockTwo u 0 0 1=1 := by simp [blockTwo_mul,hvu,blockTwo_one]
  have h₃ : blockTwo (1:A) 0 0 v*blockTwo 1 0 0 u=1 := by simp [blockTwo_mul,hvu,blockTwo_one]
  have h₄ : blockTwo (1:A) 0 0 u*blockTwo 1 0 0 v=1 := by simp [blockTwo_mul,huv,blockTwo_one]
  have hR := pairRotation_inverse (A:=A) t
  unfold cancelPair cancelPairInv
  constructor
  · calc
      _ = blockTwo u 0 0 1*pairRotation t*blockTwo 1 0 0 v*
        (pairRotationInv t*pairRotation t)*blockTwo 1 0 0 u*pairRotationInv t*blockTwo v 0 0 1 := by noncomm_ring
      _ = blockTwo u 0 0 1*pairRotation t*(blockTwo 1 0 0 v*blockTwo 1 0 0 u)*pairRotationInv t*blockTwo v 0 0 1 := by
        rw [hR.2,mul_one]; noncomm_ring
      _ = 1 := by rw [h₃,mul_one,mul_assoc (blockTwo u 0 0 1),hR.1,mul_one,h₁]
  · calc
      _ = pairRotation t*blockTwo 1 0 0 u*pairRotationInv t*
        (blockTwo v 0 0 1*blockTwo u 0 0 1)*pairRotation t*blockTwo 1 0 0 v*pairRotationInv t := by noncomm_ring
      _ = pairRotation t*blockTwo 1 0 0 u*(pairRotationInv t*pairRotation t)*
        blockTwo 1 0 0 v*pairRotationInv t := by rw [h₂,mul_one]; noncomm_ring
      _ = pairRotation t*(blockTwo 1 0 0 u*blockTwo 1 0 0 v)*pairRotationInv t := by rw [hR.2,mul_one]; noncomm_ring
      _ = 1 := by rw [h₄,mul_one,hR.1]

theorem cancelPair_unitary (u v J : A) (huJ : star u*J*u=J) (hvJ : star v*J*v=J) (t : I) :
    star (cancelPair u v t)*blockTwo J 0 0 J*cancelPair u v t=blockTwo J 0 0 J := by
  have hu : star (blockTwo u 0 0 (1:A))*blockTwo J 0 0 J*blockTwo u 0 0 1=blockTwo J 0 0 J := by
    simp [blockTwo_star,blockTwo_mul,huJ]
  have hv : star (blockTwo (1:A) 0 0 v)*blockTwo J 0 0 J*blockTwo 1 0 0 v=blockTwo J 0 0 J := by
    simp [blockTwo_star,blockTwo_mul,hvJ]
  exact relative_unitary_mul (relative_unitary_mul (relative_unitary_mul hu (pairRotation_unitary J t)) hv)
    (pairRotationInv_unitary J t)

omit [StarRing A] [StarModule ℝ A] in
@[simp] theorem cancelPair_zero (u v : A) : cancelPair u v 0=blockTwo u 0 0 v := by
  simp [cancelPair,blockTwo_mul]

omit [StarRing A] [StarModule ℝ A] in
theorem cancelPair_one (u v : A) (huv : u*v=1) : cancelPair u v 1=1 := by
  simp [cancelPair,blockTwo_mul,huv,blockTwo_one]

def negativePairConjugation (F : A) : Matrix (Fin 2) (Fin 2) A := blockTwo 1 0 0 F

def cancelNegativePair (F u v : A) (t : I) : Matrix (Fin 2) (Fin 2) A :=
  negativePairConjugation F*cancelPair u v t*negativePairConjugation F

def cancelNegativePairInv (F u v : A) (t : I) : Matrix (Fin 2) (Fin 2) A :=
  negativePairConjugation F*cancelPairInv u v t*negativePairConjugation F

omit [Algebra ℝ A] [StarRing A] [StarModule ℝ A] in
theorem negativePairConjugation_sq (F : A) (hF : F*F=1) :
    negativePairConjugation F*negativePairConjugation F=1 := by
  simp [negativePairConjugation,blockTwo_mul,hF,blockTwo_one]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem negativePairConjugation_pairing (F J : A) (hFJ : star F*J*F=-J) :
    star (negativePairConjugation F)*blockTwo J 0 0 J*negativePairConjugation F=blockTwo J 0 0 (-J) := by
  simp [negativePairConjugation,blockTwo_star,blockTwo_mul,hFJ]

omit [StarRing A] [StarModule ℝ A] in
theorem cancelNegativePair_inverse (F u v : A) (hF : F*F=1) (huv : u*v=1) (hvu : v*u=1) (t : I) :
    cancelNegativePair F u v t*cancelNegativePairInv F u v t=1 ∧
      cancelNegativePairInv F u v t*cancelNegativePair F u v t=1 := by
  let K := negativePairConjugation F
  have hK : K*K=1 := negativePairConjugation_sq F hF
  have h := cancelPair_inverse u v huv hvu t
  change (K*cancelPair u v t*K)*(K*cancelPairInv u v t*K)=1 ∧
    (K*cancelPairInv u v t*K)*(K*cancelPair u v t*K)=1
  constructor
  · calc
      _ = K*(cancelPair u v t*(K*K)*cancelPairInv u v t)*K := by noncomm_ring
      _ = _ := by rw [hK,mul_one,h.1,mul_one,hK]
  · calc
      _ = K*(cancelPairInv u v t*(K*K)*cancelPair u v t)*K := by noncomm_ring
      _ = _ := by rw [hK,mul_one,h.2,mul_one,hK]

theorem cancelNegativePair_unitary (F u v J : A) (hF : F*F=1) (hFJ : star F*J*F=-J)
    (huJ : star u*J*u=J) (hvJ : star v*J*v=J) (t : I) :
    star (cancelNegativePair F u v t)*blockTwo J 0 0 (-J)*cancelNegativePair F u v t=blockTwo J 0 0 (-J) := by
  let K := negativePairConjugation F
  have hK : K*K=1 := negativePairConjugation_sq F hF
  have hJ := negativePairConjugation_pairing F J hFJ
  have hJ' : star K*blockTwo J 0 0 (-J)*K=blockTwo J 0 0 J := by
    rw [← hJ]
    change star K*(star K*blockTwo J 0 0 J*K)*K=_
    calc
      _ = star (K*K)*blockTwo J 0 0 J*(K*K) := by rw [star_mul]; noncomm_ring
      _ = _ := by rw [hK,star_one,one_mul,mul_one]
  change star (K*cancelPair u v t*K)*blockTwo J 0 0 (-J)*(K*cancelPair u v t*K)=_
  rw [star_mul,star_mul]
  calc
    _ = star K*(star (cancelPair u v t)*(star K*blockTwo J 0 0 (-J)*K)*cancelPair u v t)*K := by noncomm_ring
    _ = _ := by rw [hJ',cancelPair_unitary u v J huJ hvJ,hJ]

omit [StarRing A] [StarModule ℝ A] in
theorem cancelNegativePair_zero (F u v : A) (hF : F*F=1) (hvF : Commute F v) :
    cancelNegativePair F u v 0=blockTwo u 0 0 v := by
  simp only [cancelNegativePair,cancelPair_zero,negativePairConjugation,blockTwo_mul,mul_one,one_mul,
    mul_zero,zero_mul,add_zero,zero_add,hvF.eq,mul_assoc,hF]

omit [StarRing A] [StarModule ℝ A] in
theorem cancelNegativePair_one (F u v : A) (hF : F*F=1) (huv : u*v=1) :
    cancelNegativePair F u v 1=1 := by rw [cancelNegativePair,cancelPair_one u v huv,mul_one,negativePairConjugation_sq F hF]

end Rotation

end Novikov.BottIndex
