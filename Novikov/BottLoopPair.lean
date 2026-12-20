module

public import Novikov.BottCancel

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.BottIndex

section Pair

variable {A : Type*} [NormedRing A] [StarRing A]

abbrev RelativePair (J : A) := {uv : A × A //
  uv.1*uv.2=1 ∧ uv.2*uv.1=1 ∧ star uv.1*J*uv.1=J}

namespace RelativePair

variable {J : A}

abbrev u (x : RelativePair J) : A := x.val.1
abbrev v (x : RelativePair J) : A := x.val.2

theorem uv (x : RelativePair J) : x.u*x.v=1 := x.property.1

theorem vu (x : RelativePair J) : x.v*x.u=1 := x.property.2.1

theorem unitary (x : RelativePair J) : star x.u*J*x.u=J := x.property.2.2

theorem ext_u {x y : RelativePair J} (h : x.u=y.u) : x=y := by
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · change x.v=y.v
    calc
      _ = x.v*(y.u*y.v) := by rw [y.uv,_root_.mul_one]
      _ = (x.v*x.u)*y.v := by rw [← h,mul_assoc]
      _ = _ := by rw [x.vu,one_mul]

theorem inverse_unitary (x : RelativePair J) : star x.v*J*x.v=J := by
  calc
    _ = star x.v*(star x.u*J*x.u)*x.v := by rw [x.unitary]
    _ = star (x.u*x.v)*J*(x.u*x.v) := by rw [star_mul]; noncomm_ring
    _ = _ := by rw [x.uv,star_one,one_mul,mul_one]

def one (J : A) : RelativePair J := ⟨(1,1),by simp⟩

def mul (x y : RelativePair J) : RelativePair J :=
  ⟨(x.u*y.u,y.v*x.v),by
    refine ⟨?_,?_,relative_unitary_mul x.unitary y.unitary⟩
    · change x.u*y.u*(y.v*x.v)=1
      rw [show x.u*y.u*(y.v*x.v)=x.u*(y.u*y.v)*x.v by noncomm_ring,y.uv,mul_one,x.uv]
    · change y.v*x.v*(x.u*y.u)=1
      rw [show y.v*x.v*(x.u*y.u)=y.v*(x.v*x.u)*y.u by noncomm_ring,x.vu,mul_one,y.vu]⟩

theorem mul_one (x : RelativePair J) : mul x (one J)=x := by
  apply Subtype.ext
  apply Prod.ext <;> simp [mul,one,u,v]

def inv (x : RelativePair J) : RelativePair J :=
  ⟨(x.v,x.u),x.vu,x.uv,x.inverse_unitary⟩

@[simp] theorem inv_inv (x : RelativePair J) : inv (inv x)=x := by
  apply Subtype.ext
  apply Prod.ext <;> rfl

@[simp] theorem inv_one : inv (one J)=one J := rfl

def negativePairing (J : A) : Matrix (Fin 2) (Fin 2) A := blockTwo J 0 0 (-J)

def double (x : RelativePair J) : RelativePair (negativePairing J) :=
  ⟨(blockTwo x.u 0 0 x.v,blockTwo x.v 0 0 x.u),by
    refine ⟨?_,?_,?_⟩
    · simp [blockTwo_mul,x.uv,x.vu,blockTwo_one]
    · simp [blockTwo_mul,x.uv,x.vu,blockTwo_one]
    · simp [negativePairing,blockTwo_star,blockTwo_mul,x.unitary,x.inverse_unitary,neg_mul,mul_neg]⟩

@[simp] theorem double_inv (x : RelativePair J) : double (inv x)=inv (double x) := rfl

theorem double_mul (x y : RelativePair J) (hu : Commute x.u y.u) (hv : Commute x.v y.v) :
    double (mul x y)=mul (double x) (double y) := by
  apply Subtype.ext
  apply Prod.ext
  · change blockTwo (x.u*y.u) 0 0 (y.v*x.v)=
      blockTwo x.u 0 0 x.v*blockTwo y.u 0 0 y.v
    simp [blockTwo_mul,hv.eq]
  · change blockTwo (y.v*x.v) 0 0 (x.u*y.u)=
      blockTwo y.v 0 0 y.u*blockTwo x.v 0 0 x.u
    simp [blockTwo_mul,hu.eq]

end RelativePair

end Pair

section Continuity

variable {X A : Type*} [TopologicalSpace X] [NormedRing A]

theorem continuous_blockTwo {a b c d : X → A}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => blockTwo (a x) (b x) (c x) (d x)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

namespace RelativePair

variable [StarRing A] {J : A}

theorem continuous_u : Continuous (u : RelativePair J → A) := continuous_subtype_val.fst

theorem continuous_v : Continuous (v : RelativePair J → A) := continuous_subtype_val.snd

theorem continuous_inv : Continuous (inv : RelativePair J → RelativePair J) :=
  (continuous_v.prodMk continuous_u).subtype_mk _

theorem continuous_mulLeft (x : RelativePair J) : Continuous (mul x : RelativePair J → RelativePair J) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.mul continuous_u).prodMk (continuous_v.mul continuous_const))

theorem continuous_double : Continuous (double : RelativePair J → RelativePair (negativePairing J)) := by
  apply Continuous.subtype_mk
  exact (continuous_blockTwo continuous_u continuous_const continuous_const continuous_v).prodMk
    (continuous_blockTwo continuous_v continuous_const continuous_const continuous_u)

end RelativePair

variable [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]

omit [StarRing A] [StarModule ℝ A] in
theorem continuous_pairRotation : Continuous (pairRotation (A:=A)) := by
  have hθ : Continuous (fun t : I => Real.pi*(t:ℝ)/2) := (continuous_const.mul continuous_subtype_val).div_const _
  have hc : Continuous (fun t : I => Real.cos (Real.pi*(t:ℝ)/2) • (1:A)) :=
    (Real.continuous_cos.comp hθ).smul continuous_const
  have hs : Continuous (fun t : I => Real.sin (Real.pi*(t:ℝ)/2) • (1:A)) :=
    (Real.continuous_sin.comp hθ).smul continuous_const
  exact continuous_blockTwo hc hs.neg hs hc

omit [StarRing A] [StarModule ℝ A] in
theorem continuous_pairRotationInv : Continuous (pairRotationInv (A:=A)) := by
  have hθ : Continuous (fun t : I => Real.pi*(t:ℝ)/2) := (continuous_const.mul continuous_subtype_val).div_const _
  have hc : Continuous (fun t : I => Real.cos (Real.pi*(t:ℝ)/2) • (1:A)) :=
    (Real.continuous_cos.comp hθ).smul continuous_const
  have hs : Continuous (fun t : I => Real.sin (Real.pi*(t:ℝ)/2) • (1:A)) :=
    (Real.continuous_sin.comp hθ).smul continuous_const
  exact continuous_blockTwo hc hs hs.neg hc

omit [StarRing A] [StarModule ℝ A] in
theorem continuous_cancelPair (u v : A) : Continuous (cancelPair u v) := by
  unfold cancelPair
  exact (((continuous_const : Continuous (fun _ : I => blockTwo u 0 0 1)).mul continuous_pairRotation).mul
    (continuous_const : Continuous (fun _ : I => blockTwo (1:A) 0 0 v))).mul continuous_pairRotationInv

omit [StarRing A] [StarModule ℝ A] in
theorem continuous_cancelPairInv (u v : A) : Continuous (cancelPairInv u v) := by
  unfold cancelPairInv
  exact ((continuous_pairRotation.mul (continuous_const : Continuous (fun _ : I => blockTwo (1:A) 0 0 u))).mul
    continuous_pairRotationInv).mul (continuous_const : Continuous (fun _ : I => blockTwo v 0 0 1))

omit [StarRing A] [StarModule ℝ A] in
theorem continuous_cancelNegativePair (F u v : A) : Continuous (cancelNegativePair F u v) :=
  (continuous_const.mul (continuous_cancelPair u v)).mul continuous_const

omit [StarRing A] [StarModule ℝ A] in
theorem continuous_cancelNegativePairInv (F u v : A) : Continuous (cancelNegativePairInv F u v) :=
  (continuous_const.mul (continuous_cancelPairInv u v)).mul continuous_const

namespace RelativePair

variable {J : A}

def cancelPath (x : RelativePair J) (F : A) (hF : F*F=1) (hFJ : star F*J*F=-J)
    (huF : Commute F x.u) (hvF : Commute F x.v) :
    Path (double x) (one (negativePairing J)) where
  toFun t := ⟨(cancelNegativePair F x.u x.v t,cancelNegativePairInv F x.u x.v t),
    (cancelNegativePair_inverse F x.u x.v hF x.uv x.vu t).1,
    (cancelNegativePair_inverse F x.u x.v hF x.uv x.vu t).2,
    cancelNegativePair_unitary F x.u x.v J hF hFJ x.unitary x.inverse_unitary t⟩
  continuous_toFun := ((continuous_cancelNegativePair F x.u x.v).prodMk
    (continuous_cancelNegativePairInv F x.u x.v)).subtype_mk _
  source' := by
    apply Subtype.ext
    apply Prod.ext
    · exact cancelNegativePair_zero F x.u x.v hF hvF
    · change cancelNegativePairInv F x.u x.v 0=blockTwo x.v 0 0 x.u
      simp only [cancelNegativePairInv,cancelPairInv,pairRotation_zero,pairRotationInv_zero,
        one_mul,negativePairConjugation,blockTwo_mul,mul_zero,zero_mul,add_zero,zero_add,mul_assoc]
      rw [_root_.mul_one,← mul_assoc,huF.eq,mul_assoc,hF,_root_.mul_one]
  target' := by
    apply Subtype.ext
    apply Prod.ext
    · exact cancelNegativePair_one F x.u x.v hF x.uv
    · change cancelNegativePairInv F x.u x.v 1=1
      have h := cancelNegativePair_inverse F x.u x.v hF x.uv x.vu 1
      rw [cancelNegativePair_one F x.u x.v hF x.uv,one_mul] at h
      exact h.1

def double_null_of_hyperbolic_stable_path (x y z : RelativePair J)
    (huy : Commute x.u y.u) (hvy : Commute x.v y.v)
    (F : A) (hF : F*F=1) (hFJ : star F*J*F=-J) (hyu : Commute F y.u) (hyv : Commute F y.v)
    (G : A) (hG : G*G=1) (hGJ : star G*J*G=-J) (hzu : Commute G z.u) (hzv : Commute G z.v)
    (h : Path (mul x y) z) : Path (double x) (one (negativePairing J)) := by
  let hy := (cancelPath y F hF hFJ hyu hyv).map (continuous_mulLeft (double x))
  let h' := h.map continuous_double
  let hz := cancelPath z G hG hGJ hzu hzv
  let hy' : Path (double (mul x y)) (double x) :=
    { toFun := hy
      continuous_toFun := hy.continuous
      source' := hy.source.trans (double_mul x y huy hvy).symm
      target' := hy.target.trans (mul_one (double x)) }
  exact hy'.symm.trans (h'.trans hz)

end RelativePair

end Continuity

end Novikov.BottIndex
