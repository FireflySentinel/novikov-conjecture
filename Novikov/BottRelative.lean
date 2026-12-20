module

public import Novikov.BottExchange

@[expose] public section

noncomputable section

open scoped Classical Matrix unitInterval
open Matrix

namespace Novikov.BottIndex

section Rotation

variable {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D] [StarModule ℂ D]

def rotateInvolution (S : D) (t : I) : D :=
  (Real.cos (Real.pi*(t:ℝ)/2):ℂ) • (1:D) +
    ((Real.sin (Real.pi*(t:ℝ)/2):ℂ)*Complex.I) • S

def rotateInvolutionInv (S : D) (t : I) : D :=
  (Real.cos (Real.pi*(t:ℝ)/2):ℂ) • (1:D) -
    ((Real.sin (Real.pi*(t:ℝ)/2):ℂ)*Complex.I) • S

omit [StarRing D] [StarModule ℂ D] in
theorem rotateInvolution_inverse {S : D} (hS : S*S=1) (t : I) :
    rotateInvolution S t*rotateInvolutionInv S t=1 ∧
      rotateInvolutionInv S t*rotateInvolution S t=1 := by
  let θ := Real.pi*(t:ℝ)/2
  let c : ℂ := Real.cos θ
  let d : ℂ := (Real.sin θ:ℂ)*Complex.I
  have hcd : c*c-d*d=1 := by
    change (Real.cos θ:ℂ)*(Real.cos θ:ℂ)-((Real.sin θ:ℂ)*Complex.I)*((Real.sin θ:ℂ)*Complex.I)=1
    rw [show ((Real.sin θ:ℂ)*Complex.I)*((Real.sin θ:ℂ)*Complex.I)=
        ((Real.sin θ:ℂ)*(Real.sin θ:ℂ))*(Complex.I*Complex.I) by ring,Complex.I_mul_I,mul_neg_one,sub_neg_eq_add]
    exact_mod_cast (show Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1 by
      nlinarith [Real.sin_sq_add_cos_sq θ])
  have h₁ : (c • (1:D)+d • S)*(c • (1:D)-d • S)=((c*c-d*d):ℂ) • (1:D) := by
    simp only [add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_add,smul_smul,hS,sub_smul]
    rw [mul_comm d c]
    abel
  have h₂ : (c • (1:D)-d • S)*(c • (1:D)+d • S)=((c*c-d*d):ℂ) • (1:D) := by
    simp only [sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,smul_smul,hS,sub_smul]
    rw [mul_comm d c]
    abel
  change (c • (1:D)+d • S)*(c • (1:D)-d • S)=1 ∧
    (c • (1:D)-d • S)*(c • (1:D)+d • S)=1
  rw [h₁,h₂,hcd,one_smul]
  exact ⟨rfl,rfl⟩

theorem rotateInvolution_adjoint {S J : D} (hSJ : star S*J=J*S) (t : I) :
    star (rotateInvolution S t)*J=J*rotateInvolutionInv S t := by
  let θ := Real.pi*(t:ℝ)/2
  let c : ℂ := Real.cos θ
  let d : ℂ := (Real.sin θ:ℂ)*Complex.I
  have hc : star c=c := Complex.conj_ofReal _
  have hd : star d=-d := by
    change star ((Real.sin θ:ℂ)*Complex.I)=-((Real.sin θ:ℂ)*Complex.I)
    rw [star_mul,show star Complex.I=-Complex.I from Complex.conj_I,
      show star (Real.sin θ:ℂ)=(Real.sin θ:ℂ) from Complex.conj_ofReal _,neg_mul,mul_comm]
  change star (c • (1:D)+d • S)*J=J*(c • (1:D)-d • S)
  rw [star_add,star_smul,star_smul,star_one,hc,hd,add_mul,smul_mul_assoc,smul_mul_assoc,hSJ,
    mul_sub,mul_smul_comm,mul_smul_comm,one_mul,mul_one,neg_smul,sub_eq_add_neg]

omit [StarRing D] [StarModule ℂ D] in
@[simp] theorem rotateInvolution_zero (S : D) : rotateInvolution S 0=1 := by simp [rotateInvolution]

omit [StarRing D] [StarModule ℂ D] in
@[simp] theorem rotateInvolutionInv_zero (S : D) : rotateInvolutionInv S 0=1 := by simp [rotateInvolutionInv]

omit [StarRing D] [StarModule ℂ D] in
@[simp] theorem rotateInvolution_one (S : D) : rotateInvolution S 1=Complex.I • S := by
  simp [rotateInvolution,Real.cos_pi_div_two,Real.sin_pi_div_two]

omit [StarRing D] [StarModule ℂ D] in
@[simp] theorem rotateInvolutionInv_one (S : D) : rotateInvolutionInv S 1=-(Complex.I • S) := by
  simp [rotateInvolutionInv,Real.cos_pi_div_two,Real.sin_pi_div_two]

end Rotation

section Relative

variable {X D : Type*} [TopologicalSpace X] [NormedRing D] [NormedAlgebra ℂ D]
    [StarRing D] [StarModule ℂ D]

def relativeRotation (S : C(X,D)) (x₀ : X) (w : I × X) : D :=
  rotateInvolutionInv (S x₀) w.1*rotateInvolution (S w.2) w.1

def relativeRotationInv (S : C(X,D)) (x₀ : X) (w : I × X) : D :=
  rotateInvolutionInv (S w.2) w.1*rotateInvolution (S x₀) w.1

omit [StarRing D] [StarModule ℂ D] in
theorem continuous_rotateInvolution (S : C(X,D)) :
    Continuous (fun w : I × X => rotateInvolution (S w.2) w.1) := by
  have hθ : Continuous (fun w : I × X => Real.pi*(w.1:ℝ)/2) :=
    (continuous_const.mul continuous_fst.subtype_val).div_const _
  exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)).smul continuous_const).add
    (((Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).mul continuous_const).smul
      (S.continuous.comp continuous_snd))

omit [StarRing D] [StarModule ℂ D] in
omit [StarRing D] [StarModule ℂ D] in
theorem continuous_rotateInvolutionInv (S : C(X,D)) :
    Continuous (fun w : I × X => rotateInvolutionInv (S w.2) w.1) := by
  have hθ : Continuous (fun w : I × X => Real.pi*(w.1:ℝ)/2) :=
    (continuous_const.mul continuous_fst.subtype_val).div_const _
  exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)).smul continuous_const).sub
    (((Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).mul continuous_const).smul
      (S.continuous.comp continuous_snd))

omit [StarRing D] [StarModule ℂ D] in
theorem continuous_relativeRotation (S : C(X,D)) (x₀ : X) : Continuous (relativeRotation S x₀) :=
  ((continuous_rotateInvolutionInv S).comp (continuous_fst.prodMk continuous_const)).mul
    (continuous_rotateInvolution S)

omit [StarRing D] [StarModule ℂ D] in
theorem continuous_relativeRotationInv (S : C(X,D)) (x₀ : X) :
    Continuous (relativeRotationInv S x₀) :=
  (continuous_rotateInvolutionInv S).mul
    ((continuous_rotateInvolution S).comp (continuous_fst.prodMk continuous_const))

omit [StarRing D] [StarModule ℂ D] in
theorem relativeRotation_inverse (S : C(X,D)) (hS : ∀ x,S x*S x=1)
    (x₀ : X) (w : I × X) :
    relativeRotation S x₀ w*relativeRotationInv S x₀ w=1 ∧
      relativeRotationInv S x₀ w*relativeRotation S x₀ w=1 := by
  have h₁ := rotateInvolution_inverse (hS w.2) w.1
  have h₂ := rotateInvolution_inverse (hS x₀) w.1
  unfold relativeRotation relativeRotationInv
  constructor
  · calc
      _ = rotateInvolutionInv (S x₀) w.1*(rotateInvolution (S w.2) w.1*rotateInvolutionInv (S w.2) w.1)*
        rotateInvolution (S x₀) w.1 := by noncomm_ring
      _ = _ := by rw [h₁.1,mul_one,h₂.2]
  · calc
      _ = rotateInvolutionInv (S w.2) w.1*(rotateInvolution (S x₀) w.1*rotateInvolutionInv (S x₀) w.1)*
        rotateInvolution (S w.2) w.1 := by noncomm_ring
      _ = _ := by rw [h₂.1,mul_one,h₁.2]

theorem relativeRotation_unitary (S : C(X,D)) (J : D) (hS : ∀ x,S x*S x=1)
    (hSJ : ∀ x,star (S x)*J=J*S x) (x₀ : X) (w : I × X) :
    star (relativeRotation S x₀ w)*J=J*relativeRotationInv S x₀ w := by
  have h₁ := rotateInvolution_adjoint (hSJ w.2) w.1
  have h₂ := rotateInvolution_adjoint (hSJ x₀) w.1
  have h₂' : star (rotateInvolutionInv (S x₀) w.1)*J=J*rotateInvolution (S x₀) w.1 := by
    have hi := rotateInvolution_inverse (hS x₀) w.1
    calc
      _ = star (rotateInvolutionInv (S x₀) w.1)*J*
          (rotateInvolutionInv (S x₀) w.1*rotateInvolution (S x₀) w.1) := by rw [hi.2,mul_one]
      _ = star (rotateInvolutionInv (S x₀) w.1)*
          (J*rotateInvolutionInv (S x₀) w.1)*rotateInvolution (S x₀) w.1 := by noncomm_ring
      _ = star (rotateInvolutionInv (S x₀) w.1)*
          (star (rotateInvolution (S x₀) w.1)*J)*rotateInvolution (S x₀) w.1 := by rw [h₂]
      _ = star (rotateInvolution (S x₀) w.1*rotateInvolutionInv (S x₀) w.1)*J*
          rotateInvolution (S x₀) w.1 := by rw [star_mul]; noncomm_ring
      _ = _ := by rw [hi.1,star_one,one_mul]
  unfold relativeRotation relativeRotationInv
  rw [star_mul,mul_assoc,h₂',← mul_assoc,h₁,mul_assoc]

def relativeConjugation (S P : C(X,D)) (x₀ : X) : C(I × X,D) :=
  ⟨fun w => relativeRotation S x₀ w*P w.2*relativeRotationInv S x₀ w,
    ((continuous_relativeRotation S x₀).mul (P.continuous.comp continuous_snd)).mul
      (continuous_relativeRotationInv S x₀)⟩

omit [StarRing D] [StarModule ℂ D] in
theorem relativeConjugation_idem (S P : C(X,D)) (x₀ : X)
    (hS : ∀ x,S x*S x=1) (hP : ∀ x,P x*P x=P x) (w : I × X) :
    relativeConjugation S P x₀ w*relativeConjugation S P x₀ w=relativeConjugation S P x₀ w := by
  change (relativeRotation S x₀ w*P w.2*relativeRotationInv S x₀ w)*
    (relativeRotation S x₀ w*P w.2*relativeRotationInv S x₀ w)=_
  rw [show (relativeRotation S x₀ w*P w.2*relativeRotationInv S x₀ w)*
    (relativeRotation S x₀ w*P w.2*relativeRotationInv S x₀ w)=
    relativeRotation S x₀ w*P w.2*(relativeRotationInv S x₀ w*relativeRotation S x₀ w)*
      P w.2*relativeRotationInv S x₀ w by noncomm_ring]
  rw [(relativeRotation_inverse S hS x₀ w).2,mul_one,mul_assoc (relativeRotation S x₀ w),hP]
  rfl

theorem relativeConjugation_orthogonal (S P : C(X,D)) (x₀ : X) (J : D)
    (hS : ∀ x,S x*S x=1) (hSJ : ∀ x,star (S x)*J=J*S x)
    (hPJ : ∀ x,star (P x)*J=J*P x) (w : I × X) :
    star (relativeConjugation S P x₀ w)*J=J*relativeConjugation S P x₀ w := by
  let U := relativeRotation S x₀ w
  let V := relativeRotationInv S x₀ w
  have hUV := relativeRotation_inverse S hS x₀ w
  have hUJ := relativeRotation_unitary S J hS hSJ x₀ w
  have hVJ : star V*J=J*U := by
    calc
      _ = star V*J*(V*U) := by rw [hUV.2,mul_one]
      _ = star V*(J*V)*U := by noncomm_ring
      _ = star V*(star U*J)*U := by rw [← hUJ]
      _ = star (U*V)*J*U := by rw [star_mul]; noncomm_ring
      _ = _ := by rw [hUV.1,star_one,one_mul]
  change star (U*P w.2*V)*J=J*(U*P w.2*V)
  rw [star_mul,star_mul]
  calc
    _ = star V*star (P w.2)*(star U*J) := by noncomm_ring
    _ = star V*(star (P w.2)*J)*V := by rw [hUJ]; noncomm_ring
    _ = (star V*J)*P w.2*V := by rw [hPJ]; noncomm_ring
    _ = _ := by rw [hVJ]; noncomm_ring

omit [StarRing D] [StarModule ℂ D] in
@[simp] theorem relativeConjugation_zero (S P : C(X,D)) (x₀ x : X) :
    relativeConjugation S P x₀ (0,x)=P x := by
  change relativeRotation S x₀ (0,x)*P x*relativeRotationInv S x₀ (0,x)=_
  simp [relativeRotation,relativeRotationInv]

omit [StarRing D] [StarModule ℂ D] in
theorem relativeConjugation_base (S P : C(X,D)) (x₀ : X) (t : I)
    (hS : S x₀*S x₀=1) : relativeConjugation S P x₀ (t,x₀)=P x₀ := by
  have h := rotateInvolution_inverse hS t
  change relativeRotation S x₀ (t,x₀)*P x₀*relativeRotationInv S x₀ (t,x₀)=_
  simp [relativeRotation,relativeRotationInv,h.2]

omit [StarRing D] [StarModule ℂ D] in
theorem relativeConjugation_one (S P : C(X,D)) (x₀ x : X) :
    relativeConjugation S P x₀ (1,x)=S x₀*S x*P x*S x*S x₀ := by
  change relativeRotation S x₀ (1,x)*P x*relativeRotationInv S x₀ (1,x)=_
  simp only [relativeRotation,relativeRotationInv,rotateInvolution_one,rotateInvolutionInv_one,
    neg_mul,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_smul,one_smul,neg_neg]
  noncomm_ring
  simp [smul_smul,Complex.I_mul_I]

end Relative

end Novikov.BottIndex
