module

public import Novikov.BottSquare

@[expose] public section

noncomputable section

open scoped Classical unitInterval
open Matrix

namespace Novikov.BottIndex

def squarePhase (t : I) : ℝ := Cut.ramp ((squareX t+1)/2)

theorem squarePhase_continuous : Continuous squarePhase :=
  Cut.continuous_ramp.comp ((squareX_continuous.add continuous_const).div_const _)

@[simp] theorem squarePhase_zero : squarePhase 0=0 := by
  unfold squarePhase
  rw [squareX_zero,Cut.ramp_eq_zero (by norm_num)]

@[simp] theorem squarePhase_one : squarePhase 1=1 := by
  unfold squarePhase
  rw [squareX_one,Cut.ramp_eq_one (by norm_num)]

def interpolatePhase (s t : I) : ℝ :=
  (1-(s:ℝ))*(t:ℝ)+(s:ℝ)*squarePhase t

theorem interpolatePhase_continuous : Continuous (fun st : I × I => interpolatePhase st.1 st.2) :=
  ((continuous_const.sub continuous_fst.subtype_val).mul continuous_snd.subtype_val).add
    (continuous_fst.subtype_val.mul (squarePhase_continuous.comp continuous_snd))

@[simp] theorem interpolatePhase_zero_left (t : I) : interpolatePhase 0 t=(t:ℝ) := by
  simp [interpolatePhase]

@[simp] theorem interpolatePhase_one_left (t : I) : interpolatePhase 1 t=squarePhase t := by
  simp [interpolatePhase]

@[simp] theorem interpolatePhase_zero_right (s : I) : interpolatePhase s 0=0 := by
  simp [interpolatePhase]

@[simp] theorem interpolatePhase_one_right (s : I) : interpolatePhase s 1=1 := by
  simp [interpolatePhase]

def phaseUnit (s t : I) : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I*(interpolatePhase s t:ℂ))

theorem phaseUnit_continuous : Continuous (fun st : I × I => phaseUnit st.1 st.2) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp interpolatePhase_continuous))

@[simp] theorem phaseUnit_zero_right (s : I) : phaseUnit s 0=1 := by
  simp [phaseUnit]

@[simp] theorem phaseUnit_one_right (s : I) : phaseUnit s 1=1 := by
  simp [phaseUnit,Complex.exp_two_pi_mul_I]

theorem phaseUnit_norm (s t : I) : ‖phaseUnit s t‖=1 := by
  simp [phaseUnit,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem phaseUnit_unitary (s t : I) :
    phaseUnit s t*star (phaseUnit s t)=1 ∧ star (phaseUnit s t)*phaseUnit s t=1 := by
  have h := Complex.mul_conj' (phaseUnit s t)
  rw [phaseUnit_norm] at h
  have he : phaseUnit s t*star (phaseUnit s t)=1 := by simpa using h
  exact ⟨he,by rw [mul_comm,he]⟩

theorem phaseUnit_one_left (t : I) : phaseUnit 1 t=Cut.loop (squareX t) := by
  unfold phaseUnit
  rw [interpolatePhase_one_left]
  unfold squarePhase Cut.loop
  congr 1
  push_cast
  ring

section PhaseMonomial

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A]

def phaseProjectionLoop (p : A) : C(I × I,A) :=
  ⟨fun st => 1-p+phaseUnit st.1 st.2 • p,continuous_const.add (phaseUnit_continuous.smul continuous_const)⟩

omit [CompleteSpace A] [StarRing A] [StarModule ℂ A] in
theorem phaseProjectionLoop_closed (p : A) (s : I) :
    phaseProjectionLoop p (s,0)=phaseProjectionLoop p (s,1) := by
  change 1-p+phaseUnit s 0 • p=1-p+phaseUnit s 1 • p
  rw [phaseUnit_zero_right,phaseUnit_one_right]

omit [StarRing A] [StarModule ℂ A] in
theorem phaseProjectionLoop_zero (p : A) :
    closedLoopFamily (phaseProjectionLoop p) (phaseProjectionLoop_closed p) 0 =
      evalLaurent (monomial p 1) := by
  ext t
  obtain ⟨s,rfl⟩ := loopCircle_surjective t
  rw [closedLoopFamily_apply,evalLaurent_monomial_interval]
  change 1-p+phaseUnit 0 s • p=_
  rw [phaseUnit,interpolatePhase_zero_left]
  simp

omit [CompleteSpace A] [StarRing A] [StarModule ℂ A] in
theorem phaseProjectionLoop_one (p : A) (t : I) :
    closedLoopFamily (phaseProjectionLoop p) (phaseProjectionLoop_closed p) 1 ((t:ℝ):LoopCircle)=
      1-p+Cut.loop (squareX t) • p := by
  rw [closedLoopFamily_apply]
  change 1-p+phaseUnit 1 t • p=_
  rw [phaseUnit_one_left]

omit [CompleteSpace A] in
theorem phaseProjectionLoop_unitary (p J : A) (_hJ : star J=J) (hJJ : J*J=1)
    (hp : p*p=p) (hpJ : star p*J=J*p) (s t : I) :
    (J*star (phaseProjectionLoop p (s,t))*J)*phaseProjectionLoop p (s,t)=1 ∧
      phaseProjectionLoop p (s,t)*(J*star (phaseProjectionLoop p (s,t))*J)=1 := by
  let z := phaseUnit s t
  have hq : (1-p)*(1-p)=1-p := by simp [mul_sub,sub_mul,hp]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hsharp : J*star p*J=p := by rw [mul_assoc,hpJ,← mul_assoc,hJJ,one_mul]
  have hsharpq : J*star (1-p)*J=1-p := by
    rw [star_sub,star_one,mul_sub,sub_mul,mul_one,hJJ,hsharp]
  have hs : J*star (1-p+z • p)*J=1-p+star z • p := by
    rw [star_add,star_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hsharp,hsharpq]
  change (J*star (1-p+z • p)*J)*(1-p+z • p)=1 ∧
    (1-p+z • p)*(J*star (1-p+z • p)*J)=1
  rw [hs]
  have hz := phaseUnit_unitary s t
  change z*star z=1 ∧ star z*z=1 at hz
  constructor <;> rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    hq,hqp,hpq,hp]
  · rw [hz.2]; simp
  · rw [hz.1]; simp

end PhaseMonomial

end Novikov.BottIndex
