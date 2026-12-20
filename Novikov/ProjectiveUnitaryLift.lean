module

public import Novikov.ComplexProjectiveLine
public import Novikov.SimplexSupport
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

namespace Novikov

open scoped ComplexConjugate Matrix
open Set Convexity

variable {n : ℕ}

def projectiveOverlap (p q : ComplexProjectiveSpace n) : ℝ := (Matrix.trace (p.val*q.val)).re

theorem complexProjective_eq_vecMulVec (p : ComplexProjectiveSpace n) :
    ∃ v : Fin n → ℂ, p.val=Matrix.vecMulVec v (star v) ∧ star v ⬝ᵥ v=1 := by
  obtain ⟨v,hv⟩ := p.property
  refine ⟨v.val,?_,?_⟩
  · rw [←hv]
    rfl
  · have h (i : Fin n) : star (v.val i)*v.val i=(Complex.normSq (v.val i) : ℂ) := by
      rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self]
    change ∑ i, star (v.val i)*v.val i=1
    simp only [h]
    rw [←Complex.ofReal_sum,v.property,Complex.ofReal_one]

theorem projective_mul_self (p : ComplexProjectiveSpace n) : p.val*p.val=p.val := by
  obtain ⟨v,hv,hn⟩ := complexProjective_eq_vecMulVec p
  rw [hv,Matrix.vecMulVec_mul_vecMulVec,hn,one_smul]

theorem projective_star (p : ComplexProjectiveSpace n) : star p.val=p.val := by
  obtain ⟨v,hv,_⟩ := complexProjective_eq_vecMulVec p
  rw [hv,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_vecMulVec,star_star]

theorem projective_trace_sandwich (p q : ComplexProjectiveSpace n) :
    Matrix.trace (p.val*q.val)=(projectiveOverlap p q : ℂ) ∧
      p.val*q.val*p.val=(projectiveOverlap p q : ℂ) • p.val := by
  obtain ⟨v,hv,_⟩ := complexProjective_eq_vecMulVec p
  obtain ⟨w,hw,_⟩ := complexProjective_eq_vecMulVec q
  have ht : Matrix.trace (p.val*q.val)=(star v ⬝ᵥ w)*(star w ⬝ᵥ v) := by
    rw [hv,hw,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_smul,smul_eq_mul,
      dotProduct_comm v (star w)]
  have hc : conj (star v ⬝ᵥ w)=star w ⬝ᵥ v := by
    change star (star v ⬝ᵥ w)=_
    rw [←Matrix.star_dotProduct_star,star_star,dotProduct_comm]
  have hr : Matrix.trace (p.val*q.val)=(projectiveOverlap p q : ℂ) := by
    have h : Matrix.trace (p.val*q.val)=(Complex.normSq (star v ⬝ᵥ w) : ℂ) := by
      rw [ht,←hc,Complex.mul_conj]
    unfold projectiveOverlap
    rw [h,Complex.ofReal_re]
  refine ⟨hr,?_⟩
  rw [←hr,ht,hv,hw,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,smul_dotProduct,
    smul_eq_mul]
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem projectiveOverlap_self (p : ComplexProjectiveSpace n) : projectiveOverlap p p=1 := by
  obtain ⟨v,hv,hn⟩ := complexProjective_eq_vecMulVec p
  unfold projectiveOverlap
  rw [projective_mul_self,hv,Matrix.trace_vecMulVec,dotProduct_comm,hn,Complex.one_re]

theorem projectiveOverlap_continuous {X : Type*} [TopologicalSpace X] {p q : X → ComplexProjectiveSpace n}
    (hp : Continuous p) (hq : Continuous q) : Continuous (fun x => projectiveOverlap (p x) (q x)) :=
  Complex.continuous_re.comp (((continuous_subtype_val.comp hp).matrix_mul
    (continuous_subtype_val.comp hq)).matrix_trace)

section Rotation

variable (P Q : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)

def rotationDefect : Matrix (Fin n) (Fin n) ℂ := P+Q-P*Q-Q*P

def rotationCore : Matrix (Fin n) (Fin n) ℂ := 1-Q-P+(2:ℂ)•(Q*P)

def rotationCoreAdjoint : Matrix (Fin n) (Fin n) ℂ := 1-Q-P+(2:ℂ)•(P*Q)

variable {P Q c} (hP : P*P=P) (hQ : Q*Q=Q) (h₁ : P*Q*P=c•P) (h₂ : Q*P*Q=c•Q)

include hP h₁ in
theorem rotationDefect_mul_left : rotationDefect P Q*P=(1-c)•P := by
  unfold rotationDefect
  rw [sub_mul,sub_mul,add_mul,hP,h₁,mul_assoc Q P P,hP,sub_smul,one_smul]
  abel

include hP h₁ in
theorem rotationDefect_mul_right : P*rotationDefect P Q=(1-c)•P := by
  unfold rotationDefect
  rw [mul_sub,mul_sub,mul_add,←mul_assoc P P Q,←mul_assoc P Q P,hP,h₁,sub_smul,one_smul]
  abel

include hQ h₂ in
theorem rotationDefect_mul_left' : rotationDefect P Q*Q=(1-c)•Q := by
  unfold rotationDefect
  rw [sub_mul,sub_mul,add_mul,hQ,h₂,mul_assoc P Q Q,hQ,sub_smul,one_smul]
  abel

include hQ h₂ in
theorem rotationDefect_mul_right' : Q*rotationDefect P Q=(1-c)•Q := by
  unfold rotationDefect
  rw [mul_sub,mul_sub,mul_add,←mul_assoc Q P Q,←mul_assoc Q Q P,hQ,h₂,sub_smul,one_smul]
  abel

include hP hQ h₁ h₂ in
theorem rotationDefect_sq : rotationDefect P Q*rotationDefect P Q=(1-c)•rotationDefect P Q := by
  have h : rotationDefect P Q*rotationDefect P Q=rotationDefect P Q*P+rotationDefect P Q*Q-
      (rotationDefect P Q*P)*Q-(rotationDefect P Q*Q)*P := by
    conv_lhs => arg 2; unfold rotationDefect
    rw [mul_sub,mul_sub,mul_add,mul_assoc,mul_assoc]
  rw [h,rotationDefect_mul_left hP h₁,rotationDefect_mul_left' hQ h₂,smul_mul_assoc,smul_mul_assoc]
  unfold rotationDefect
  rw [smul_sub,smul_sub,smul_add]

include hP hQ h₁ in
theorem rotationCoreAdjoint_mul : rotationCoreAdjoint P Q*rotationCore P Q=1-rotationDefect P Q := by
  have e₁ : Q*(Q*P)=Q*P := by rw [←mul_assoc,hQ]
  have e₂ : P*(Q*P)=c•P := by rw [←mul_assoc,h₁]
  have e₃ : P*(Q*Q)=P*Q := by rw [hQ]
  have e₄ : (P*Q)*(Q*P)=c•P := by rw [mul_assoc,e₁,e₂]
  have e₅ : (P*Q)*Q=P*Q := by rw [mul_assoc,hQ]
  have e₆ : (P*Q)*P=c•P := h₁
  unfold rotationCoreAdjoint rotationCore rotationDefect
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
    e₁,e₂,e₄,e₅,e₆,hP,hQ]
  module

include hP in
theorem rotationCore_mul : rotationCore P Q*P=Q*P := by
  unfold rotationCore
  rw [add_mul,sub_mul,sub_mul,one_mul,hP,smul_mul_assoc,mul_assoc,hP]
  module

include hQ in
theorem mul_rotationCore : Q*rotationCore P Q=Q*P := by
  unfold rotationCore
  rw [mul_add,mul_sub,mul_sub,mul_one,hQ,mul_smul_comm,←mul_assoc,hQ]
  module

include hP hQ h₁ h₂ in
theorem rotationDefect_commute : rotationDefect P Q*rotationCore P Q=rotationCore P Q*rotationDefect P Q := by
  have l : rotationDefect P Q*rotationCore P Q=rotationDefect P Q-(1-c)•Q-(1-c)•P+
      (2:ℂ)•((1-c)•(Q*P)) := by
    unfold rotationCore
    rw [mul_add,mul_sub,mul_sub,mul_one,mul_smul_comm,←mul_assoc,rotationDefect_mul_left' hQ h₂,
      rotationDefect_mul_left hP h₁,smul_mul_assoc]
  have r : rotationCore P Q*rotationDefect P Q=rotationDefect P Q-(1-c)•Q-(1-c)•P+
      (2:ℂ)•((1-c)•(Q*P)) := by
    unfold rotationCore
    rw [add_mul,sub_mul,sub_mul,one_mul,smul_mul_assoc,mul_assoc,rotationDefect_mul_right hP h₁,
      rotationDefect_mul_right' hQ h₂,mul_smul_comm]
  rw [l,r]

end Rotation

def rotationCoefficient (c : ℝ) : ℝ := (Real.sqrt c*(1+Real.sqrt c))⁻¹

theorem rotationCoefficient_identity {c : ℝ} (hc : 0<c) :
    c*(2*rotationCoefficient c+rotationCoefficient c^2*(1-c))=1 := by
  have hr : 0<Real.sqrt c := Real.sqrt_pos.mpr hc
  have h : Real.sqrt c^2=c := Real.sq_sqrt hc.le
  have h₁ : (1 : ℝ)+Real.sqrt c≠0 := by positivity
  unfold rotationCoefficient
  generalize Real.sqrt c=r at *
  subst h
  field_simp
  ring

theorem rotationCoefficient_linear {c : ℝ} (hc : 0<c) :
    1+rotationCoefficient c*(1-c)=(Real.sqrt c)⁻¹ := by
  have hr : 0<Real.sqrt c := Real.sqrt_pos.mpr hc
  have h : Real.sqrt c^2=c := Real.sq_sqrt hc.le
  have h₁ : (1 : ℝ)+Real.sqrt c≠0 := by positivity
  unfold rotationCoefficient
  generalize Real.sqrt c=r at *
  subst h
  field_simp
  ring

def projectiveRotation (p q : ComplexProjectiveSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  (1+(rotationCoefficient (projectiveOverlap p q) : ℂ)•rotationDefect p.val q.val)*
    rotationCore p.val q.val

theorem projectiveRotation_spec (p q : ComplexProjectiveSpace n) (h : 0<projectiveOverlap p q) :
    projectiveRotation p q∈Matrix.unitaryGroup (Fin n) ℂ ∧
      projectiveRotation p q*p.val*star (projectiveRotation p q)=q.val := by
  let c : ℂ := (projectiveOverlap p q : ℂ)
  let α : ℂ := (rotationCoefficient (projectiveOverlap p q) : ℂ)
  have hP : p.val*p.val=p.val := projective_mul_self p
  have hQ : q.val*q.val=q.val := projective_mul_self q
  have h₁ : p.val*q.val*p.val=c•p.val := (projective_trace_sandwich p q).2
  have h₂ : q.val*p.val*q.val=c•q.val := by
    have hs : projectiveOverlap q p=projectiveOverlap p q := by
      unfold projectiveOverlap
      rw [Matrix.trace_mul_comm]
    have := (projective_trace_sandwich q p).2
    rwa [hs] at this
  let A := rotationDefect p.val q.val
  let z := rotationCore p.val q.val
  let g : Matrix (Fin n) (Fin n) ℂ := 1+α•A
  have hα : star α=α := Complex.conj_ofReal _
  have hA : star A=A := by
    dsimp only [A,rotationDefect]
    rw [star_sub,star_sub,star_add,star_mul,star_mul,projective_star,projective_star]
    abel
  have hz : star z=rotationCoreAdjoint p.val q.val := by
    dsimp only [z,rotationCore,rotationCoreAdjoint]
    rw [star_add,star_sub,star_sub,star_one,star_smul,star_mul,projective_star,projective_star]
    congr 2
    exact Complex.conj_ofNat 2
  have hg : star g=g := by
    dsimp only [g]
    rw [star_add,star_one,star_smul,hα,hA]
  have hAz : Commute A z := rotationDefect_commute hP hQ h₁ h₂
  have hgz : Commute g z := (Commute.one_left z).add_left (hAz.smul_left α)
  have hAq : Commute A q.val :=
    (rotationDefect_mul_left' hQ h₂).trans (rotationDefect_mul_right' hQ h₂).symm
  have hgq : Commute g q.val := (Commute.one_left q.val).add_left (hAq.smul_left α)
  have hg₂ : g*g=1+(2*α+α^2*(1-c))•A := by
    dsimp only [g]
    rw [add_mul,one_mul,mul_add,mul_one,smul_mul_smul_comm,rotationDefect_sq hP hQ h₁ h₂,smul_smul]
    module
  have hβ : c*(2*α+α^2*(1-c))=1 := by
    have := congrArg Complex.ofReal (rotationCoefficient_identity h)
    push_cast at this
    exact this
  have hinv : (1-A)*(g*g)=1 := by
    rw [hg₂,sub_mul,one_mul,mul_add,mul_one,mul_smul_comm,rotationDefect_sq hP hQ h₁ h₂,smul_smul]
    have e : (2*α+α^2*(1-c))*(1-c)=(2*α+α^2*(1-c))-1 := by
      linear_combination (-1 : ℂ)*hβ
    rw [e,sub_smul,one_smul]
    abel
  have hu : star (g*z)*(g*z)=1 := by
    rw [star_mul,hg,hz]
    have e : rotationCoreAdjoint p.val q.val*g*(g*z)=
        (rotationCoreAdjoint p.val q.val*z)*(g*g) := by
      rw [mul_assoc,←mul_assoc g g z,(hgz.mul_left hgz).eq,←mul_assoc]
    rw [e,rotationCoreAdjoint_mul hP hQ h₁]
    exact hinv
  have hmem : g*z∈Matrix.unitaryGroup (Fin n) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hu
  refine ⟨hmem,?_⟩
  change (g*z)*p.val*star (g*z)=q.val
  have he : (g*z)*p.val=q.val*(g*z) := by
    have e₁ : (g*z)*p.val=g*(q.val*p.val) := by
      rw [mul_assoc,rotationCore_mul hP]
    have e₂ : q.val*(g*z)=g*(q.val*p.val) := by
      rw [←mul_assoc,←hgq.eq,mul_assoc,mul_rotationCore hQ]
    rw [e₁,e₂]
  rw [he,mul_assoc,Matrix.mem_unitaryGroup_iff.mp hmem,mul_one]

theorem projectiveRotation_continuous {X : Type*} [TopologicalSpace X] {p q : X → ComplexProjectiveSpace n}
    (hp : Continuous p) (hq : Continuous q) (h : ∀ x, 0<projectiveOverlap (p x) (q x)) :
    Continuous (fun x => projectiveRotation (p x) (q x)) := by
  have hP : Continuous (fun x => (p x).val) := continuous_subtype_val.comp hp
  have hQ : Continuous (fun x => (q x).val) := continuous_subtype_val.comp hq
  have hr : Continuous (fun x => Real.sqrt (projectiveOverlap (p x) (q x))) :=
    (projectiveOverlap_continuous hp hq).sqrt
  have hα : Continuous (fun x => (rotationCoefficient (projectiveOverlap (p x) (q x)) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ((hr.mul (continuous_const.add hr)).inv₀ (fun x => ?_))
    have h₁ : 0<Real.sqrt (projectiveOverlap (p x) (q x)) := Real.sqrt_pos.mpr (h x)
    exact (mul_pos h₁ (add_pos one_pos h₁)).ne'
  have hA : Continuous (fun x => rotationDefect (p x).val (q x).val) :=
    ((hP.add hQ).sub (hP.matrix_mul hQ)).sub (hQ.matrix_mul hP)
  have hz : Continuous (fun x => rotationCore (p x).val (q x).val) :=
    ((continuous_const.sub hQ).sub hP).add ((hQ.matrix_mul hP).const_smul (2 : ℂ))
  exact (continuous_const.add (hα.smul hA)).matrix_mul hz

def projectiveRotationMap {X : Type*} [TopologicalSpace X] (p q : C(X,ComplexProjectiveSpace n))
    (h : ∀ x, 0<projectiveOverlap (p x) (q x)) : C(X,Matrix.unitaryGroup (Fin n) ℂ) :=
  ⟨fun x => ⟨projectiveRotation (p x) (q x),(projectiveRotation_spec _ _ (h x)).1⟩,
    (projectiveRotation_continuous p.continuous q.continuous h).subtype_mk _⟩

theorem exists_overlap_step {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Γ : C(unitInterval × X,ComplexProjectiveSpace n)) :
    ∃ N : ℕ, 0<N ∧ ∀ (x : X) (s t : unitInterval), |(s : ℝ)-t|≤1/(N : ℝ) →
      0<projectiveOverlap (Γ (s,x)) (Γ (t,x)) := by
  let K : Set (unitInterval × unitInterval × X) :=
    {z | projectiveOverlap (Γ (z.1,z.2.2)) (Γ (z.2.1,z.2.2))≤0}
  let d : unitInterval × unitInterval × X → ℝ := fun z => |(z.1 : ℝ)-z.2.1|
  have hd : Continuous d :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).abs
  have hK : IsCompact K := by
    refine IsClosed.isCompact (isClosed_le (projectiveOverlap_continuous ?_ ?_) continuous_const)
    · exact Γ.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    · exact Γ.continuous.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
  have hpos : ∃ δ : ℝ, 0<δ ∧ ∀ z∈K, δ≤d z := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1,one_pos,fun z hz => by rw [he] at hz; exact hz.elim⟩
    · obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hne hd.continuousOn
      refine ⟨d z₀,?_,fun z hz => isMinOn_iff.mp hmin z hz⟩
      refine abs_pos.mpr (sub_ne_zero.mpr (fun he => ?_))
      have h : z₀.1=z₀.2.1 := Subtype.ext he
      have hk : projectiveOverlap (Γ (z₀.1,z₀.2.2)) (Γ (z₀.2.1,z₀.2.2))≤0 := hz₀
      rw [←h,projectiveOverlap_self] at hk
      exact absurd hk (not_le.mpr one_pos)
  obtain ⟨δ,hδ,hmin⟩ := hpos
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N+1,Nat.succ_pos _,fun x s t hst => ?_⟩
  by_contra hcon
  have h := hmin (s,t,x) (not_lt.mp hcon)
  have hN' : 1/((N+1 : ℕ) : ℝ)<δ := by
    rw [Nat.cast_add,Nat.cast_one]
    exact hN
  exact absurd (h.trans hst) (not_le.mpr hN')

theorem exists_unitary_path_lift {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Γ : C(unitInterval × X,ComplexProjectiveSpace n)) (b₀ : C(X,Matrix.unitaryGroup (Fin n) ℂ))
    (p : ComplexProjectiveSpace n) (h₀ : ∀ x, (b₀ x).val*p.val*star (b₀ x).val=(Γ (0,x)).val) :
    ∃ b : C(X,Matrix.unitaryGroup (Fin n) ℂ), ∀ x, (b x).val*p.val*star (b x).val=(Γ (1,x)).val := by
  obtain ⟨N,hN,hstep⟩ := exists_overlap_step Γ
  let s (k : ℕ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ)/N)
  have hNr : (0 : ℝ)<N := Nat.cast_pos.mpr hN
  have hs₀ : s 0=0 := by
    apply Subtype.ext
    change max 0 (min 1 (((0 : ℕ) : ℝ)/N))=0
    rw [Nat.cast_zero,zero_div,min_eq_right zero_le_one,max_self]
  have hsN : s N=1 := by
    apply Subtype.ext
    change max 0 (min 1 ((N : ℝ)/N))=1
    rw [div_self hNr.ne',min_self,max_eq_right zero_le_one]
  have hsstep (k : ℕ) : |(s k : ℝ)-s (k+1)|≤1/(N : ℝ) := by
    have h := LipschitzWith.dist_le_mul (LipschitzWith.projIcc (zero_le_one' ℝ))
      ((k : ℝ)/N) (((k+1 : ℕ) : ℝ)/N)
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
    refine le_trans h (le_of_eq ?_)
    rw [Nat.cast_add,Nat.cast_one,add_div,sub_add_cancel_left,abs_neg,abs_of_nonneg (by positivity)]
  let γ (k : ℕ) : C(X,ComplexProjectiveSpace n) :=
    Γ.comp ⟨fun x => (s k,x),continuous_const.prodMk continuous_id⟩
  have hov (k : ℕ) (x : X) : 0<projectiveOverlap (γ k x) (γ (k+1) x) := hstep x _ _ (hsstep k)
  have hL (k : ℕ) : ∃ b : C(X,Matrix.unitaryGroup (Fin n) ℂ),
      ∀ x, (b x).val*p.val*star (b x).val=(γ k x).val := by
    induction k with
    | zero =>
      refine ⟨b₀,fun x => (h₀ x).trans ?_⟩
      change _=(Γ (s 0,x)).val
      rw [hs₀]
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨projectiveRotationMap (γ k) (γ (k+1)) (hov k)*b,fun x => ?_⟩
      let r := projectiveRotation (γ k x) (γ (k+1) x)
      change (r*(b x).val)*p.val*star (r*(b x).val)=_
      have e : (r*(b x).val)*p.val*star (r*(b x).val)=
          r*((b x).val*p.val*star (b x).val)*star r := by
        simp only [star_mul,mul_assoc]
      rw [e,hb]
      exact (projectiveRotation_spec _ _ (hov k x)).2
  obtain ⟨b,hb⟩ := hL N
  refine ⟨b,fun x => (hb x).trans ?_⟩
  change (Γ (s N,x)).val=_
  rw [hsN]

def projectiveBasisVector (l : Fin n) : UnitComplexVector n :=
  ⟨Pi.single l 1,by
    rw [Finset.sum_eq_single l (fun i _ h => by rw [Pi.single_eq_of_ne h,map_zero])
      (fun h => absurd (Finset.mem_univ l) h),Pi.single_eq_same,map_one]⟩

def projectiveBasisPoint (l : Fin n) : ComplexProjectiveSpace n :=
  complexProjectiveProjection n (projectiveBasisVector l)

theorem projectiveBasisPoint_val (l : Fin n) :
    (projectiveBasisPoint l).val=Matrix.vecMulVec (Pi.single l 1) (star (Pi.single l 1)) :=
  rfl

theorem projectiveOverlap_basis (l : Fin n) (q : ComplexProjectiveSpace n) :
    projectiveOverlap (projectiveBasisPoint l) q=(q.val l l).re := by
  have h : Matrix.trace ((projectiveBasisPoint l).val*q.val)=q.val l l := by
    rw [projectiveBasisPoint_val,Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,single_one_dotProduct]
    have hs : star (Pi.single l 1 : Fin n → ℂ)=Pi.single l 1 := by
      rw [←Pi.single_star,star_one]
    rw [hs,Matrix.single_one_vecMul]
    rfl
  unfold projectiveOverlap
  rw [h]

def permutationUnitary (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i k => if i=σ k then 1 else 0,by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp only [Matrix.star_apply,Matrix.of_apply,ite_true,star_one,one_mul,σ.injective.eq_iff]
    · intro i _ hi
      simp only [Matrix.star_apply,Matrix.of_apply,ite_eq_right hi,star_zero,zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h⟩

theorem permutationUnitary_single (σ : Equiv.Perm (Fin n)) (l : Fin n) :
    (permutationUnitary σ).val *ᵥ Pi.single l 1=Pi.single (σ l) 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  change (if i=σ l then (1 : ℂ) else 0)=_
  rw [Pi.single_apply]

theorem unitary_conjugate_vecMulVec (u : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    u*Matrix.vecMulVec v (star v)*star u=Matrix.vecMulVec (u *ᵥ v) (star (u *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,←Matrix.star_eq_conjTranspose]

theorem permutationUnitary_basis (σ : Equiv.Perm (Fin n)) (l : Fin n) :
    (permutationUnitary σ).val*(projectiveBasisPoint l).val*star (permutationUnitary σ).val=
      (projectiveBasisPoint (σ l)).val := by
  rw [projectiveBasisPoint_val,unitary_conjugate_vecMulVec,permutationUnitary_single,
    projectiveBasisPoint_val]

def projectiveChartFrame (l c : Fin n) :
    C(complexProjectiveChartDomain n c,Matrix.unitaryGroup (Fin n) ℂ) :=
  projectiveRotationMap (ContinuousMap.const _ (projectiveBasisPoint c))
      ⟨Subtype.val,continuous_subtype_val⟩ (fun p => by
    change 0<projectiveOverlap (projectiveBasisPoint c) p.val
    rw [projectiveOverlap_basis]
    exact p.property) *
    ContinuousMap.const _ (permutationUnitary (Equiv.swap l c))

theorem projectiveChartFrame_mulVec (l c : Fin n) (p : complexProjectiveChartDomain n c) :
    (projectiveChartFrame l c p).val *ᵥ Pi.single l 1=(complexProjectiveChartLift c p).val := by
  let e : Fin n → ℂ := Pi.single c 1
  let E := (projectiveBasisPoint c).val
  let Q := p.val.val
  have hov : projectiveOverlap (projectiveBasisPoint c) p.val=(Q c c).re := projectiveOverlap_basis c p.val
  have hr : 0<(Q c c).re := p.property
  change (projectiveRotation (projectiveBasisPoint c) p.val*
    (permutationUnitary (Equiv.swap l c)).val) *ᵥ Pi.single l 1=_
  rw [←Matrix.mulVec_mulVec,permutationUnitary_single,Equiv.swap_apply_left]
  have hEe : E *ᵥ e=e := by
    have h₁ : star e ⬝ᵥ e=1 := by
      have hs : star e=e := by
        dsimp only [e]
        rw [←Pi.single_star,star_one]
      rw [hs]
      dsimp only [e]
      rw [single_one_dotProduct,Pi.single_eq_same]
    change Matrix.vecMulVec e (star e) *ᵥ e=e
    rw [Matrix.vecMulVec_mulVec,h₁,MulOpposite.op_one,one_smul]
  have hz : rotationCore E Q *ᵥ e=Q *ᵥ e := by
    unfold rotationCore
    rw [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,hEe,
      Matrix.smul_mulVec,←Matrix.mulVec_mulVec,hEe]
    module
  have hQ : Q*Q=Q := projective_mul_self p.val
  have h₂ : Q*E*Q=(projectiveOverlap (projectiveBasisPoint c) p.val : ℂ)•Q := by
    have hs : projectiveOverlap p.val (projectiveBasisPoint c)=
        projectiveOverlap (projectiveBasisPoint c) p.val := by
      unfold projectiveOverlap
      rw [Matrix.trace_mul_comm]
    have := (projective_trace_sandwich p.val (projectiveBasisPoint c)).2
    rwa [hs] at this
  have hA : rotationDefect E Q*Q=(1-(projectiveOverlap (projectiveBasisPoint c) p.val : ℂ))•Q :=
    rotationDefect_mul_left' hQ h₂
  have hg : (1+(rotationCoefficient (projectiveOverlap (projectiveBasisPoint c) p.val) : ℂ)•
      rotationDefect E Q)*Q=((Real.sqrt (Q c c).re)⁻¹ : ℂ)•Q := by
    have hl := congrArg Complex.ofReal (rotationCoefficient_linear hr)
    push_cast at hl
    rw [add_mul,one_mul,smul_mul_assoc,hA,smul_smul,hov,←hl,add_smul,one_smul]
  change ((1+(rotationCoefficient (projectiveOverlap (projectiveBasisPoint c) p.val) : ℂ)•
    rotationDefect E Q)*rotationCore E Q) *ᵥ e=_
  rw [←Matrix.mulVec_mulVec,hz,Matrix.mulVec_mulVec,hg,Matrix.smul_mulVec]
  funext i
  change ((Real.sqrt (Q c c).re : ℂ))⁻¹*(Q *ᵥ e) i=Q i c/(Real.sqrt (Q c c).re : ℂ)
  rw [show Q *ᵥ e=Q.col c from Matrix.mulVec_single_one Q c,div_eq_inv_mul]
  rfl

theorem projectiveChartFrame_spec (l c : Fin n) (p : complexProjectiveChartDomain n c) :
    (projectiveChartFrame l c p).val*(projectiveBasisPoint l).val*star (projectiveChartFrame l c p).val=
      p.val.val := by
  rw [projectiveBasisPoint_val,unitary_conjugate_vecMulVec,projectiveChartFrame_mulVec]
  exact congrArg Subtype.val (complexProjectiveChartLift_section c p)

def simplexRadialPoint {k : ℕ} (t : unitInterval) (x : StdSimplex ℝ (Fin (k+1))) :
    StdSimplex ℝ (Fin (k+1)) where
  weights := Finsupp.equivFunOnFinite.symm
    (fun i => (1-(t : ℝ))*(Pi.single (0 : Fin (k+1)) (1 : ℝ) : Fin (k+1) → ℝ) i+(t : ℝ)*x.weights i)
  nonneg := by
    intro i
    change 0≤(1-(t : ℝ))*(Pi.single (0 : Fin (k+1)) (1 : ℝ) : Fin (k+1) → ℝ) i+(t : ℝ)*x.weights i
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) ?_)
      (mul_nonneg t.property.1 (x.nonneg i))
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hx : ∑ i, x.weights i=1 := (Finsupp.sum_fintype x.weights (fun _ r => r) (fun _ => rfl)).symm.trans x.total
    change ∑ i : Fin (k+1), ((1-(t : ℝ))*(Pi.single (0 : Fin (k+1)) (1 : ℝ) : Fin (k+1) → ℝ) i+
      (t : ℝ)*x.weights i)=1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx,Finset.sum_pi_single',
      ite_eq_left (Finset.mem_univ _)]
    ring

theorem simplexRadialPoint_continuous (k : ℕ) :
    Continuous (fun z : unitInterval × StdSimplex ℝ (Fin (k+1)) => simplexRadialPoint z.1 z.2) := by
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).continuous_iff.mpr ?_
  refine continuous_pi (fun i => ?_)
  have hx : Continuous (fun x : StdSimplex ℝ (Fin (k+1)) => x.weights i) :=
    (continuous_apply i).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).continuous
  change Continuous (fun z : unitInterval × StdSimplex ℝ (Fin (k+1)) =>
    (1-(z.1 : ℝ))*(Pi.single (0 : Fin (k+1)) (1 : ℝ) : Fin (k+1) → ℝ) i+(z.1 : ℝ)*z.2.weights i)
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
    ((continuous_subtype_val.comp continuous_fst).mul (hx.comp continuous_snd))

theorem exists_unitary_simplex_lift {k : ℕ} (l : Fin n)
    (T : C(StdSimplex ℝ (Fin (k+1)),ComplexProjectiveSpace n)) :
    ∃ b : C(StdSimplex ℝ (Fin (k+1)),Matrix.unitaryGroup (Fin n) ℂ),
      ∀ x, (b x).val*(projectiveBasisPoint l).val*star (b x).val=(T x).val := by
  let Γ : C(unitInterval × StdSimplex ℝ (Fin (k+1)),ComplexProjectiveSpace n) :=
    T.comp ⟨fun z => simplexRadialPoint z.1 z.2,simplexRadialPoint_continuous k⟩
  let v : StdSimplex ℝ (Fin (k+1)) := StdSimplex.single 0
  have h₀ (x : StdSimplex ℝ (Fin (k+1))) : simplexRadialPoint 0 x=v := by
    have hw : (simplexRadialPoint 0 x).weights=v.weights := by
      ext i
      change (1-(0 : ℝ))*(Pi.single (0 : Fin (k+1)) (1 : ℝ) : Fin (k+1) → ℝ) i+0*x.weights i=
        (Finsupp.single (0 : Fin (k+1)) (1 : ℝ)) i
      rw [sub_zero,one_mul,zero_mul,add_zero,Finsupp.single_eq_pi_single]
    exact StdSimplex.ext hw
  have h₁ (x : StdSimplex ℝ (Fin (k+1))) : simplexRadialPoint 1 x=x := by
    have hw : (simplexRadialPoint 1 x).weights=x.weights := by
      ext i
      change (1-(1 : ℝ))*(Pi.single (0 : Fin (k+1)) (1 : ℝ) : Fin (k+1) → ℝ) i+1*x.weights i=x.weights i
      rw [sub_self,zero_mul,zero_add,one_mul]
    exact StdSimplex.ext hw
  obtain ⟨c,hc⟩ := complexProjectiveChartDomain_cover n (T v)
  let q : complexProjectiveChartDomain n c := ⟨T v,hc⟩
  obtain ⟨b,hb⟩ := exists_unitary_path_lift Γ
    (ContinuousMap.const _ (projectiveChartFrame l c q)) (projectiveBasisPoint l) (fun x => by
      change _=(T (simplexRadialPoint 0 x)).val
      rw [h₀]
      exact projectiveChartFrame_spec l c q)
  refine ⟨b,fun x => (hb x).trans ?_⟩
  change (T (simplexRadialPoint 1 x)).val=_
  rw [h₁]

end Novikov
