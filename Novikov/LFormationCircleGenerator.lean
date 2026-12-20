module

public import Novikov.LFormationCircleCorner

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open Matrix

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A]

local notation "M" => Matrix (Fin 2) (Fin 2) A
local notation "D" => C(LoopCircle,A)
local notation "E" => C(LoopCircle,M)

local instance matrixGeneratorNormTopology : TopologicalSpace M :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing M)))))

local instance matrixGeneratorContinuousStar : ContinuousStar M := by
  constructor
  apply continuous_matrix
  intro i j
  exact continuous_star.comp (continuous_id.matrix_elem j i)

variable (p : D) (J : A) (hp : p*p=p)
  (hJ : star J=J) (hJJ : J*J=1) (hpJ : ∀ t,star (p t)*J=J*p t)

def circleReference (p : D) : D := ContinuousMap.const LoopCircle (p 0)

def circleComplementReference (p : D) : D := ContinuousMap.const LoopCircle (1-p 0)

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem circleReference_idem (p : D) (hp : p*p=p) : circleReference p*circleReference p=circleReference p :=
  ContinuousMap.ext fun _=>CircleProjectionTransport.reference_idem hp

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem circleComplementReference_idem (p : D) (hp : p*p=p) : circleComplementReference p*circleComplementReference p=circleComplementReference p := by
  apply ContinuousMap.ext
  intro t
  change (1-p 0)*(1-p 0)=1-p 0
  simp [mul_sub,sub_mul,CircleProjectionTransport.reference_idem hp]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [ContinuousStar A] in
theorem circleComplementReference_orthogonal (p : D) (J : A) (hpJ : ∀ t,star (p t)*J=J*p t) (t : LoopCircle) :
    star (circleComplementReference p t)*J=J*circleComplementReference p t := by
  change star (1-p 0)*J=J*(1-p 0)
  rw [star_sub,star_one,sub_mul,one_mul,hpJ 0,mul_sub,mul_one]

def circleProjectionWittDifference (p : D) (J : A) (hp : p*p=p)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : ∀ t,star (p t)*J=J*p t) : Witt D :=
  Witt.ofData (circleProjectionForm p J hp hJ hJJ hpJ)-
    Witt.ofData (circleProjectionForm (circleReference p) J (circleReference_idem p hp) hJ hJJ (fun _=>hpJ 0))

set_option backward.isDefEq.respectTransparency false in
omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem circleStabilizedConj_classSum (p : D) (J : A) (hp : p*p=p)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : ∀ t,star (p t)*J=J*p t) :
    Witt.ofData (circleProjectionForm (circleStabilizedConj p) (circleClutchPairing J)
      (circleStabilizedConj_idem hp) (by simp [blockTwo_star,hJ])
      (by simp [blockTwo_mul,blockTwo_one,hJJ]) (circleStabilizedConj_orthogonal hpJ)) =
    circleCornerWittMap 0 (Witt.ofData (circleProjectionForm p J hp hJ hJJ hpJ))+
      circleCornerWittMap 1
        (Witt.ofData (circleProjectionForm (circleComplementReference p) J
          (circleComplementReference_idem p hp) hJ hJJ (circleComplementReference_orthogonal p J hpJ))) := by
  let q := circleComplementReference p
  let P := circleCornerStar 0 p
  let Q := circleCornerStar 1 q
  let K : E := circleCornerPairingConstant J
  let S : E := ContinuousMap.const LoopCircle (swapComplement (p 0))
  have hP : P*P=P := circleCornerProjection_idem p hp 0
  have hQ : Q*Q=Q := circleCornerProjection_idem q (circleComplementReference_idem p hp) 1
  have hPQ : P*Q=0 := by
    apply ContinuousMap.ext
    intro t
    change circleCornerStar 0 p t*circleCornerStar 1 q t=0
    rw [circleCornerStar_zero_apply,circleCornerStar_one_apply]
    rw [blockTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo]
  have hQP : Q*P=0 := by
    apply ContinuousMap.ext
    intro t
    change circleCornerStar 1 q t*circleCornerStar 0 p t=0
    rw [circleCornerStar_zero_apply,circleCornerStar_one_apply]
    rw [blockTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo]
  have hK : star K=K := by
    apply ContinuousMap.ext
    intro t
    change star (circleClutchPairing J)=circleClutchPairing J
    simp [blockTwo_star,hJ]
  have hKK : K*K=1 := by
    apply ContinuousMap.ext
    intro t
    change circleClutchPairing J*circleClutchPairing J=1
    simp [blockTwo_mul,blockTwo_one,hJJ]
  have hPK : star P*K=K*P := ContinuousMap.ext (circleCornerProjection_orthogonal p J hpJ 0)
  have hQK : star Q*K=K*Q :=
    ContinuousMap.ext (circleCornerProjection_orthogonal q J (circleComplementReference_orthogonal p J hpJ) 1)
  have hsum : P+Q=circleStabilized p := by
    apply ContinuousMap.ext
    intro t
    change circleCornerStar 0 p t+circleCornerStar 1 q t=blockTwo (p t) 0 0 (1-p 0)
    rw [circleCornerStar_zero_apply,circleCornerStar_one_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo,q,circleComplementReference]
  have hS : S*S=1 := ContinuousMap.ext fun _=>swapComplement_sq (p 0) (CircleProjectionTransport.reference_idem hp)
  have hSJ : star S*K*S=K :=
    ContinuousMap.ext fun _=>swapComplement_unitary (p 0) J (CircleProjectionTransport.reference_idem hp) (hpJ 0)
  have hconj : circleStabilizedConj p=S*(P+Q)*S := by rw [hsum]; rfl
  have hC : star (circleStabilizedConj p)*K=K*circleStabilizedConj p :=
    ContinuousMap.ext (circleStabilizedConj_orthogonal hpJ)
  have hclass := oneDimForm_eq_of_conjugate (P+Q) (circleStabilizedConj p) K S S
    (by simp [add_mul,mul_add,hP,hQ,hPQ,hQP]) (circleStabilizedConj_idem hp) hK hKK
    (by rw [star_add,add_mul,hPK,hQK,mul_add]) hC hS hS hSJ hconj
  have hsumclass := oneDimForm_projection_sum_class P Q K hP hQ hPQ hQP hK hKK hPK hQK
  rw [circleCornerProjectionForm_class p J hp hJ hJJ hpJ 0 P K rfl rfl hP hK hKK hPK,
      circleCornerProjectionForm_class q J (circleComplementReference_idem p hp) hJ hJJ
        (circleComplementReference_orthogonal p J hpJ) 1 Q K rfl rfl hQ hK hKK hQK]
  exact hclass.symm.trans hsumclass

set_option backward.isDefEq.respectTransparency false in
theorem circleProjectionWittDifference_clutch (p : D) (J : A) (hp : p*p=p)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : ∀ t,star (p t)*J=J*p t) (a : CircleProjectionTransport p J) :
    circleCornerWittMap 0 (circleProjectionWittDifference p J hp hJ hJJ hpJ) =
      circleClutchWitt (circleStabilizedMonodromy a hp hpJ hJ hJJ) hJ hJJ := by
  let r := circleReference p
  let q := circleComplementReference p
  have hr := circleReference_idem p hp
  have hq := circleComplementReference_idem p hp
  have h₁ := circleStabilizedConj_classSum p J hp hJ hJJ hpJ
  have h₂ := circleStabilizedConj_classSum r J hr hJ hJJ (fun _=>hpJ 0)
  have h₃ := circleStabilizedConj_class a hpJ hJ hJJ hp
  have he : circleStabilizedConj r=ContinuousMap.const LoopCircle (circleClutchBase : M) := by
    apply ContinuousMap.ext
    intro t
    exact swapComplement_base (p 0) (CircleProjectionTransport.reference_idem hp)
  have href : circleProjectionForm (circleStabilizedConj r) (circleClutchPairing J)
      (circleStabilizedConj_idem hr) (by simp [blockTwo_star,hJ])
      (by simp [blockTwo_mul,blockTwo_one,hJJ]) (circleStabilizedConj_orthogonal (fun _=>hpJ 0)) =
        circleClutchReferenceForm J hJ hJJ := by
    apply HermitianFormData.ext'
    · change diagonal (fun _ : Fin 1=>circleStabilizedConj r)=_
      rw [he]
      rfl
    · change diagonal (fun _ : Fin 1=>ContinuousMap.const LoopCircle (circleClutchPairing J))*
        diagonal (fun _ : Fin 1=>circleStabilizedConj r)=_
      rw [he]
      rfl
    · change diagonal (fun _ : Fin 1=>circleStabilizedConj r)*
        diagonal (fun _ : Fin 1=>ContinuousMap.const LoopCircle (circleClutchPairing J))=_
      rw [he]
      rfl
  rw [href] at h₂
  change Witt.ofData (circleClutchReferenceForm J hJ hJJ)=
    circleCornerWittMap 0 (Witt.ofData (circleProjectionForm r J hr hJ hJJ (fun _=>hpJ 0)))+
      circleCornerWittMap 1 (Witt.ofData (circleProjectionForm q J hq hJ hJJ
        (circleComplementReference_orthogonal p J hpJ))) at h₂
  unfold circleProjectionWittDifference circleClutchWitt
  rw [map_sub,← h₃,h₁,h₂]
  abel

end Novikov.BottIndex
