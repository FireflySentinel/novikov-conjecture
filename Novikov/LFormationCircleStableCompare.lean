module

public import Novikov.LFormationCircleStabilize

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
  [ContinuousStar A]

local notation "M" => Matrix (Fin 2) (Fin 2) A

local instance matrixFormationNormTopology : TopologicalSpace M :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing M)))))

local instance matrixFormationContinuousStar : ContinuousStar M := by
  constructor
  apply continuous_matrix
  intro i j
  exact continuous_star.comp (continuous_id.matrix_elem j i)

variable {p : C(LoopCircle,A)} {J : A}

def circleStabilizedTransportU (a : CircleProjectionTransport p J) : C(I,M) :=
  ⟨fun t=>swapComplement (p 0)*blockTwo (a.U t) 0 0 1*swapComplement (p 0),
    (continuous_const.mul (continuous_blockTwo a.U.continuous continuous_const continuous_const continuous_const)).mul
      continuous_const⟩

def circleStabilizedTransportV (a : CircleProjectionTransport p J) : C(I,M) :=
  ⟨fun t=>swapComplement (p 0)*blockTwo (a.V t) 0 0 1*swapComplement (p 0),
    (continuous_const.mul (continuous_blockTwo a.V.continuous continuous_const continuous_const continuous_const)).mul
      continuous_const⟩

variable (a : CircleProjectionTransport p J) (hp : p*p=p)
  (hpJ : ∀ t,star (p t)*J=J*p t)

def circleStabilizedTransport : CircleProjectionTransport (circleStabilizedConj p) (circleClutchPairing J) where
  U := circleStabilizedTransportU a
  V := circleStabilizedTransportV a
  inverse t := by
    let S := swapComplement (p 0)
    let U := blockTwo (a.U t) 0 0 (1:A)
    let V := blockTwo (a.V t) 0 0 (1:A)
    have hS : S*S=1 := swapComplement_sq (p 0) (CircleProjectionTransport.reference_idem hp)
    have huv : U*V=1 := by simp [U,V,blockTwo_mul,blockTwo_one,(a.inverse t).1]
    have hvu : V*U=1 := by simp [U,V,blockTwo_mul,blockTwo_one,(a.inverse t).2]
    change S*U*S*(S*V*S)=1 ∧ S*V*S*(S*U*S)=1
    constructor
    · calc
        _ = S*U*(S*S)*V*S := by noncomm_ring
        _ = _ := by rw [hS,mul_one,mul_assoc S U V,huv,mul_one,hS]
    · calc
        _ = S*V*(S*S)*U*S := by noncomm_ring
        _ = _ := by rw [hS,mul_one,mul_assoc S V U,hvu,mul_one,hS]
  carries t := by
    let S := swapComplement (p 0)
    let U := blockTwo (a.U t) 0 0 (1:A)
    let E := blockTwo (p 0) 0 0 (1-p 0)
    let E' := blockTwo (circleInterval p t) 0 0 (1-p 0)
    have hS : S*S=1 := swapComplement_sq (p 0) (CircleProjectionTransport.reference_idem hp)
    have hU : U*E=E'*U := by simp [U,E,E',blockTwo_mul,a.carries t]
    change S*U*S*(S*E*S) = S*E'*S*(S*U*S)
    calc
      _ = S*U*(S*S)*E*S := by noncomm_ring
      _ = S*(U*E)*S := by rw [hS,mul_one,mul_assoc S U E]
      _ = S*(E'*U)*S := by rw [hU]
      _ = _ := by rw [← mul_assoc S E' U]; rw [show S*E'*S*(S*U*S)=S*E'*(S*S)*U*S by noncomm_ring,hS,mul_one]
  unitary t := by
    let S := swapComplement (p 0)
    let K := circleClutchPairing J
    let U := blockTwo (a.U t) 0 0 (1:A)
    have hS : star S*K*S=K := swapComplement_unitary (p 0) J (CircleProjectionTransport.reference_idem hp) (hpJ 0)
    have hU : star U*K*U=K := by simp [U,K,blockTwo_star,blockTwo_mul,a.unitary]
    exact relative_unitary_mul (relative_unitary_mul hS hU) hS
  initial := by
    change swapComplement (p 0)*blockTwo (a.U 0) 0 0 1*swapComplement (p 0)=1
    rw [a.initial,blockTwo_one,mul_one,swapComplement_sq _ (CircleProjectionTransport.reference_idem hp)]

variable (hJ : star J=J) (hJJ : J*J=1)

abbrev circleStabilizedMonodromy := a.monodromy hp hJ hJJ (hpJ 0)

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [ContinuousStar A] in
theorem circleStabilizedTransport_end :
    (circleStabilizedTransport a hp hpJ).U 1*circleStabilizedConj p 0=
      blockTwo (circleStabilizedMonodromy a hp hpJ hJ hJJ).u 0 0 0 := by
  rw [circleStabilizedConj_zero p hp]
  exact swapComplement_endpoint (p 0) (a.U 1) (CircleProjectionTransport.reference_idem hp) a.endpoint_commute

set_option backward.isDefEq.respectTransparency false in
def standardCircleClutchTransport (x : RelativePair J) :
    CircleProjectionTransport (circleClutch x) (circleClutchPairing J) where
  U := circleClutchTransport x
  V := circleClutchTransportInv x
  inverse := circleClutchTransport_inverse x
  carries t := by
    rw [circleClutch_zero]
    change circleClutchTransport x t*circleClutchBase=
      circleClutch x ((t:ℝ):LoopCircle)*circleClutchTransport x t
    rw [circleClutch_apply]
    change circleClutchTransport x t*circleClutchBase=
      circleClutchTransport x t*circleClutchBase*circleClutchTransportInv x t*circleClutchTransport x t
    rw [mul_assoc (circleClutchTransport x t*circleClutchBase), (circleClutchTransport_inverse x t).2,mul_one]
  unitary := circleClutchTransport_unitary x
  initial := circleClutchTransport_zero x

omit [ContinuousStar A] in
set_option backward.isDefEq.respectTransparency false in
theorem standardCircleClutchTransport_end (x : RelativePair J) :
    (standardCircleClutchTransport x).U 1*circleClutch x 0=blockTwo x.u 0 0 0 := by
  rw [circleClutch_zero]
  change (circleClutchTransport x 1)*circleClutchBase=_
  rw [circleClutchTransport_one]
  simp [blockTwo_mul]

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem circleStabilizedConj_idem (hp : p*p=p) : circleStabilizedConj p*circleStabilizedConj p=circleStabilizedConj p := by
  apply ContinuousMap.ext
  intro t
  let S := swapComplement (p 0)
  let E := blockTwo (p t) 0 0 (1-p 0)
  have hS : S*S=1 := swapComplement_sq (p 0) (CircleProjectionTransport.reference_idem hp)
  have hE₁ : p t*p t=p t := congrArg (fun f : C(LoopCircle,A)=>f t) hp
  have hE₂ : (1-p 0)*(1-p 0)=1-p 0 := by simp [mul_sub,sub_mul,CircleProjectionTransport.reference_idem hp]
  have hE : E*E=E := by simp [E,blockTwo_mul,hE₁,hE₂]
  change S*E*S*(S*E*S)=S*E*S
  calc
    _ = S*E*(S*S)*E*S := by noncomm_ring
    _ = _ := by rw [hS,mul_one,mul_assoc S E E,hE]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [ContinuousStar A] in
theorem circleStabilizedConj_orthogonal (hpJ : ∀ t,star (p t)*J=J*p t) (t : LoopCircle) :
    star (circleStabilizedConj p t)*circleClutchPairing J=circleClutchPairing J*circleStabilizedConj p t := by
  let S := swapComplement (p 0)
  let E := blockTwo (p t) 0 0 (1-p 0)
  let K := circleClutchPairing J
  have hS : star S*K=K*S := swapComplement_adjoint (p 0) J (hpJ 0)
  have hq : star (1-p 0)*J=J*(1-p 0) := by rw [star_sub,star_one,sub_mul,one_mul,hpJ 0,mul_sub,mul_one]
  have hE : star E*K=K*E := by
    simp only [E,K,blockTwo_star,blockTwo_mul,star_zero,mul_zero,zero_mul,add_zero,zero_add,hpJ,hq]
  change star (S*E*S)*K=K*(S*E*S)
  calc
    _ = star S*star E*(star S*K) := by rw [star_mul,star_mul]; noncomm_ring
    _ = star S*(star E*K)*S := by rw [hS]; noncomm_ring
    _ = (star S*K)*E*S := by rw [hE]; noncomm_ring
    _ = _ := by rw [hS]; noncomm_ring

set_option backward.isDefEq.respectTransparency false in
theorem circleStabilizedConj_class (pBase : p*p=p) :
    Witt.ofData (circleProjectionForm (circleStabilizedConj p) (circleClutchPairing J)
      (circleStabilizedConj_idem pBase) (by simp [blockTwo_star,hJ])
      (by simp [blockTwo_mul,blockTwo_one,hJJ]) (circleStabilizedConj_orthogonal hpJ))=
    Witt.ofData (circleClutchPairedForm (circleStabilizedMonodromy a pBase hpJ hJ hJJ) hJ hJJ) := by
  let x := circleStabilizedMonodromy a pBase hpJ hJ hJJ
  let T := circleStabilizedTransport a pBase hpJ
  let S := standardCircleClutchTransport x
  have hbase : circleStabilizedConj p 0=circleClutch x 0 := by rw [circleStabilizedConj_zero p pBase,circleClutch_zero]
  have hend : S.U 1*circleStabilizedConj p 0 = T.U 1*circleStabilizedConj p 0 := by
    rw [circleStabilizedTransport_end a pBase hpJ hJ hJJ,hbase,standardCircleClutchTransport_end]
  exact circleProjectionForm_eq_of_transport T S hbase hend
    (circleStabilizedConj_idem pBase) (circleClutch_idem x) (by simp [blockTwo_star,hJ])
    (by simp [blockTwo_mul,blockTwo_one,hJJ]) (circleStabilizedConj_orthogonal hpJ)
    (fun t=>congrArg (fun f : C(LoopCircle,M)=>f t) (circleClutch_orthogonal x))

end Novikov.BottIndex
