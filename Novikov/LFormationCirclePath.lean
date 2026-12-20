module

public import Novikov.LFormationCircleStableCompare

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A]

local notation "M" => Matrix (Fin 2) (Fin 2) A

local instance matrixPathNormTopology : TopologicalSpace M :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing M)))))

local instance matrixPathContinuousStar : ContinuousStar M := by
  constructor
  apply continuous_matrix
  intro i j
  exact continuous_star.comp (continuous_id.matrix_elem j i)

variable {J : A} {x y : RelativePair J} (h : Path x y)

def relativeClutchPath : Path (RelativePair.one J) (RelativePair.mul x.inv y) where
  toFun t := RelativePair.mul x.inv (h t)
  continuous_toFun := (RelativePair.continuous_mulLeft x.inv).comp h.continuous
  source' := by
    rw [h.source]
    apply RelativePair.ext_u
    exact x.vu
  target' := by rw [h.target]

abbrev relativeClutchAdjustU (t : I) : M := blockTwo ((relativeClutchPath h t).u) 0 0 1
abbrev relativeClutchAdjustV (t : I) : M := blockTwo ((relativeClutchPath h t).v) 0 0 1

def circleClutchPathU : C(I,M) :=
  ⟨fun t=>circleClutchTransport x t*relativeClutchAdjustU h t,
    (circleClutchTransport x).continuous.mul (continuous_blockTwo
      (RelativePair.continuous_u.comp (relativeClutchPath h).continuous) continuous_const continuous_const continuous_const)⟩

def circleClutchPathV : C(I,M) :=
  ⟨fun t=>relativeClutchAdjustV h t*circleClutchTransportInv x t,
    (continuous_blockTwo (RelativePair.continuous_v.comp (relativeClutchPath h).continuous)
      continuous_const continuous_const continuous_const).mul (circleClutchTransportInv x).continuous⟩

set_option backward.isDefEq.respectTransparency false in
def circleClutchPathTransport : CircleProjectionTransport (circleClutch x) (circleClutchPairing J) where
  U := circleClutchPathU h
  V := circleClutchPathV h
  inverse t := by
    let u := circleClutchTransport x t
    let v := circleClutchTransportInv x t
    let r := relativeClutchAdjustU h t
    let s := relativeClutchAdjustV h t
    have hrs : r*s=1 := by simp [r,s,blockTwo_mul,blockTwo_one,(relativeClutchPath h t).uv]
    have hsr : s*r=1 := by simp [r,s,blockTwo_mul,blockTwo_one,(relativeClutchPath h t).vu]
    change u*r*(s*v)=1 ∧ s*v*(u*r)=1
    constructor
    · rw [show u*r*(s*v)=u*(r*s)*v by noncomm_ring,hrs,mul_one,(circleClutchTransport_inverse x t).1]
    · rw [show s*v*(u*r)=s*(v*u)*r by noncomm_ring,(circleClutchTransport_inverse x t).2,mul_one,hsr]
  carries t := by
    let E : M := circleClutchBase
    let r := relativeClutchAdjustU h t
    let u := circleClutchTransport x t
    have hr : r*E=E*r := by simp [E,r,blockTwo_mul]
    have hc := (standardCircleClutchTransport x).carries t
    change u*circleClutch x 0=circleInterval (circleClutch x) t*u at hc
    rw [circleClutch_zero] at hc
    change u*r*circleClutch x 0=circleInterval (circleClutch x) t*(u*r)
    rw [circleClutch_zero,mul_assoc,hr,← mul_assoc,hc,mul_assoc]
  unitary t := by
    have hr : star (relativeClutchAdjustU h t)*circleClutchPairing J*relativeClutchAdjustU h t=circleClutchPairing J := by
      simp [blockTwo_star,blockTwo_mul,(relativeClutchPath h t).unitary]
    exact relative_unitary_mul (circleClutchTransport_unitary x t) hr
  initial := by
    change circleClutchTransport x 0*relativeClutchAdjustU h 0=1
    rw [circleClutchTransport_zero,one_mul]
    change blockTwo ((relativeClutchPath h 0).u) 0 0 1=1
    rw [(relativeClutchPath h).source]
    exact blockTwo_one

omit [ContinuousStar A] in
set_option backward.isDefEq.respectTransparency false in
theorem circleClutchPathTransport_end :
    (circleClutchPathTransport h).U 1*circleClutch x 0=blockTwo y.u 0 0 0 := by
  change circleClutchTransport x 1*relativeClutchAdjustU h 1*circleClutch x 0=_
  rw [circleClutchTransport_one,circleClutch_zero]
  change blockTwo x.u 0 0 x.v*blockTwo ((relativeClutchPath h 1).u) 0 0 1*circleClutchBase=_
  rw [(relativeClutchPath h).target]
  change blockTwo x.u 0 0 x.v*blockTwo (x.v*y.u) 0 0 1*circleClutchBase=_
  simp [blockTwo_mul,← mul_assoc,x.uv]

include h in
set_option backward.isDefEq.respectTransparency false in
theorem circleClutchWitt_eq_of_path (hJ : star J=J) (hJJ : J*J=1) :
    circleClutchWitt x hJ hJJ=circleClutchWitt y hJ hJJ := by
  let a := circleClutchPathTransport h
  let b := standardCircleClutchTransport y
  have hb : circleClutch x 0=circleClutch y 0 := by rw [circleClutch_zero,circleClutch_zero]
  have he : b.U 1*circleClutch x 0=a.U 1*circleClutch x 0 := by
    rw [circleClutchPathTransport_end h,hb,standardCircleClutchTransport_end]
  have hs := circleProjectionForm_eq_of_transport a b hb he
    (circleClutch_idem x) (circleClutch_idem y) (by simp [blockTwo_star,hJ])
    (by simp [blockTwo_mul,blockTwo_one,hJJ])
    (fun t=>congrArg (fun f : C(LoopCircle,M)=>f t) (circleClutch_orthogonal x))
    (fun t=>congrArg (fun f : C(LoopCircle,M)=>f t) (circleClutch_orthogonal y))
  exact congrArg (fun z=>z-Witt.ofData (circleClutchReferenceForm J hJ hJJ)) hs

end Novikov.BottIndex
