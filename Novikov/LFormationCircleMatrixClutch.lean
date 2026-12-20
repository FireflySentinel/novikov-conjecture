module

public import Novikov.LFormationCircleProjectionEndpoint
public import Novikov.LFormationCircleClutch
public import Novikov.CoefficientSignature

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R] {d : Type} [Fintype d]

local notation "M" => Matrix d d R
local notation "N" => Matrix (Fin 2) (Fin 2) M
local notation "L" => Matrix (d⊕d) (d⊕d) R

local instance circleFlatIndexDecidable : DecidableEq (d⊕d) := Classical.decEq _

local instance circleInnerNormTopology : TopologicalSpace M :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing M)))))

local instance circleInnerContinuousStar : ContinuousStar M := by
  constructor
  apply continuous_matrix
  intro i j
  exact continuous_star.comp (continuous_id.matrix_elem j i)

local instance circleOuterNormTopology : TopologicalSpace N :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing N)))))

local instance circleFlatNormTopology : TopologicalSpace L :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing L)))))

local instance circleFlatContinuousStar : ContinuousStar L := by
  constructor
  apply continuous_matrix
  intro i j
  exact continuous_star.comp (continuous_id.matrix_elem j i)

def circleFlatTwo : N≃+*L :=
  (Matrix.compRingEquiv (Fin 2) d R).trans (Matrix.reindexRingEquiv R (finTwoProdEquivSum d))

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] [StarRing R] in
theorem circleFlatTwo_block (a b c e : M) :
    circleFlatTwo (blockTwo a b c e)=fromBlocks a b c e := by
  ext (i|i) (j|j) <;> rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] in
theorem circleFlatTwo_star (a : N) :
    circleFlatTwo (star a)=star (circleFlatTwo a) := by
  ext (i|i) (j|j) <;> rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] [StarRing R] in
theorem circleFlatTwo_continuous : Continuous (circleFlatTwo (R:=R) (d:=d)) := by
  apply continuous_matrix
  intro i j
  cases i <;> cases j
  all_goals exact (continuous_id.matrix_elem _ _).matrix_elem _ _

variable (J : Matrix d d R) (x : RelativePair J)

def matrixCircleClutchProjection : Matrix (d⊕d) (d⊕d) C(LoopCircle,R) :=
  fun i j => ⟨fun t=>circleFlatTwo (circleClutch x t) i j,
    (circleFlatTwo_continuous.comp (circleClutch x).continuous).matrix_elem i j⟩

def matrixCircleClutchPairing : L :=
  fromBlocks J 0 0 J

omit [CompleteSpace R] [StarModule ℝ R] in
theorem matrixCircleClutch_projection_eval (t : LoopCircle) :
    (matrixCircleClutchProjection J x).map (evaluationStar LoopCircle R t)=circleFlatTwo (circleClutch x t) :=
  rfl

omit [CompleteSpace R] [StarModule ℝ R] in
theorem matrixCircleClutch_projection_idem :
    matrixCircleClutchProjection J x*matrixCircleClutchProjection J x=matrixCircleClutchProjection J x := by
  ext i j t
  have h := congrArg (fun f : C(LoopCircle,N)=>f t) (circleClutch_idem x)
  have h' := congrArg (circleFlatTwo (R:=R) (d:=d)) h
  change circleFlatTwo (circleClutch x t*circleClutch x t)=circleFlatTwo (circleClutch x t) at h'
  rw [map_mul] at h'
  change (((matrixCircleClutchProjection J x*matrixCircleClutchProjection J x).map (evaluationStar LoopCircle R t)) i j)=
    ((matrixCircleClutchProjection J x).map (evaluationStar LoopCircle R t)) i j
  rw [Matrix.map_mul,matrixCircleClutch_projection_eval]
  exact congrFun (congrFun h' i) j

omit [CompleteSpace R] in
theorem matrixCircleClutch_projection_orthogonal :
    (matrixCircleClutchProjection J x)ᴴ*(matrixCircleClutchPairing J).map (constantStar LoopCircle R)=
      (matrixCircleClutchPairing J).map (constantStar LoopCircle R)*matrixCircleClutchProjection J x := by
  ext i j t
  have h := congrArg (fun f : C(LoopCircle,N)=>f t) (circleClutch_orthogonal x)
  have h' := congrArg (circleFlatTwo (R:=R) (d:=d)) h
  change circleFlatTwo (star (circleClutch x t)*circleClutchPairing J)=
    circleFlatTwo (circleClutchPairing J*circleClutch x t) at h'
  rw [map_mul,map_mul,circleFlatTwo_star,circleFlatTwo_block] at h'
  have hK : ((matrixCircleClutchPairing J).map (constantStar LoopCircle R)).map (evaluationStar LoopCircle R t)=
      matrixCircleClutchPairing J := rfl
  change ((((matrixCircleClutchProjection J x)ᴴ*(matrixCircleClutchPairing J).map (constantStar LoopCircle R)).map
      (evaluationStar LoopCircle R t)) i j)=
    ((((matrixCircleClutchPairing J).map (constantStar LoopCircle R)*matrixCircleClutchProjection J x).map
      (evaluationStar LoopCircle R t)) i j)
  rw [Matrix.map_mul,Matrix.map_mul,HermitianFormData.map_conjTranspose (evaluationStar LoopCircle R t),
    hK,matrixCircleClutch_projection_eval]
  exact congrFun (congrFun h' i) j

def matrixClutchU : C(I,L) :=
  ⟨fun t=>circleFlatTwo (circleClutchTransport x t),circleFlatTwo_continuous.comp (circleClutchTransport x).continuous⟩

def matrixClutchV : C(I,L) :=
  ⟨fun t=>circleFlatTwo (circleClutchTransportInv x t),circleFlatTwo_continuous.comp (circleClutchTransportInv x).continuous⟩

omit [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] in
theorem matrixClutch_inverse (t : I) :
    matrixClutchU J x t*matrixClutchV J x t=1 ∧
      matrixClutchV J x t*matrixClutchU J x t=1 := by
  constructor
  · change circleFlatTwo (circleClutchTransport x t)*circleFlatTwo (circleClutchTransportInv x t)=1
    rw [← map_mul,(circleClutchTransport_inverse x t).1,map_one]
  · change circleFlatTwo (circleClutchTransportInv x t)*circleFlatTwo (circleClutchTransport x t)=1
    rw [← map_mul,(circleClutchTransport_inverse x t).2,map_one]

omit [CompleteSpace R] [StarModule ℝ R] in
set_option backward.isDefEq.respectTransparency false in
theorem matrixClutch_carries (t : I) :
    matrixClutchU J x t*circleProjectionFamily (matrixCircleClutchProjection J x) 0=
      circleInterval (circleProjectionFamily (matrixCircleClutchProjection J x)) t*matrixClutchU J x t := by
  change circleFlatTwo (circleClutchTransport x t)*circleFlatTwo (circleClutch x 0)=
    circleFlatTwo (circleClutch x ((t:ℝ):LoopCircle))*circleFlatTwo (circleClutchTransport x t)
  rw [← map_mul,← map_mul,circleClutch_zero,circleClutch_apply]
  have h : circleClutchTransport x t*circleClutchBase=
      circleClutchInterval x t*circleClutchTransport x t := by
    change circleClutchTransport x t*circleClutchBase=
      (circleClutchTransport x t*circleClutchBase*circleClutchTransportInv x t)*circleClutchTransport x t
    rw [mul_assoc (circleClutchTransport x t*circleClutchBase),
      (circleClutchTransport_inverse x t).2,mul_one]
  exact congrArg (circleFlatTwo (R:=R) (d:=d)) h

omit [CompleteSpace R] [ContinuousStar R] in
theorem matrixClutch_unitary (t : I) :
    star (matrixClutchU J x t)*matrixCircleClutchPairing J*matrixClutchU J x t=matrixCircleClutchPairing J := by
  change star (circleFlatTwo (circleClutchTransport x t))*matrixCircleClutchPairing J*
    circleFlatTwo (circleClutchTransport x t)=matrixCircleClutchPairing J
  rw [show matrixCircleClutchPairing J=circleFlatTwo (circleClutchPairing J) from
    (circleFlatTwo_block J 0 0 J).symm,← circleFlatTwo_star,← map_mul,← map_mul,circleClutchTransport_unitary]

omit [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] in
theorem matrixClutch_initial : matrixClutchU J x 0=1 := by
  change circleFlatTwo (circleClutchTransport x 0)=1
  rw [circleClutchTransport_zero,map_one]

def matrixCircleClutchTransport :
    CircleProjectionTransport (circleProjectionFamily (matrixCircleClutchProjection J x)) (matrixCircleClutchPairing J) :=
  ⟨matrixClutchU J x,matrixClutchV J x,matrixClutch_inverse J x,matrixClutch_carries J x,
    matrixClutch_unitary J x,matrixClutch_initial J x⟩

end Novikov
