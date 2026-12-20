module

public import Novikov.LFormationCircleProjectionFormTransport

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {d : Type} [Fintype d]

variable (p : Matrix d d C(LoopCircle,R)) (J : Matrix d d R)
  (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
  (hpJ : pᴴ*J.map (constantStar LoopCircle R)=J.map (constantStar LoopCircle R)*p)
  (T : CircleProjectionTransport (circleProjectionFamily p) J)

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem circleProjectionFormTransport_endpoint_forward :
    (circleProjectionFormTransport p J hp hJ hJJ hpJ T).endpoint.forward=
      T.U 1*(p.map (evaluationStar LoopCircle R 0)) := by
  simp only [CircleFormTransport.endpoint_forward,circleProjectionFormTransport,
    Isometry.castForms_forward]
  change (intervalMatrixSection T.U*circleBaseProjection p).map (torusEvaluation (1:I))=_
  rw [Matrix.map_mul,intervalMatrixSection_eval]
  rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem circleProjectionFormTransport_endpoint_backward :
    (circleProjectionFormTransport p J hp hJ hJJ hpJ T).endpoint.backward=
      (p.map (evaluationStar LoopCircle R 0))*T.V 1 := by
  simp only [CircleFormTransport.endpoint_backward,circleProjectionFormTransport,
    Isometry.castForms_backward]
  change (circleBaseProjection p*intervalMatrixSection T.V).map (torusEvaluation (1:I))=_
  rw [Matrix.map_mul,intervalMatrixSection_eval]
  rfl

namespace CircleFormTransport

variable {a b : HermitianFormData C(LoopCircle,R) d} (S : CircleFormTransport a) (h : a=b)

def castForm : CircleFormTransport b := by subst b; exact S

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem castForm_endpoint_forward : (S.castForm h).endpoint.forward=S.endpoint.forward := by
  subst b
  rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem castForm_endpoint_backward : (S.castForm h).endpoint.backward=S.endpoint.backward := by
  subst b
  rfl

end CircleFormTransport
end Novikov
