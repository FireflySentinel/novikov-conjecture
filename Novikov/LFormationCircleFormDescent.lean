module

public import Novikov.LFormationCircleFormCompare

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [StarRing R] [ContinuousStar R]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {a : HermitianFormData C(LoopCircle,R) ι} {b : HermitianFormData C(LoopCircle,R) κ}

def descendCircleMatrix {m n : Type} (M : Matrix m n C(I,R))
    (h : M.map (torusEvaluation (0:I))=M.map (torusEvaluation (1:I))) :
    Matrix m n C(LoopCircle,R) :=
  fun i j=>descendLoop (M i j) (congrFun (congrFun h i) j)

omit [Fintype ι] [Fintype κ] in
theorem descendCircleMatrix_pullback {m n : Type} (M : Matrix m n C(I,R))
    (h : M.map (torusEvaluation (0:I))=M.map (torusEvaluation (1:I))) :
    (descendCircleMatrix M h).map circlePullbackStar=M := by
  ext i j t
  exact descendLoop_apply (M i j) (congrFun (congrFun h i) j) t

omit [Fintype ι] [Fintype κ] in
theorem circlePullbackMatrix_injective {m n : Type} :
    Function.Injective (fun M : Matrix m n C(LoopCircle,R)=>M.map circlePullbackStar) := by
  intro M N h
  ext i j t
  obtain ⟨s,rfl⟩ := loopCircle_surjective t
  exact congrArg (fun W : Matrix m n C(I,R)=>W i j s) h

def descendCircleFormIso (E : (circlePulledForm a).Isometry (circlePulledForm b))
    (hF : E.forward.map (torusEvaluation (0:I))=E.forward.map (torusEvaluation (1:I)))
    (hB : E.backward.map (torusEvaluation (0:I))=E.backward.map (torusEvaluation (1:I))) :
    a.Isometry b where
  forward := descendCircleMatrix E.forward hF
  backward := descendCircleMatrix E.backward hB
  forward_corner := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul,descendCircleMatrix_pullback]
    exact E.forward_corner
  backward_corner := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul,descendCircleMatrix_pullback]
    exact E.backward_corner
  backward_forward := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul,descendCircleMatrix_pullback]
    exact E.backward_forward
  forward_backward := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul,descendCircleMatrix_pullback]
    exact E.forward_backward
  preserves_gram := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul,map_conjTranspose,descendCircleMatrix_pullback]
    exact E.preserves_gram

variable (T : CircleFormTransport a) (S : CircleFormTransport b)
  (E : (circleBaseForm a).Isometry (circleBaseForm b))

def intervalClutchIso : (circlePulledForm a).Isometry (circlePulledForm b) :=
  (T.iso.symm.trans (E.map (constantStar I R))).trans S.iso

theorem intervalClutchIso_forward_zero :
    (intervalClutchIso T S E).forward.map (torusEvaluation (0:I))=E.forward := by
  simp only [intervalClutchIso,Isometry.trans,Isometry.symm,Isometry.map,Matrix.map_mul,
    circle_eval_constant_matrix,T.initialBackward,S.initialForward]
  rw [E.forward_projection,E.projection_forward]

theorem intervalClutchIso_backward_zero :
    (intervalClutchIso T S E).backward.map (torusEvaluation (0:I))=E.backward := by
  simp only [intervalClutchIso,Isometry.trans,Isometry.symm,Isometry.map,Matrix.map_mul,
    circle_eval_constant_matrix,T.initialForward,S.initialBackward]
  rw [E.projection_backward,E.backward_projection]

theorem intervalClutchIso_forward_one
    (h : E.forward*T.endpoint.forward=S.endpoint.forward*E.forward) :
    (intervalClutchIso T S E).forward.map (torusEvaluation (1:I))=E.forward := by
  simp only [intervalClutchIso,Isometry.trans,Isometry.symm,Isometry.map,Matrix.map_mul,
    circle_eval_constant_matrix,← T.endpoint_backward,← S.endpoint_forward]
  rw [← Matrix.mul_assoc,← h,Matrix.mul_assoc,T.endpoint.forward_backward,E.forward_projection]

theorem intervalClutchIso_backward_one
    (h : E.forward*T.endpoint.forward=S.endpoint.forward*E.forward) :
    (intervalClutchIso T S E).backward.map (torusEvaluation (1:I))=E.backward := by
  have he := congrArg (fun z=>E.backward*z*E.backward) h
  simp only [← Matrix.mul_assoc,E.backward_forward,T.endpoint.projection_forward] at he
  rw [Matrix.mul_assoc (E.backward*S.endpoint.forward),E.forward_backward,Matrix.mul_assoc E.backward,S.endpoint.forward_projection] at he
  simp only [intervalClutchIso,Isometry.trans,Isometry.symm,Isometry.map,Matrix.map_mul,
    circle_eval_constant_matrix,← T.endpoint_forward,← S.endpoint_backward]
  rw [he,Matrix.mul_assoc,S.endpoint.forward_backward,E.backward_projection]

def circleClutchIso_of_conjugate
    (h : E.forward*T.endpoint.forward=S.endpoint.forward*E.forward) : a.Isometry b :=
  descendCircleFormIso (intervalClutchIso T S E)
    ((intervalClutchIso_forward_zero T S E).trans (intervalClutchIso_forward_one T S E h).symm)
    ((intervalClutchIso_backward_zero T S E).trans (intervalClutchIso_backward_one T S E h).symm)

end Novikov
