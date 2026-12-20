module

public import Novikov.LFormationCircleFormTransport

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open BottIndex BottPeriodicity ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [NormedRing R] [StarRing R] [ContinuousStar R]
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem circle_eval_constant_matrix {d e : Type} (M : Matrix d e R) (t : I) :
    (M.map (constantStar I R)).map (torusEvaluation t)=M := by ext i j; rfl

theorem circle_eval_pull_zero_matrix {d e : Type} (M : Matrix d e C(LoopCircle,R)) :
    (M.map circlePullbackStar).map (torusEvaluation (0:I))=M.map (evaluationStar LoopCircle R 0) := by
  ext i j
  rfl

theorem circle_eval_pull_one_matrix {d e : Type} (M : Matrix d e C(LoopCircle,R)) :
    (M.map circlePullbackStar).map (torusEvaluation (1:I))=M.map (evaluationStar LoopCircle R 0) := by
  ext i j
  exact circleInterval_one (M i j)

variable {a : HermitianFormData C(LoopCircle,R) ι} {b : HermitianFormData C(LoopCircle,R) κ}

def circleBaseIso (e : a.Isometry b) : (circleBaseForm a).Isometry (circleBaseForm b) :=
  e.map (evaluationStar LoopCircle R 0)

def circleMonodromyPath (T : CircleFormTransport a) (S : CircleFormTransport b) (e : a.Isometry b) :
    (circleConstantForm b).Isometry (circleConstantForm b) :=
  let E := (circleBaseIso e).symm.map (constantStar I R)
  let G : (circlePulledForm a).Isometry (circlePulledForm b) := e.map (circlePullbackStar (R:=R))
  let F := (E.trans T.iso).trans G
  (F.trans S.iso.symm).trans (S.endpoint.map (constantStar I R))

def circleMonodromyPathAt (T : CircleFormTransport a) (S : CircleFormTransport b) (e : a.Isometry b) (t : I) :
    (circleBaseForm b).Isometry (circleBaseForm b) :=
  ((circleMonodromyPath T S e).map (torusEvaluation t)).castForms
    (circleConstant_eval b t) (circleConstant_eval b t)

def circleConjugateMonodromy (T : CircleFormTransport a) (e : a.Isometry b) :
    (circleBaseForm b).Isometry (circleBaseForm b) :=
  ((circleBaseIso e).symm.trans T.endpoint).trans (circleBaseIso e)

theorem circleMonodromyPath_zero (T : CircleFormTransport a) (S : CircleFormTransport b) (e : a.Isometry b) :
    circleMonodromyPathAt T S e 0=S.endpoint := by
  let E := circleBaseIso e
  apply HermitianFormData.Isometry.eq_of_matrices
  · simp only [circleMonodromyPathAt,HermitianFormData.Isometry.castForms_forward,circleMonodromyPath,HermitianFormData.Isometry.map,
      HermitianFormData.Isometry.trans,HermitianFormData.Isometry.symm,Matrix.map_mul,
      circle_eval_constant_matrix,circle_eval_pull_zero_matrix,T.initialForward,S.initialBackward]
    change S.endpoint.forward*((circleBaseForm b).projection*(E.forward*((circleBaseForm a).projection*E.backward)))=_
    rw [E.projection_backward,E.forward_backward,(circleBaseForm b).projection_sq,S.endpoint.forward_projection]
  · simp only [circleMonodromyPathAt,HermitianFormData.Isometry.castForms_backward,circleMonodromyPath,HermitianFormData.Isometry.map,
      HermitianFormData.Isometry.trans,HermitianFormData.Isometry.symm,Matrix.map_mul,
      circle_eval_constant_matrix,circle_eval_pull_zero_matrix,T.initialBackward,S.initialForward]
    change ((((E.forward*(circleBaseForm a).projection)*E.backward)*(circleBaseForm b).projection)*
      S.endpoint.backward)=_
    rw [E.forward_projection,E.forward_backward,(circleBaseForm b).projection_sq,S.endpoint.projection_backward]

theorem circleMonodromyPath_one (T : CircleFormTransport a) (S : CircleFormTransport b) (e : a.Isometry b) :
    circleMonodromyPathAt T S e 1=circleConjugateMonodromy T e := by
  let E := circleBaseIso e
  apply HermitianFormData.Isometry.eq_of_matrices
  · simp only [circleMonodromyPathAt,HermitianFormData.Isometry.castForms_forward,
      circleMonodromyPath,HermitianFormData.Isometry.map,HermitianFormData.Isometry.trans,
      HermitianFormData.Isometry.symm,Matrix.map_mul,circle_eval_constant_matrix,circle_eval_pull_one_matrix,
      ← T.endpoint_forward,← S.endpoint_backward]
    change S.endpoint.forward*(S.endpoint.backward*(E.forward*(T.endpoint.forward*E.backward)))=
      E.forward*(T.endpoint.forward*E.backward)
    rw [← Matrix.mul_assoc S.endpoint.forward,S.endpoint.forward_backward,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,E.projection_forward,Matrix.mul_assoc]
  · simp only [circleMonodromyPathAt,HermitianFormData.Isometry.castForms_backward,
      circleMonodromyPath,HermitianFormData.Isometry.map,HermitianFormData.Isometry.trans,
      HermitianFormData.Isometry.symm,Matrix.map_mul,circle_eval_constant_matrix,circle_eval_pull_one_matrix,
      ← T.endpoint_backward,← S.endpoint_forward]
    change E.forward*T.endpoint.backward*E.backward*S.endpoint.forward*S.endpoint.backward=
      E.forward*T.endpoint.backward*E.backward
    rw [Matrix.mul_assoc (E.forward*T.endpoint.backward*E.backward),S.endpoint.forward_backward,Matrix.mul_assoc,
      E.backward_projection]

section Class

variable [NormedAlgebra ℂ R] [CompleteSpace R]

theorem circleFormTransport_class_compare (T : CircleFormTransport a) (S : CircleFormTransport b)
    (e : a.Isometry b)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (H' : ProjectiveHomUniqueHalf (C:=RingFree C(I,R))) :
    T.monodromyClass H=S.monodromyClass H := by
  let X := circleMonodromyPath T S e
  have h := hermitianTorus_eval_eq (circleConstantForm b) X H' H (0:I) 1
  have h₀ := hermitianTorusClass_cast (X.map (torusEvaluation (0:I))) (circleConstant_eval b 0) H
  have h₁ := hermitianTorusClass_cast (X.map (torusEvaluation (1:I))) (circleConstant_eval b 1) H
  have h' : hermitianTorusClass (circleBaseForm b) (circleMonodromyPathAt T S e 0) H=
      hermitianTorusClass (circleBaseForm b) (circleMonodromyPathAt T S e 1) H :=
    h₀.symm.trans (h.trans h₁)
  rw [circleMonodromyPath_zero,circleMonodromyPath_one] at h'
  let hE := circleBaseIso e
  have he : hE.forward*T.endpoint.forward=(circleConjugateMonodromy T e).forward*hE.forward := by
    change hE.forward*T.endpoint.forward=(hE.forward*(T.endpoint.forward*hE.backward))*hE.forward
    simp only [Matrix.mul_assoc,hE.backward_forward,T.endpoint.forward_projection]
  have hT := hermitianTorus_conj H hE T.endpoint (circleConjugateMonodromy T e) he
  exact hT.trans h'.symm

end Class
end Novikov
