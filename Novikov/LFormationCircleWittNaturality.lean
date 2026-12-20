module

public import Novikov.LFormationCircleWittMap

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval TensorProduct

namespace Novikov

open BottIndex BottPeriodicity ProjectiveLFunctor AdditiveAdjoint HermitianFormData

variable {R S : Type} [NormedRing R] [NormedRing S] [NormedAlgebra ℝ R] [NormedAlgebra ℝ S]
  [NormedAlgebra ℂ R] [NormedAlgebra ℂ S] [CompleteSpace R] [CompleteSpace S]
  [StarRing R] [StarRing S] [StarModule ℝ R] [StarModule ℝ S] [StarModule ℂ R] [StarModule ℂ S]
  [ContinuousStar R] [ContinuousStar S] (f : R→⋆ₙ+* S) (hf : Continuous f)

variable {ι : Type} [Fintype ι] (a : HermitianFormData C(LoopCircle,R) ι)

omit [NormedAlgebra ℝ R] [NormedAlgebra ℝ S] [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]
  [CompleteSpace R] [CompleteSpace S] [StarModule ℝ R] [StarModule ℝ S] [StarModule ℂ R] [StarModule ℂ S] in
theorem circleBaseMap :
    (circleBaseForm a).map f=circleBaseForm (a.map (functionStarMap LoopCircle f hf)) := by
  apply HermitianFormData.ext' <;> ext i j <;> rfl

omit [NormedAlgebra ℝ R] [NormedAlgebra ℝ S] [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]
  [CompleteSpace R] [CompleteSpace S] [StarModule ℝ R] [StarModule ℝ S] [StarModule ℂ R] [StarModule ℂ S] in
theorem circleConstantMap :
    (circleConstantForm a).map (functionStarMap I f hf)=
      circleConstantForm (a.map (functionStarMap LoopCircle f hf)) := by
  apply HermitianFormData.ext' <;> ext i j t <;> rfl

omit [NormedAlgebra ℝ R] [NormedAlgebra ℝ S] [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]
  [CompleteSpace R] [CompleteSpace S] [StarModule ℝ R] [StarModule ℝ S] [StarModule ℂ R] [StarModule ℂ S] in
theorem circlePulledMap :
    (circlePulledForm a).map (functionStarMap I f hf)=
      circlePulledForm (a.map (functionStarMap LoopCircle f hf)) := by
  apply HermitianFormData.ext' <;> ext i j t <;> rfl

namespace CircleFormTransport

variable {a}

def mapCoefficients (T : CircleFormTransport a) :
    CircleFormTransport (a.map (functionStarMap LoopCircle f hf)) := by
  let E := (T.iso.map (functionStarMap I f hf)).castForms (circleConstantMap f hf a) (circlePulledMap f hf a)
  refine ⟨E,?_,?_⟩
  · simp only [E,Isometry.castForms_forward,Isometry.map]
    change (T.iso.forward.map (torusEvaluation (0:I))).map f=_
    rw [T.initialForward]
    rfl
  · simp only [E,Isometry.castForms_backward,Isometry.map]
    change (T.iso.backward.map (torusEvaluation (0:I))).map f=_
    rw [T.initialBackward]
    rfl

omit [NormedAlgebra ℝ R] [NormedAlgebra ℝ S] [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]
  [CompleteSpace R] [CompleteSpace S] [StarModule ℝ R] [StarModule ℝ S] [StarModule ℂ R] [StarModule ℂ S] in
theorem mapCoefficients_endpoint (T : CircleFormTransport a) :
    (mapCoefficients f hf T).endpoint=(T.endpoint.map f).castForms
      (circleBaseMap f hf a) (circleBaseMap f hf a) := by
  apply Isometry.eq_of_matrices
  · simp only [endpoint_forward,mapCoefficients,Isometry.castForms_forward,Isometry.map]
    rfl
  · simp only [endpoint_backward,mapCoefficients,Isometry.castForms_backward,Isometry.map]
    rfl

omit [NormedAlgebra ℝ R] [NormedAlgebra ℝ S] [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]
  [CompleteSpace R] [CompleteSpace S] [StarModule ℝ R] [StarModule ℝ S] [StarModule ℂ R] [StarModule ℂ S] in
theorem mapCoefficients_monodromy (T : CircleFormTransport a)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (K : ProjectiveHomUniqueHalf (C:=RingFree S)) :
    ringLMap f 1 (T.monodromyClass H)=(mapCoefficients f hf T).monodromyClass K := by
  unfold monodromyClass
  rw [mapCoefficients_endpoint,hermitianTorus_map]
  exact hermitianTorusClass_cast (T.endpoint.map f) (circleBaseMap f hf a) K

end CircleFormTransport

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [StarModule ℂ S] in
theorem actualCircleMonodromy_natural
    (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (K : ProjectiveHomUniqueHalf (C:=RingFree S))
    (K' : ProjectiveHomUniqueHalf (C:=RingFree C(I,S))) :
    ringLMap f 1 (actualCircleMonodromy H a)=
      actualCircleMonodromy K (a.map (functionStarMap LoopCircle f hf)) := by
  let T := Classical.choice (exists_circleFormTransport a)
  change ringLMap f 1 (T.monodromyClass H)=_
  exact (CircleFormTransport.mapCoefficients_monodromy f hf T H K).trans
    (actualCircleMonodromy_transport K K' (CircleFormTransport.mapCoefficients f hf T)).symm

omit [StarModule ℂ R] [StarModule ℂ S] in
theorem circleWittMonodromy_natural (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (H' : ProjectiveHomUniqueHalf (C:=RingFree C(I,R)))
    (K : ProjectiveHomUniqueHalf (C:=RingFree S)) (K' : ProjectiveHomUniqueHalf (C:=RingFree C(I,S))) :
    (ringLMap f 1).comp (circleWittMonodromy H H')=
      (circleWittMonodromy K K').comp (Witt.map (functionStarMap LoopCircle f hf)) := by
  apply Witt.hom_ext
  intro b
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Witt.map_of,circleWittMonodromy_of,circleWittMonodromy_of]
  exact actualCircleMonodromy_natural f hf b.data H K K'

end Novikov
