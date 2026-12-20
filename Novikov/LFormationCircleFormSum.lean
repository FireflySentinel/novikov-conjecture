module

public import Novikov.LFormationCircleFormTransport
public import Novikov.LFormationHermitianTorusSum

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open BottIndex BottPeriodicity ProjectiveLFunctor AdditiveAdjoint HermitianFormData

variable {R : Type} [NormedRing R] [StarRing R] [ContinuousStar R]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  (a : HermitianFormData C(LoopCircle,R) ι) (b : HermitianFormData C(LoopCircle,R) κ)

theorem circleBase_sum :
    circleBaseForm (a.orthogonalSum b)=(circleBaseForm a).orthogonalSum (circleBaseForm b) := by
  unfold circleBaseForm
  rw [map_orthogonalSum]

theorem circleConstant_sum :
    circleConstantForm (a.orthogonalSum b)=(circleConstantForm a).orthogonalSum (circleConstantForm b) := by
  unfold circleConstantForm
  rw [circleBase_sum,map_orthogonalSum]

theorem circlePulled_sum :
    circlePulledForm (a.orthogonalSum b)=(circlePulledForm a).orthogonalSum (circlePulledForm b) := by
  unfold circlePulledForm
  rw [map_orthogonalSum]

namespace CircleFormTransport

variable {a b}

def sum (T : CircleFormTransport a) (S : CircleFormTransport b) :
    CircleFormTransport (a.orthogonalSum b) := by
  let E := (T.iso.orthogonalSum S.iso).castForms (circleConstant_sum a b).symm (circlePulled_sum a b).symm
  refine ⟨E,?_,?_⟩
  · simp only [E,Isometry.castForms_forward,Isometry.orthogonalSum,fromBlocks_map,T.initialForward,S.initialForward]
    rw [circleBase_sum]
    rfl
  · simp only [E,Isometry.castForms_backward,Isometry.orthogonalSum,fromBlocks_map,T.initialBackward,S.initialBackward]
    rw [circleBase_sum]
    rfl

theorem sum_endpoint (T : CircleFormTransport a) (S : CircleFormTransport b) :
    (T.sum S).endpoint=(T.endpoint.orthogonalSum S.endpoint).castForms (circleBase_sum a b).symm
      (circleBase_sum a b).symm := by
  apply Isometry.eq_of_matrices
  · simp only [endpoint_forward,sum,Isometry.castForms_forward,Isometry.orthogonalSum,fromBlocks_map]
    congr 1
  · simp only [endpoint_backward,sum,Isometry.castForms_backward,Isometry.orthogonalSum,fromBlocks_map]
    congr 1

theorem sum_monodromyClass (T : CircleFormTransport a) (S : CircleFormTransport b)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    (T.sum S).monodromyClass H=T.monodromyClass H+S.monodromyClass H := by
  unfold monodromyClass
  rw [sum_endpoint]
  exact (hermitianTorusClass_cast (T.endpoint.orthogonalSum S.endpoint) (circleBase_sum a b).symm H).symm.trans
    (hermitianTorus_sum _ _ T.endpoint S.endpoint H)

end CircleFormTransport

section Constant

variable (c : HermitianFormData R ι)

theorem circleBase_constant : circleBaseForm (c.map (constantStar LoopCircle R))=c := by
  apply HermitianFormData.ext' <;> ext i j <;> rfl

theorem circleConstant_pulled :
    circleConstantForm (c.map (constantStar LoopCircle R))=
      circlePulledForm (c.map (constantStar LoopCircle R)) := by
  apply HermitianFormData.ext' <;> ext i j t <;> rfl

def circleConstantTransport : CircleFormTransport (c.map (constantStar LoopCircle R)) := by
  let E := (Isometry.refl (circleConstantForm (c.map (constantStar LoopCircle R)))).castForms
    rfl (circleConstant_pulled c)
  refine ⟨E,?_,?_⟩ <;> ext i j <;> rfl

theorem circleConstantTransport_endpoint :
    (circleConstantTransport c).endpoint=Isometry.refl (circleBaseForm (c.map (constantStar LoopCircle R))) := by
  apply Isometry.eq_of_matrices <;> ext i j <;> rfl

theorem circleConstantTransport_monodromy_zero (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    (circleConstantTransport c).monodromyClass H=0 := by
  unfold CircleFormTransport.monodromyClass
  rw [circleConstantTransport_endpoint]
  exact hermitianTorus_id _ H

end Constant
end Novikov
