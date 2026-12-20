module

public import Novikov.LFormationCircleMonodromy
public import Novikov.LFormationHermitianTorusPath
public import Novikov.BottPeriodicity

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval

namespace Novikov.HermitianFormData.Isometry

universe u
variable {R : Type u} [Ring R] [StarRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {a a' : HermitianFormData R ι} {b b' : HermitianFormData R κ}

def castForms (e : a.Isometry b) (ha : a=a') (hb : b=b') : a'.Isometry b' := by
  subst a'
  subst b'
  exact e

@[simp] theorem castForms_forward (e : a.Isometry b) (ha : a=a') (hb : b=b') :
    (e.castForms ha hb).forward=e.forward := by subst a'; subst b'; rfl

@[simp] theorem castForms_backward (e : a.Isometry b) (ha : a=a') (hb : b=b') :
    (e.castForms ha hb).backward=e.backward := by subst a'; subst b'; rfl

theorem eq_of_matrices (e e' : a.Isometry b) (hf : e.forward=e'.forward) (hb : e.backward=e'.backward) :
    e=e' := by cases e; cases e'; simp_all

end Novikov.HermitianFormData.Isometry

namespace Novikov

open BottIndex ProjectiveLFunctor AdditiveAdjoint
open BottPeriodicity

variable {R : Type} [NormedRing R] [StarRing R] [ContinuousStar R]
  {ι : Type} [Fintype ι]

def circlePullbackStar : C(LoopCircle,R)→⋆ₙ+* C(I,R) where
  toFun f := circleInterval f
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def circleBaseForm (a : HermitianFormData C(LoopCircle,R) ι) : HermitianFormData R ι :=
  a.map (evaluationStar LoopCircle R 0)

def circleConstantForm (a : HermitianFormData C(LoopCircle,R) ι) : HermitianFormData C(I,R) ι :=
  (circleBaseForm a).map (constantStar I R)

def circlePulledForm (a : HermitianFormData C(LoopCircle,R) ι) : HermitianFormData C(I,R) ι :=
  a.map circlePullbackStar

theorem circleConstant_eval (a : HermitianFormData C(LoopCircle,R) ι) (t : I) :
    (circleConstantForm a).map (torusEvaluation t)=circleBaseForm a := by
  apply HermitianFormData.ext' <;> ext i j <;> rfl

theorem circlePulled_eval_zero (a : HermitianFormData C(LoopCircle,R) ι) :
    (circlePulledForm a).map (torusEvaluation (0:I))=circleBaseForm a := by
  apply HermitianFormData.ext' <;> ext i j <;> rfl

theorem circlePulled_eval_one (a : HermitianFormData C(LoopCircle,R) ι) :
    (circlePulledForm a).map (torusEvaluation (1:I))=circleBaseForm a := by
  have he (f : C(LoopCircle,R)) : torusEvaluation (1:I) (circlePullbackStar f)=
      evaluationStar LoopCircle R 0 f := circleInterval_one f
  apply HermitianFormData.ext'
  · ext i j
    exact he _
  · ext i j
    exact he _
  · ext i j
    exact he _

structure CircleFormTransport (a : HermitianFormData C(LoopCircle,R) ι) where
  iso : (circleConstantForm a).Isometry (circlePulledForm a)
  initialForward : (iso.forward.map (torusEvaluation (0:I)))=(circleBaseForm a).projection
  initialBackward : (iso.backward.map (torusEvaluation (0:I)))=(circleBaseForm a).projection

namespace CircleFormTransport

variable {a : HermitianFormData C(LoopCircle,R) ι} (T : CircleFormTransport a)

def endpoint : (circleBaseForm a).Isometry (circleBaseForm a) :=
  (T.iso.map (torusEvaluation (1:I))).castForms (circleConstant_eval a 1) (circlePulled_eval_one a)

theorem endpoint_forward : T.endpoint.forward=T.iso.forward.map (torusEvaluation (1:I)) :=
  HermitianFormData.Isometry.castForms_forward _ _ _

theorem endpoint_backward : T.endpoint.backward=T.iso.backward.map (torusEvaluation (1:I)) :=
  HermitianFormData.Isometry.castForms_backward _ _ _

def monodromyClass (H : ProjectiveHomUniqueHalf (C:=RingFree R)) : RingL R 1 :=
  hermitianTorusClass (circleBaseForm a) T.endpoint H

end CircleFormTransport

section CastClass

variable {A : Type} [Ring A] [StarRing A] {a b : HermitianFormData A ι}

theorem hermitianTorusClass_cast (e : a.Isometry a) (h : a=b)
    (H : ProjectiveHomUniqueHalf (C:=RingFree A)) :
    hermitianTorusClass a e H=hermitianTorusClass b (e.castForms h h) H := by subst b; rfl

end CastClass
end Novikov
