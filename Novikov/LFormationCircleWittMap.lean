module

public import Novikov.LFormationCircleFormExistence
public import Novikov.LFormationCircleFormSum
public import Novikov.LFormationCircleHyperbolic

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval TensorProduct

namespace Novikov

open BottIndex BottPeriodicity ProjectiveLFunctor AdditiveAdjoint HermitianFormData

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
  [CompleteSpace R] [StarRing R] [StarModule ℝ R] [ContinuousStar R]

variable (H : ProjectiveHomUniqueHalf (C:=RingFree R))
  (H' : ProjectiveHomUniqueHalf (C:=RingFree C(I,R)))

def actualCircleMonodromy {ι : Type} [Fintype ι] (a : HermitianFormData C(LoopCircle,R) ι) :
    RingL R 1 :=
  (Classical.choice (exists_circleFormTransport a)).monodromyClass H

include H' in
theorem actualCircleMonodromy_transport {ι : Type} [Fintype ι] {a : HermitianFormData C(LoopCircle,R) ι}
    (T : CircleFormTransport a) :
    actualCircleMonodromy H a=T.monodromyClass H :=
  circleFormTransport_class_compare _ T (Isometry.refl a) H H'

include H' in
theorem actualCircleMonodromy_isometry {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : HermitianFormData C(LoopCircle,R) ι} {b : HermitianFormData C(LoopCircle,R) κ}
    (e : a.Isometry b) :
    actualCircleMonodromy H a=actualCircleMonodromy H b :=
  circleFormTransport_class_compare _ _ e H H'

include H' in
theorem actualCircleMonodromy_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : HermitianFormData C(LoopCircle,R) ι) (b : HermitianFormData C(LoopCircle,R) κ) :
    actualCircleMonodromy H (a.orthogonalSum b)=actualCircleMonodromy H a+actualCircleMonodromy H b := by
  let T := Classical.choice (exists_circleFormTransport a)
  let S := Classical.choice (exists_circleFormTransport b)
  rw [actualCircleMonodromy_transport H H' (T.sum S),CircleFormTransport.sum_monodromyClass]
  rfl

include H' in
theorem actualCircleMonodromy_hyperbolic {ι : Type} [Fintype ι] (p : Matrix ι ι C(LoopCircle,R)) (hp : p*p=p) :
    actualCircleMonodromy H (HermitianFormData.hyperbolic p hp)=0 := by
  obtain ⟨T,hT⟩ := exists_hyperbolicCircleTransport_zero p hp H
  exact (actualCircleMonodromy_transport H H' T).trans hT

include H' in
theorem actualCircleMonodromy_constant {ι : Type} [Fintype ι] (a : HermitianFormData R ι) :
    actualCircleMonodromy H (a.map (constantStar LoopCircle R))=0 :=
  (actualCircleMonodromy_transport H H' (circleConstantTransport a)).trans
    (circleConstantTransport_monodromy_zero a H)

def circleWittMonodromy : Witt C(LoopCircle,R)→+RingL R 1 :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun b : HermitianForm C(LoopCircle,R) =>
    actualCircleMonodromy H b.data)) (by
      apply (AddSubgroup.closure_le _).mpr
      intro y hy
      change HermitianForm.WittRelation C(LoopCircle,R) y at hy
      cases hy with
      | isometry a b h =>
        change FreeAbelianGroup.lift _ (a.generator-b.generator)=0
        rw [map_sub,HermitianForm.generator,HermitianForm.generator,FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of,actualCircleMonodromy_isometry H H' h,sub_self]
      | sum a b c h =>
        change FreeAbelianGroup.lift _ (c.generator-a.generator-b.generator)=0
        simp only [map_sub,HermitianForm.generator,FreeAbelianGroup.lift_apply_of]
        rw [← actualCircleMonodromy_isometry H H' h,actualCircleMonodromy_sum H H',add_sub_cancel_left,sub_self]
      | hyperbolic b n p hp h =>
        change FreeAbelianGroup.lift _ b.generator=0
        rw [HermitianForm.generator,FreeAbelianGroup.lift_apply_of,← actualCircleMonodromy_isometry H H' h,
          actualCircleMonodromy_hyperbolic H H'])

theorem circleWittMonodromy_of (b : HermitianForm C(LoopCircle,R)) :
    circleWittMonodromy H H' (Witt.of b)=actualCircleMonodromy H b.data :=
  FreeAbelianGroup.lift_apply_of _ _

theorem circleWittMonodromy_ofData {ι : Type} [Fintype ι] (a : HermitianFormData C(LoopCircle,R) ι) :
    circleWittMonodromy H H' (Witt.ofData a)=actualCircleMonodromy H a := by
  rw [Witt.ofData,circleWittMonodromy_of]
  exact actualCircleMonodromy_isometry H H' (a.reindexIsometry (Fintype.equivFin ι)).symm

theorem circleWittMonodromy_const (b : Witt R) :
    circleWittMonodromy H H' (Witt.map (constantStar LoopCircle R) b)=0 := by
  have h : (circleWittMonodromy H H').comp (Witt.map (constantStar LoopCircle R))=0 := by
    apply Witt.hom_ext
    intro a
    rw [AddMonoidHom.comp_apply,Witt.map_of,circleWittMonodromy_of]
    exact actualCircleMonodromy_constant H H' a.data
  exact DFunLike.congr_fun h b

def rationalCircleWittMonodromy : RationalWitt C(LoopCircle,R)→ₗ[ℤ] (ℚ⊗[ℤ] RingL R 1) :=
  TensorProduct.map (LinearMap.id : ℚ→ₗ[ℤ]ℚ) (circleWittMonodromy H H').toIntLinearMap

end Novikov
