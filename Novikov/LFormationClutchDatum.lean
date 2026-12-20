module

public import Novikov.LFormationClutchDescend
public import Novikov.LFormationCircleMatrixClutch

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
  {d : Type} [Fintype d]

variable (a : HermitianFormData R d) (E : a.Isometry a)

structure CircleClutchDatum where
  ι : Type
  finite : Fintype ι
  form : @HermitianFormData C(LoopCircle,R) _ _ ι finite
  transport : CircleFormTransport form
  base : a.Isometry (circleBaseForm form)
  intertwine : base.forward*E.forward=transport.endpoint.forward*base.forward

attribute [instance] CircleClutchDatum.finite

local notation "M" => Matrix d d R
local notation "N" => Matrix (Fin 2) (Fin 2) M
local notation "L" => Matrix (d⊕d) (d⊕d) R

local instance clothedMatrixTopology : TopologicalSpace M :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing M)))))

local instance clothedDoubleTopology : TopologicalSpace N :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing N)))))

local instance clothedFlatTopology : TopologicalSpace L :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing L)))))

local instance clothedFlatDecidable : DecidableEq (d⊕d) := Classical.decEq _

def formClutchU : C(I,L) :=
  ⟨fun t=>circleFlatTwo (cancelPair (a.extendForward E) (a.extendBackward E) (intervalReverse t)),
    circleFlatTwo_continuous.comp ((continuous_cancelPair _ _).comp intervalReverse_continuous)⟩
def formClutchV : C(I,L) :=
  ⟨fun t=>circleFlatTwo (cancelPairInv (a.extendForward E) (a.extendBackward E) (intervalReverse t)),
    circleFlatTwo_continuous.comp ((continuous_cancelPairInv _ _).comp intervalReverse_continuous)⟩

omit [ContinuousStar R] in
theorem formClutch_inverse (t : I) :
    formClutchU a E t*formClutchV a E t=1 ∧ formClutchV a E t*formClutchU a E t=1 := by
  have h := cancelPair_inverse _ _ (a.extend_inverse E).1 (a.extend_inverse E).2 (intervalReverse t)
  constructor
  · change circleFlatTwo _*circleFlatTwo _=1
    rw [← map_mul,h.1,map_one]
  · change circleFlatTwo _*circleFlatTwo _=1
    rw [← map_mul,h.2,map_one]

omit [ContinuousStar R] in
theorem formClutchU_zero : formClutchU a E 0=1 := by
  change circleFlatTwo (cancelPair _ _ (intervalReverse 0))=1
  rw [intervalReverse_zero,cancelPair_one _ _ (a.extend_inverse E).1,map_one]

omit [ContinuousStar R] in
theorem formClutchV_zero : formClutchV a E 0=1 := by
  have h := (formClutch_inverse a E 0).1
  rwa [formClutchU_zero,Matrix.one_mul] at h

omit [ContinuousStar R] in
theorem formClutchU_one : formClutchU a E 1=fromBlocks (a.extendForward E) 0 0 (a.extendBackward E) := by
  change circleFlatTwo (cancelPair _ _ (intervalReverse 1))=_
  rw [intervalReverse_one,cancelPair_zero,circleFlatTwo_block]

omit [ContinuousStar R] in
theorem formClutchV_one : formClutchV a E 1=fromBlocks (a.extendBackward E) 0 0 (a.extendForward E) := by
  have h := (formClutch_inverse a E 1).1
  rw [formClutchU_one] at h
  have hi : fromBlocks (a.extendBackward E) 0 0 (a.extendForward E)*
      fromBlocks (a.extendForward E) 0 0 (a.extendBackward E)=1 := by
    simp [fromBlocks_multiply,(a.extend_inverse E).1,(a.extend_inverse E).2]
    ext i j
    by_cases e : i=j <;> simp [Matrix.one_apply,e]
  calc
    _ = (fromBlocks (a.extendBackward E) 0 0 (a.extendForward E)*
      fromBlocks (a.extendForward E) 0 0 (a.extendBackward E))*formClutchV a E 1 := by rw [hi,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,h,Matrix.mul_one]

abbrev formClutchBase : HermitianFormData R (d⊕d) :=
  a.orthogonalSum (zeroForm (R:=R) d)

def formClutchIntervalU : Matrix (d⊕d) (d⊕d) C(I,R) :=
  fun i j=>⟨fun t=>formClutchU a E t i j,(formClutchU a E).continuous.matrix_elem i j⟩

def formClutchIntervalV : Matrix (d⊕d) (d⊕d) C(I,R) :=
  fun i j=>⟨fun t=>formClutchV a E t i j,(formClutchV a E).continuous.matrix_elem i j⟩

theorem formClutchInterval_inverse :
    formClutchIntervalV a E*formClutchIntervalU a E=1 := by
  apply intervalMatrix_eval_injective
  intro t
  rw [Matrix.map_mul,Matrix.map_one (torusEvaluation (A:=R) t) (map_zero _) (by rfl)]
  exact (formClutch_inverse a E t).2

def formClutchIntervalPushed : HermitianFormData C(I,R) (d⊕d) :=
  pushByInverse ((formClutchBase a).map (constantStar I R))
    (formClutchIntervalU a E) (formClutchIntervalV a E) (formClutchInterval_inverse a E)

theorem formClutchInterval_eval (t : I) :
    (formClutchIntervalPushed a E).map (torusEvaluation t)=
      pushByInverse (formClutchBase a) (formClutchU a E t) (formClutchV a E t) (formClutch_inverse a E t).2 := by
  apply HermitianFormData.ext'
  · change (((formClutchIntervalU a E)*((formClutchBase a).projection.map (constantStar I R))*
      formClutchIntervalV a E).map (torusEvaluation t))=_
    rw [Matrix.map_mul,Matrix.map_mul,circle_eval_constant_matrix]
    rfl
  · change (((formClutchIntervalV a E)ᴴ*((formClutchBase a).gram.map (constantStar I R))*
      formClutchIntervalV a E).map (torusEvaluation t))=_
    rw [Matrix.map_mul,Matrix.map_mul,HermitianFormData.map_conjTranspose (torusEvaluation t) (formClutchIntervalV a E),circle_eval_constant_matrix]
    rfl
  · change (((formClutchIntervalU a E)*((formClutchBase a).inverse.map (constantStar I R))*
      (formClutchIntervalU a E)ᴴ).map (torusEvaluation t))=_
    rw [Matrix.map_mul,Matrix.map_mul,HermitianFormData.map_conjTranspose (torusEvaluation t) (formClutchIntervalU a E),circle_eval_constant_matrix]
    rfl

theorem formClutchInterval_zero : (formClutchIntervalPushed a E).map (torusEvaluation (0:I))=formClutchBase a := by
  rw [formClutchInterval_eval]
  apply HermitianFormData.ext'
  · change formClutchU a E 0*(formClutchBase a).projection*formClutchV a E 0=_
    rw [formClutchU_zero,formClutchV_zero,Matrix.one_mul,Matrix.mul_one]
  · change (formClutchV a E 0)ᴴ*(formClutchBase a).gram*formClutchV a E 0=_
    rw [formClutchV_zero,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  · change formClutchU a E 0*(formClutchBase a).inverse*(formClutchU a E 0)ᴴ=_
    rw [formClutchU_zero,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem formClutchInterval_one : (formClutchIntervalPushed a E).map (torusEvaluation (1:I))=formClutchBase a := by
  rw [formClutchInterval_eval]
  have he := a.extend_push E
  apply eq_of_projection_gram
  · change formClutchU a E 1*(formClutchBase a).projection*formClutchV a E 1=_
    rw [formClutchU_one,formClutchV_one]
    have hp := congrArg HermitianFormData.projection he
    simp [formClutchBase,orthogonalSum,zeroForm,fromBlocks_multiply]
    exact hp
  · change (formClutchV a E 1)ᴴ*(formClutchBase a).gram*formClutchV a E 1=_
    rw [formClutchV_one]
    have hg := congrArg HermitianFormData.gram he
    simp [formClutchBase,orthogonalSum,zeroForm,fromBlocks_conjTranspose,fromBlocks_multiply]
    exact hg

def automorphismCircleForm : HermitianFormData C(LoopCircle,R) (d⊕d) :=
  descendCircleForm (formClutchIntervalPushed a E)
    ((formClutchInterval_zero a E).trans (formClutchInterval_one a E).symm)

theorem automorphismCircleForm_base : circleBaseForm (automorphismCircleForm a E)=formClutchBase a :=
  (descendCircleForm_base _ _).trans (formClutchInterval_zero a E)

theorem automorphismCircleForm_pull : circlePulledForm (automorphismCircleForm a E)=formClutchIntervalPushed a E :=
  descendCircleForm_pullback _ _

def automorphismCircleTransport : CircleFormTransport (automorphismCircleForm a E) := by
  let F : ((formClutchBase a).map (constantStar I R)).Isometry (formClutchIntervalPushed a E) :=
    pushByInverseIso ((formClutchBase a).map (constantStar I R))
    (formClutchIntervalU a E) (formClutchIntervalV a E) (formClutchInterval_inverse a E)
  have hB : (formClutchBase a).map (constantStar I R)=circleConstantForm (automorphismCircleForm a E) :=
    congrArg (fun F : HermitianFormData R (d⊕d)=>F.map (constantStar I R)) (automorphismCircleForm_base a E).symm
  let I₀ := F.castForms hB (automorphismCircleForm_pull a E).symm
  refine ⟨I₀,?_,?_⟩
  · change (F.castForms hB (automorphismCircleForm_pull a E).symm).forward.map (torusEvaluation (0:I))=_
    have hf := Isometry.castForms_forward F hB (automorphismCircleForm_pull a E).symm
    refine (congrArg (fun (m : Matrix (d⊕d) (d⊕d) C(I,R)) => m.map (torusEvaluation (0:I))) hf).trans ?_
    change (formClutchIntervalU a E*((formClutchBase a).projection.map (constantStar I R))).map (torusEvaluation (0:I))=_
    rw [Matrix.map_mul,circle_eval_constant_matrix,automorphismCircleForm_base]
    change formClutchU a E 0*(formClutchBase a).projection=_
    rw [formClutchU_zero,Matrix.one_mul]
  · change (F.castForms hB (automorphismCircleForm_pull a E).symm).backward.map (torusEvaluation (0:I))=_
    have hf := Isometry.castForms_backward F hB (automorphismCircleForm_pull a E).symm
    refine (congrArg (fun (m : Matrix (d⊕d) (d⊕d) C(I,R)) => m.map (torusEvaluation (0:I))) hf).trans ?_
    change (((formClutchBase a).projection.map (constantStar I R))*formClutchIntervalV a E).map (torusEvaluation (0:I))=_
    rw [Matrix.map_mul,circle_eval_constant_matrix,automorphismCircleForm_base]
    change (formClutchBase a).projection*formClutchV a E 0=_
    rw [formClutchV_zero,Matrix.mul_one]

theorem automorphismCircleTransport_forward :
    (automorphismCircleTransport a E).iso.forward=
      formClutchIntervalU a E*((formClutchBase a).projection.map (constantStar I R)) := by
  let F : ((formClutchBase a).map (constantStar I R)).Isometry (formClutchIntervalPushed a E) :=
    pushByInverseIso ((formClutchBase a).map (constantStar I R))
      (formClutchIntervalU a E) (formClutchIntervalV a E) (formClutchInterval_inverse a E)
  have hB : (formClutchBase a).map (constantStar I R)=circleConstantForm (automorphismCircleForm a E) :=
    congrArg (fun F : HermitianFormData R (d⊕d)=>F.map (constantStar I R)) (automorphismCircleForm_base a E).symm
  exact Isometry.castForms_forward F hB (automorphismCircleForm_pull a E).symm

theorem automorphismCircleTransport_endpoint :
    (automorphismCircleTransport a E).endpoint.forward=fromBlocks E.forward 0 0 0 := by
  rw [CircleFormTransport.endpoint_forward,automorphismCircleTransport_forward]
  rw [Matrix.map_mul,circle_eval_constant_matrix]
  change formClutchU a E 1*(formClutchBase a).projection=_
  rw [formClutchU_one]
  simp [formClutchBase,orthogonalSum,zeroForm,fromBlocks_multiply,extendForward_projection]

def automorphismCircleBaseIso : a.Isometry (circleBaseForm (automorphismCircleForm a E)) :=
  ((sumZero a d).symm).castForms rfl (automorphismCircleForm_base a E).symm

theorem automorphismCircleIntertwine :
    (automorphismCircleBaseIso a E).forward*E.forward=
      (automorphismCircleTransport a E).endpoint.forward*(automorphismCircleBaseIso a E).forward := by
  rw [automorphismCircleTransport_endpoint]
  simp only [automorphismCircleBaseIso,Isometry.castForms_forward]
  change fromRows a.projection (0:Matrix d d R)*E.forward=
    fromBlocks E.forward 0 0 (0:Matrix d d R)*fromRows a.projection (0:Matrix d d R)
  simp [fromRows_mul,fromBlocks_mul_fromRows,E.projection_forward,E.forward_projection]

def actualClutchDatum : CircleClutchDatum a E :=
  ⟨d⊕d,inferInstance,automorphismCircleForm a E,automorphismCircleTransport a E,
    automorphismCircleBaseIso a E,automorphismCircleIntertwine a E⟩

end Novikov
