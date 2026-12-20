module

public import Novikov.LFormationClutchClass
public import Novikov.BanachMilnor

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData Banach

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
  {d : Type} [Fintype d] (p : Matrix d d R) (hp : p*p=p) (E : IdempotentIsomorphism p p)

local notation "M" => Matrix d d R
local notation "N" => Matrix (Fin 2) (Fin 2) M
local notation "L" => Matrix (d⊕d) (d⊕d) R

local instance projClutchMatrixTopology : TopologicalSpace M :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing M)))))

local instance projClutchDoubleTopology : TopologicalSpace N :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing N)))))

local instance projClutchFlatTopology : TopologicalSpace L :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing L)))))

local instance projClutchFlatDecidable : DecidableEq (d⊕d) := Classical.decEq _

abbrev projClutchForward : M := E.forward+(1-p)
abbrev projClutchBackward : M := E.backward+(1-p)

omit [NormedAlgebra ℝ R] in
include hp in
theorem projClutch_inverse :
    projClutchForward p E*projClutchBackward p E=1 ∧ projClutchBackward p E*projClutchForward p E=1 := by
  constructor <;>
    simp only [projClutchForward,projClutchBackward,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,E.forward_left,E.forward_right,E.backward_left,E.backward_right,
      E.forward_backward,E.backward_forward,hp,sub_self,add_zero] <;> abel

def projClutchU : C(I,L) :=
  ⟨fun t=>circleFlatTwo (cancelPair (projClutchForward p E) (projClutchBackward p E) (intervalReverse t)),
    circleFlatTwo_continuous.comp ((continuous_cancelPair _ _).comp intervalReverse_continuous)⟩

def projClutchV : C(I,L) :=
  ⟨fun t=>circleFlatTwo (cancelPairInv (projClutchForward p E) (projClutchBackward p E) (intervalReverse t)),
    circleFlatTwo_continuous.comp ((continuous_cancelPairInv _ _).comp intervalReverse_continuous)⟩

include hp in
theorem projClutchUV (t : I) :
    projClutchU p E t*projClutchV p E t=1 ∧ projClutchV p E t*projClutchU p E t=1 := by
  have h := cancelPair_inverse _ _ (projClutch_inverse p hp E).1 (projClutch_inverse p hp E).2 (intervalReverse t)
  constructor
  · change circleFlatTwo _*circleFlatTwo _=1
    rw [← map_mul,h.1,map_one]
  · change circleFlatTwo _*circleFlatTwo _=1
    rw [← map_mul,h.2,map_one]

include hp in
theorem projClutchU_zero : projClutchU p E 0=1 := by
  change circleFlatTwo (cancelPair _ _ (intervalReverse 0))=1
  rw [intervalReverse_zero,cancelPair_one _ _ (projClutch_inverse p hp E).1,map_one]

include hp in
theorem projClutchV_zero : projClutchV p E 0=1 := by
  have h := (projClutchUV p hp E 0).1
  rwa [projClutchU_zero p hp E,Matrix.one_mul] at h

theorem projClutchU_one : projClutchU p E 1=fromBlocks (projClutchForward p E) 0 0 (projClutchBackward p E) := by
  change circleFlatTwo (cancelPair _ _ (intervalReverse 1))=_
  rw [intervalReverse_one,cancelPair_zero,circleFlatTwo_block]

include hp in
theorem projClutchV_one : projClutchV p E 1=fromBlocks (projClutchBackward p E) 0 0 (projClutchForward p E) := by
  have h := (projClutchUV p hp E 1).1
  rw [projClutchU_one] at h
  have hi : fromBlocks (projClutchBackward p E) 0 0 (projClutchForward p E)*
      fromBlocks (projClutchForward p E) 0 0 (projClutchBackward p E)=1 := by
    simp [fromBlocks_multiply,(projClutch_inverse p hp E).1,(projClutch_inverse p hp E).2]
    ext i j
    by_cases e : i=j <;> simp [Matrix.one_apply,e]
  calc
    _ = (fromBlocks (projClutchBackward p E) 0 0 (projClutchForward p E)*
      fromBlocks (projClutchForward p E) 0 0 (projClutchBackward p E))*projClutchV p E 1 := by rw [hi,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,h,Matrix.mul_one]

abbrev projClutchP : L := fromBlocks p 0 0 0

omit [NormedAlgebra ℝ R] in
include hp in
theorem projClutchP_sq : projClutchP p*projClutchP p=projClutchP p := by
  simp [projClutchP,fromBlocks_multiply,hp]

def projClutchInterval : C(I,L) :=
  ⟨fun t=>projClutchU p E t*projClutchP p*projClutchV p E t,
    ((projClutchU p E).continuous.mul continuous_const).mul (projClutchV p E).continuous⟩

include hp in
theorem projClutchInterval_zero : projClutchInterval p E 0=projClutchP p := by
  change projClutchU p E 0*projClutchP p*projClutchV p E 0=_
  rw [projClutchU_zero p hp E,projClutchV_zero p hp E,Matrix.one_mul,Matrix.mul_one]

include hp in
theorem projClutchInterval_one : projClutchInterval p E 1=projClutchP p := by
  change projClutchU p E 1*projClutchP p*projClutchV p E 1=_
  rw [projClutchU_one,projClutchV_one p hp E]
  simp [projClutchP,fromBlocks_multiply,projClutchForward,projClutchBackward,Matrix.mul_add,Matrix.add_mul,
    Matrix.sub_mul,Matrix.mul_sub,E.forward_right,hp,E.forward_backward]

def projClutchCircle : Matrix (d⊕d) (d⊕d) C(LoopCircle,R) :=
  fun i j=>descendLoop ⟨fun t=>projClutchInterval p E t i j,(projClutchInterval p E).continuous.matrix_elem i j⟩
    (congrFun (congrFun ((projClutchInterval_zero p hp E).trans (projClutchInterval_one p hp E).symm) i) j)

theorem projClutchCircle_eval [StarRing R] [ContinuousStar R] (t : I) :
    (projClutchCircle p hp E).map (evaluationStar LoopCircle R ((t:ℝ):LoopCircle))=projClutchInterval p E t := by
  ext i j
  let f : C(I,R) := ⟨fun s => projClutchInterval p E s i j,
    (projClutchInterval p E).continuous.matrix_elem i j⟩
  have h : f 0=f 1 :=
    congrFun (congrFun ((projClutchInterval_zero p hp E).trans (projClutchInterval_one p hp E).symm) i) j
  exact descendLoop_apply f h t

include hp in
theorem projClutchInterval_sq (t : I) :
    projClutchInterval p E t*projClutchInterval p E t=projClutchInterval p E t := by
  change (projClutchU p E t*projClutchP p*projClutchV p E t)*
    (projClutchU p E t*projClutchP p*projClutchV p E t)=_
  calc
    _ = projClutchU p E t*projClutchP p*(projClutchV p E t*projClutchU p E t)*projClutchP p*projClutchV p E t := by noncomm_ring
    _ = projClutchU p E t*projClutchP p*projClutchV p E t := by
      rw [(projClutchUV p hp E t).2,Matrix.mul_one,
        Matrix.mul_assoc (projClutchU p E t) (projClutchP p) (projClutchP p),projClutchP_sq p hp]

variable [StarRing R] [ContinuousStar R]

theorem projClutchCircle_sq : projClutchCircle p hp E*projClutchCircle p hp E=projClutchCircle p hp E := by
  apply Matrix.ext
  intro i j
  apply ContinuousMap.ext
  intro t
  obtain ⟨s,rfl⟩ := loopCircle_surjective t
  have h : ((projClutchCircle p hp E*projClutchCircle p hp E).map
        (evaluationStar LoopCircle R ((s:ℝ):LoopCircle)))=
      (projClutchCircle p hp E).map (evaluationStar LoopCircle R ((s:ℝ):LoopCircle)) := by
    rw [Matrix.map_mul,projClutchCircle_eval,projClutchInterval_sq p hp E]
  exact congrFun (congrFun h i) j

def hyperbolicIdempotentIso {X Y : Type} [Fintype X] [Fintype Y]
    {a : Matrix X X R} {b : Matrix Y Y R} (ha : a*a=a) (hb : b*b=b)
    (u : IdempotentIsomorphism a b) :
    (HermitianFormData.hyperbolic a ha).Isometry (HermitianFormData.hyperbolic b hb) where
  forward := fromBlocks u.forward 0 0 u.backwardᴴ
  backward := fromBlocks u.backward 0 0 u.forwardᴴ
  forward_corner := by
    simp [HermitianFormData.hyperbolic,fromBlocks_multiply,← conjTranspose_mul,
      u.forward_left,u.forward_right,u.backward_left,u.backward_right]
  backward_corner := by
    simp [HermitianFormData.hyperbolic,fromBlocks_multiply,← conjTranspose_mul,
      u.forward_left,u.forward_right,u.backward_left,u.backward_right]
  backward_forward := by
    simp [HermitianFormData.hyperbolic,fromBlocks_multiply,← conjTranspose_mul,
      u.backward_forward]
  forward_backward := by
    simp [HermitianFormData.hyperbolic,fromBlocks_multiply,← conjTranspose_mul,
      u.forward_backward]
  preserves_gram := by
    simp [HermitianFormData.hyperbolic,fromBlocks_conjTranspose,fromBlocks_multiply,
      ← conjTranspose_mul,u.backward_forward,u.forward_left,u.backward_right]

def projClutchPadIso : IdempotentIsomorphism p (projClutchP p) where
  forward := fromRows p 0
  backward := fromCols p 0
  forward_left := by simp [projClutchP,fromBlocks_mul_fromRows,hp]
  forward_right := by simp [fromRows_mul,hp]
  backward_left := by simp [mul_fromCols,hp]
  backward_right := by simp [projClutchP,fromCols_mul_fromBlocks,hp]
  backward_forward := by simp [fromCols_mul_fromRows,hp]
  forward_backward := by
    rw [fromRows_mul_fromCols,hp]
    simp only [projClutchP,Matrix.mul_zero,Matrix.zero_mul]

theorem projClutchCircle_pull_eval (t : I) :
    ((projClutchCircle p hp E).map circlePullbackStar).map (torusEvaluation t)=
      projClutchInterval p E t := by
  change (projClutchCircle p hp E).map (evaluationStar LoopCircle R ((t:ℝ):LoopCircle))=_
  exact projClutchCircle_eval p hp E t

theorem projClutchCircle_base :
    (projClutchCircle p hp E).map (evaluationStar LoopCircle R 0)=projClutchP p := by
  have h := projClutchCircle_eval p hp E (0:I)
  rw [projClutchInterval_zero p hp E] at h
  exact h

def projClutchTransportIso :
    IdempotentIsomorphism ((projClutchP p).map (constantStar I R))
      ((projClutchCircle p hp E).map circlePullbackStar) where
  forward := intervalMatrixSection (projClutchU p E)*(projClutchP p).map (constantStar I R)
  backward := (projClutchP p).map (constantStar I R)*intervalMatrixSection (projClutchV p E)
  forward_left := by
    apply intervalMatrix_eval_injective
    intro t
    simp only [Matrix.map_mul,circle_eval_constant_matrix,projClutchCircle_pull_eval,intervalMatrixSection_eval]
    change (projClutchU p E t*projClutchP p*projClutchV p E t)*
      (projClutchU p E t*projClutchP p)=_
    rw [show (projClutchU p E t*projClutchP p*projClutchV p E t)*(projClutchU p E t*projClutchP p)=projClutchU p E t*projClutchP p*(projClutchV p E t*projClutchU p E t)*projClutchP p by noncomm_ring,
      (projClutchUV p hp E t).2,Matrix.mul_one,Matrix.mul_assoc,projClutchP_sq p hp]
  forward_right := by rw [Matrix.mul_assoc,← Matrix.map_mul,projClutchP_sq p hp]
  backward_left := by rw [← Matrix.mul_assoc,← Matrix.map_mul,projClutchP_sq p hp]
  backward_right := by
    apply intervalMatrix_eval_injective
    intro t
    simp only [Matrix.map_mul,circle_eval_constant_matrix,projClutchCircle_pull_eval,intervalMatrixSection_eval]
    change (projClutchP p*projClutchV p E t)*(projClutchU p E t*projClutchP p*projClutchV p E t)=_
    rw [show (projClutchP p*projClutchV p E t)*(projClutchU p E t*projClutchP p*projClutchV p E t)=projClutchP p*(projClutchV p E t*projClutchU p E t)*projClutchP p*projClutchV p E t by noncomm_ring,
      (projClutchUV p hp E t).2,Matrix.mul_one,projClutchP_sq p hp]
  backward_forward := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,circle_eval_constant_matrix]
    change (projClutchP p*projClutchV p E t)*(projClutchU p E t*projClutchP p)=projClutchP p
    rw [show (projClutchP p*projClutchV p E t)*(projClutchU p E t*projClutchP p)=projClutchP p*(projClutchV p E t*projClutchU p E t)*projClutchP p by noncomm_ring,
      (projClutchUV p hp E t).2,Matrix.mul_one,projClutchP_sq p hp]
  forward_backward := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,circle_eval_constant_matrix,projClutchCircle_pull_eval]
    change (projClutchU p E t*projClutchP p)*(projClutchP p*projClutchV p E t)=
      projClutchU p E t*projClutchP p*projClutchV p E t
    rw [show (projClutchU p E t*projClutchP p)*(projClutchP p*projClutchV p E t)=projClutchU p E t*(projClutchP p*projClutchP p)*projClutchV p E t by noncomm_ring,
      projClutchP_sq p hp]

theorem projClutchTransportIso_forward_eval (t : I) :
    (projClutchTransportIso p hp E).forward.map (torusEvaluation t)=projClutchU p E t*projClutchP p := by
  change (intervalMatrixSection (projClutchU p E)*(projClutchP p).map (constantStar I R)).map (torusEvaluation t)=_
  rw [Matrix.map_mul,circle_eval_constant_matrix,intervalMatrixSection_eval]

theorem projClutchTransportIso_backward_eval (t : I) :
    (projClutchTransportIso p hp E).backward.map (torusEvaluation t)=projClutchP p*projClutchV p E t := by
  change ((projClutchP p).map (constantStar I R)*intervalMatrixSection (projClutchV p E)).map (torusEvaluation t)=_
  rw [Matrix.map_mul,circle_eval_constant_matrix,intervalMatrixSection_eval]

abbrev projClutchHyperbolicForm :=
  HermitianFormData.hyperbolic (projClutchCircle p hp E) (projClutchCircle_sq p hp E)

theorem projClutchHyperbolic_base :
    circleBaseForm (projClutchHyperbolicForm p hp E)=
      HermitianFormData.hyperbolic (projClutchP p) (projClutchP_sq p hp) := by
  unfold circleBaseForm projClutchHyperbolicForm
  rw [map_hyperbolic]
  apply HermitianFormData.ext' <;>
    simp only [HermitianFormData.hyperbolic,projClutchCircle_base p hp E]

def projClutchHyperbolicTransport : CircleFormTransport (projClutchHyperbolicForm p hp E) := by
  let e := projClutchTransportIso p hp E
  let a := (projClutchP p).map (constantStar I R)
  let b := (projClutchCircle p hp E).map circlePullbackStar
  have ha : a*a=a := by rw [← Matrix.map_mul,projClutchP_sq p hp]
  have hb : b*b=b := by rw [← Matrix.map_mul,projClutchCircle_sq p hp E]
  let u := hyperbolicIdempotentIso ha hb e
  have hA : circleConstantForm (projClutchHyperbolicForm p hp E)=
      HermitianFormData.hyperbolic a ha := by
    rw [circleConstantForm,projClutchHyperbolic_base,map_hyperbolic]
  have hB : circlePulledForm (projClutchHyperbolicForm p hp E)=
      HermitianFormData.hyperbolic b hb := by rw [circlePulledForm,projClutchHyperbolicForm,map_hyperbolic]
  refine ⟨u.castForms hA.symm hB.symm,?_,?_⟩
  · have he := Isometry.castForms_forward u hA.symm hB.symm
    refine (congrArg (fun (m : Matrix ((d⊕d)⊕(d⊕d)) ((d⊕d)⊕(d⊕d)) C(I,R)) =>
      m.map (torusEvaluation (0:I))) he).trans ?_
    change (fromBlocks e.forward 0 0 e.backwardᴴ).map (torusEvaluation (0:I))=_
    rw [fromBlocks_map,HermitianFormData.map_conjTranspose (torusEvaluation (0:I)) e.backward,
      projClutchHyperbolic_base,show e.forward.map (torusEvaluation (0:I))=_ from projClutchTransportIso_forward_eval p hp E 0,
      show e.backward.map (torusEvaluation (0:I))=_ from projClutchTransportIso_backward_eval p hp E 0,
      projClutchU_zero p hp E,projClutchV_zero p hp E,Matrix.one_mul,Matrix.mul_one]
    simp only [HermitianFormData.hyperbolic,Matrix.map_zero _ (map_zero _)]
  · have he := Isometry.castForms_backward u hA.symm hB.symm
    refine (congrArg (fun (m : Matrix ((d⊕d)⊕(d⊕d)) ((d⊕d)⊕(d⊕d)) C(I,R)) =>
      m.map (torusEvaluation (0:I))) he).trans ?_
    change (fromBlocks e.backward 0 0 e.forwardᴴ).map (torusEvaluation (0:I))=_
    rw [fromBlocks_map,HermitianFormData.map_conjTranspose (torusEvaluation (0:I)) e.forward,
      projClutchHyperbolic_base,show e.forward.map (torusEvaluation (0:I))=_ from projClutchTransportIso_forward_eval p hp E 0,
      show e.backward.map (torusEvaluation (0:I))=_ from projClutchTransportIso_backward_eval p hp E 0,
      projClutchU_zero p hp E,projClutchV_zero p hp E,Matrix.one_mul,Matrix.mul_one]
    simp only [HermitianFormData.hyperbolic,Matrix.map_zero _ (map_zero _)]

theorem projClutchHyperbolic_iso_forward :
    (projClutchHyperbolicTransport p hp E).iso.forward=
      fromBlocks (projClutchTransportIso p hp E).forward 0 0 (projClutchTransportIso p hp E).backwardᴴ := by
  let e := projClutchTransportIso p hp E
  let a := (projClutchP p).map (constantStar I R)
  let b := (projClutchCircle p hp E).map circlePullbackStar
  have ha : a*a=a := by rw [← Matrix.map_mul,projClutchP_sq p hp]
  have hb : b*b=b := by rw [← Matrix.map_mul,projClutchCircle_sq p hp E]
  let u := hyperbolicIdempotentIso ha hb e
  have hA : circleConstantForm (projClutchHyperbolicForm p hp E)=
      HermitianFormData.hyperbolic a ha := by
    rw [circleConstantForm,projClutchHyperbolic_base,map_hyperbolic]
  have hB : circlePulledForm (projClutchHyperbolicForm p hp E)=
      HermitianFormData.hyperbolic b hb := by rw [circlePulledForm,projClutchHyperbolicForm,map_hyperbolic]
  exact Isometry.castForms_forward u hA.symm hB.symm

theorem projClutchHyperbolic_endpoint :
    (projClutchHyperbolicTransport p hp E).endpoint.forward=
      fromBlocks (fromBlocks E.forward 0 0 0) 0 0 (fromBlocks E.backwardᴴ 0 0 0) := by
  rw [CircleFormTransport.endpoint_forward,projClutchHyperbolic_iso_forward,fromBlocks_map,
    HermitianFormData.map_conjTranspose (torusEvaluation (1:I)) (projClutchTransportIso p hp E).backward,
    projClutchTransportIso_forward_eval,projClutchTransportIso_backward_eval,projClutchU_one,projClutchV_one p hp E]
  simp [projClutchP,projClutchForward,projClutchBackward,fromBlocks_multiply,fromBlocks_conjTranspose,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,E.forward_right,E.backward_left,hp]

def hyperbolicProjectiveClutchDatum : CircleClutchDatum (HermitianFormData.hyperbolic p hp)
    (hyperbolicIdempotentIso hp hp E) := by
  let b := hyperbolicIdempotentIso hp (projClutchP_sq p hp) (projClutchPadIso p hp)
  let B := b.castForms rfl (projClutchHyperbolic_base p hp E).symm
  refine ⟨(d⊕d)⊕(d⊕d),inferInstance,projClutchHyperbolicForm p hp E,
      projClutchHyperbolicTransport p hp E,B,?_⟩
  rw [Isometry.castForms_forward,projClutchHyperbolic_endpoint]
  change fromBlocks (fromRows p 0) 0 0 (fromCols p 0)ᴴ*
      fromBlocks E.forward 0 0 E.backwardᴴ=
    fromBlocks (fromBlocks E.forward 0 0 0) 0 0 (fromBlocks E.backwardᴴ 0 0 0)*
      fromBlocks (fromRows p 0) 0 0 (fromCols p 0)ᴴ
  simp [fromBlocks_multiply,fromRows_mul,fromBlocks_mul_fromRows,
    conjTranspose_fromCols_eq_fromRows_conjTranspose,← conjTranspose_mul,
    E.forward_left,E.forward_right,E.backward_left,E.backward_right]

theorem automorphismClutchWitt_hyperbolic (u : IdempotentIsomorphism p p) :
    automorphismClutchWitt (HermitianFormData.hyperbolic p hp) (hyperbolicIdempotentIso hp hp u)=0 := by
  rw [automorphismClutchWitt_eq (hyperbolicProjectiveClutchDatum p hp u)]
  change Witt.ofData (projClutchHyperbolicForm p hp u)-
      Witt.ofData ((HermitianFormData.hyperbolic p hp).map (constantStar LoopCircle R))=0
  rw [projClutchHyperbolicForm,Witt.ofData_hyperbolic,map_hyperbolic,Witt.ofData_hyperbolic,sub_self]

end Novikov
