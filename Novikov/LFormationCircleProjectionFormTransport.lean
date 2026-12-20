module

public import Novikov.LFormationCircleFormTransport
public import Novikov.LFormationProjectionTransport
public import Novikov.BottStableHomotopy
public import Novikov.MatrixSections

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {d : Type} [Fintype d]

local notation "M" => Matrix d d R

local instance circleProjectionNormTopology : TopologicalSpace M :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing M)))))

local instance circleProjectionContinuousStar : ContinuousStar M := by
  constructor
  apply continuous_matrix
  intro i j
  exact continuous_star.comp (continuous_id.matrix_elem j i)

def circleProjectionFamily (p : Matrix d d C(LoopCircle,R)) : C(LoopCircle,M) :=
  ⟨fun t => p.map (evaluationStar LoopCircle R t),continuous_matrix fun i j => (p i j).continuous⟩

def intervalMatrixSection (u : C(I,M)) : Matrix d d C(I,R) :=
  fun i j=>⟨fun t=>u t i j,u.continuous.matrix_elem i j⟩

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem intervalMatrixSection_eval (u : C(I,M)) (t : I) :
    (intervalMatrixSection u).map (torusEvaluation t)=u t := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [Fintype d] in
theorem intervalMatrix_eval_injective {A B : Matrix d d C(I,R)}
    (h : ∀ t : I,A.map (torusEvaluation t)=B.map (torusEvaluation t)) : A=B := by
  ext i j t
  exact congrFun (congrFun (h t) i) j

variable (p : Matrix d d C(LoopCircle,R)) (J : Matrix d d R)
  (hp : p*p=p)
  (hJ : Jᴴ=J) (hJJ : J*J=1)
  (hpJ : pᴴ*J.map (constantStar LoopCircle R)=J.map (constantStar LoopCircle R)*p)

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
include hp in
theorem circleProjectionFamily_idem :
    circleProjectionFamily p*circleProjectionFamily p=circleProjectionFamily p := by
  apply ContinuousMap.ext
  intro t
  change p.map (evaluationStar LoopCircle R t)*p.map (evaluationStar LoopCircle R t)=_
  rw [← Matrix.map_mul,hp]
  rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
include hpJ in
theorem circleProjectionFamily_orthogonal (t : LoopCircle) :
    star (circleProjectionFamily p t)*J=J*circleProjectionFamily p t := by
  change (p.map (evaluationStar LoopCircle R t))ᴴ*J=J*p.map (evaluationStar LoopCircle R t)
  have h := congrArg (fun X : Matrix d d C(LoopCircle,R) => X.map (evaluationStar LoopCircle R t)) hpJ
  rw [Matrix.map_mul,Matrix.map_mul] at h
  have hstar : pᴴ.map (evaluationStar LoopCircle R t)=(p.map (evaluationStar LoopCircle R t))ᴴ := by
    ext i j
    rfl
  rw [hstar,show (J.map (constantStar LoopCircle R)).map (evaluationStar LoopCircle R t)=J from rfl] at h
  exact h

def circleProjectionFormData : HermitianFormData C(LoopCircle,R) d :=
  projectionForm p (J.map (constantStar LoopCircle R)) hp
    (by rw [← map_conjTranspose,hJ])
    (by rw [← Matrix.map_mul,hJJ,Matrix.map_one _ (map_zero _) (by rfl)])
    hpJ

variable (a : CircleProjectionTransport (circleProjectionFamily p) J)

abbrev circleBaseProjection : Matrix d d C(I,R) :=
  (p.map (evaluationStar LoopCircle R 0)).map (constantStar I R)
abbrev circlePulledProjection : Matrix d d C(I,R) := p.map circlePullbackStar
abbrev circleConstantPairing : Matrix d d C(I,R) := J.map (constantStar I R)

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem circleProjectionForm_constant_isProjection :
    circleConstantForm (circleProjectionFormData p J hp hJ hJJ hpJ)=
      projectionForm (circleBaseProjection p) (circleConstantPairing J)
        (circleConstantForm (circleProjectionFormData p J hp hJ hJJ hpJ)).projection_sq
        (by rw [← map_conjTranspose,hJ])
        (by rw [← Matrix.map_mul,hJJ,Matrix.map_one _ (map_zero _) (by rfl)])
        (by
          apply intervalMatrix_eval_injective
          intro t
          rw [Matrix.map_mul,Matrix.map_mul,map_conjTranspose]
          change (p.map (evaluationStar LoopCircle R 0))ᴴ*J=J*p.map (evaluationStar LoopCircle R 0)
          exact circleProjectionFamily_orthogonal p J hpJ 0) := by
  apply HermitianFormData.ext'
  · rfl
  · change (((J.map (constantStar LoopCircle R))*p).map (evaluationStar LoopCircle R 0)).map (constantStar I R)=_
    rw [Matrix.map_mul,Matrix.map_mul]
    rfl
  · change ((p*(J.map (constantStar LoopCircle R))).map (evaluationStar LoopCircle R 0)).map (constantStar I R)=_
    rw [Matrix.map_mul,Matrix.map_mul]
    rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem circleProjectionForm_pulled_isProjection :
    circlePulledForm (circleProjectionFormData p J hp hJ hJJ hpJ)=
      projectionForm (circlePulledProjection p) (circleConstantPairing J)
        (circlePulledForm (circleProjectionFormData p J hp hJ hJJ hpJ)).projection_sq
        (by rw [← map_conjTranspose,hJ])
        (by rw [← Matrix.map_mul,hJJ,Matrix.map_one _ (map_zero _) (by rfl)])
        (by
          apply intervalMatrix_eval_injective
          intro t
          rw [Matrix.map_mul,Matrix.map_mul,map_conjTranspose]
          change (p.map (evaluationStar LoopCircle R ((t:ℝ):LoopCircle)))ᴴ*J=J*p.map (evaluationStar LoopCircle R ((t:ℝ):LoopCircle))
          exact circleProjectionFamily_orthogonal p J hpJ _) := by
  apply HermitianFormData.ext'
  · rfl
  · change ((J.map (constantStar LoopCircle R))*p).map circlePullbackStar=_
    rw [Matrix.map_mul]
    rfl
  · change (p*(J.map (constantStar LoopCircle R))).map circlePullbackStar=_
    rw [Matrix.map_mul]
    rfl

set_option backward.isDefEq.respectTransparency false in
def circleProjectionFormTransport : CircleFormTransport (circleProjectionFormData p J hp hJ hJJ hpJ) := by
  let P := circleBaseProjection p
  let Q := circlePulledProjection p
  let K₀ := circleConstantPairing J
  let U := intervalMatrixSection a.U
  let V := intervalMatrixSection a.V
  have hU : U*V=1 := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,intervalMatrixSection_eval,intervalMatrixSection_eval]
    rw [Matrix.map_one (torusEvaluation (A:=R) t) (map_zero _) (show torusEvaluation (A:=R) t 1=1 from rfl)]
    exact (a.inverse t).1
  have hV : V*U=1 := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,intervalMatrixSection_eval,intervalMatrixSection_eval]
    rw [Matrix.map_one (torusEvaluation (A:=R) t) (map_zero _) (show torusEvaluation (A:=R) t 1=1 from rfl)]
    exact (a.inverse t).2
  have hUK : Uᴴ*K₀*U=K₀ := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul,HermitianFormData.map_conjTranspose (torusEvaluation t) U,intervalMatrixSection_eval]
    exact a.unitary t
  have hcarry : U*P=Q*U := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul,intervalMatrixSection_eval]
    exact a.carries t
  let F₀ := circleProjectionForm_constant_isProjection p J hp hJ hJJ hpJ
  let F₁ := circleProjectionForm_pulled_isProjection p J hp hJ hJJ hpJ
  have hp₀ : P*P=P := (circleConstantForm (circleProjectionFormData p J hp hJ hJJ hpJ)).projection_sq
  have hq₁ : Q*Q=Q := (circlePulledForm (circleProjectionFormData p J hp hJ hJJ hpJ)).projection_sq
  have hK : K₀ᴴ=K₀ := by
    change (J.map (constantStar I R))ᴴ=J.map (constantStar I R)
    rw [← map_conjTranspose,hJ]
  have hKK : K₀*K₀=1 := by
    change J.map (constantStar I R)*J.map (constantStar I R)=1
    rw [← Matrix.map_mul,hJJ,Matrix.map_one _ (map_zero _) (by rfl)]
  have hpK : Pᴴ*K₀=K₀*P := by
    have h := (circleConstantForm (circleProjectionFormData p J hp hJ hJJ hpJ)).gram_selfAdjoint
    rw [F₀] at h
    change (K₀*P)ᴴ=K₀*P at h
    rwa [conjTranspose_mul,hK] at h
  have hqK : Qᴴ*K₀=K₀*Q := by
    have h := (circlePulledForm (circleProjectionFormData p J hp hJ hJJ hpJ)).gram_selfAdjoint
    rw [F₁] at h
    change (K₀*Q)ᴴ=K₀*Q at h
    rwa [conjTranspose_mul,hK] at h
  let e := (carriedProjectionIsometry P Q K₀ U V hp₀ hq₁ hK hKK hpK hqK hU hV hUK hcarry).castForms F₀.symm F₁.symm
  refine ⟨e,?_,?_⟩
  · simp only [e,Isometry.castForms_forward,carriedProjectionIsometry_forward,Matrix.map_mul,
      ]
    change a.U 0*p.map (evaluationStar LoopCircle R 0)=_
    rw [a.initial,Matrix.one_mul]
    rfl
  · simp only [e,Isometry.castForms_backward,carriedProjectionIsometry_backward,Matrix.map_mul,
      ]
    change p.map (evaluationStar LoopCircle R 0)*a.V 0=_
    have hV₀ : a.V 0=1 := by
      have h := (a.inverse 0).1
      rwa [a.initial,one_mul] at h
    rw [hV₀,Matrix.mul_one]
    rfl

end Novikov
