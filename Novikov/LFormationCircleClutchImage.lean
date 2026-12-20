module

public import Novikov.LFormationCircleMatrixClutch
public import Novikov.LFormationCircleWittMap

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval TensorProduct

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
  [CompleteSpace R] [StarRing R] [StarModule ℝ R] [StarModule ℂ R] [ContinuousStar R]
  {d : Type} [Fintype d]

local instance clutchImageDecidable : DecidableEq (d⊕d) := Classical.decEq _

variable (J : Matrix d d R) (hJ : Jᴴ=J) (hJJ : J*J=1) (x : RelativePair J)

def fullPairingForm : HermitianFormData R d :=
  projectionForm 1 J (Matrix.one_mul _) hJ hJJ (by simp)

def fullPairingUnitary : (fullPairingForm J hJ hJJ).Isometry (fullPairingForm J hJ hJJ) where
  forward := x.u
  backward := x.v
  forward_corner := by simp [fullPairingForm,projectionForm]
  backward_corner := by simp [fullPairingForm,projectionForm]
  backward_forward := x.vu
  forward_backward := x.uv
  preserves_gram := by
    change x.uᴴ*(J*1)*x.u=J*1
    rw [Matrix.mul_one]
    exact x.unitary

omit [NormedAlgebra ℝ R] [NormedAlgebra ℂ R] [CompleteSpace R] [StarModule ℝ R] [StarModule ℂ R] [ContinuousStar R] [Fintype d] in
include hJ in
theorem matrixCircleClutchPairing_star : (matrixCircleClutchPairing J)ᴴ=matrixCircleClutchPairing J := by
  simp [matrixCircleClutchPairing,fromBlocks_conjTranspose,hJ]

omit [NormedAlgebra ℝ R] [NormedAlgebra ℂ R] [CompleteSpace R] [StarRing R] [StarModule ℝ R] [StarModule ℂ R] [ContinuousStar R] in
include hJJ in
theorem matrixCircleClutchPairing_sq : matrixCircleClutchPairing J*matrixCircleClutchPairing J=1 := by
  simp [matrixCircleClutchPairing,fromBlocks_multiply,hJJ]
  ext i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

def matrixClutchForm : HermitianFormData C(LoopCircle,R) (d⊕d) :=
  circleProjectionFormData (matrixCircleClutchProjection J x) (matrixCircleClutchPairing J)
    (matrixCircleClutch_projection_idem J x)
    (matrixCircleClutchPairing_star J hJ)
    (matrixCircleClutchPairing_sq J hJJ)
    (matrixCircleClutch_projection_orthogonal J x)

def matrixClutchReference : HermitianFormData C(LoopCircle,R) d :=
  (fullPairingForm J hJ hJJ).map (constantStar LoopCircle R)

omit [NormedAlgebra ℂ R] [CompleteSpace R] [StarModule ℂ R] in
theorem matrixClutch_base :
    circleBaseForm (matrixClutchForm J hJ hJJ x)=
      (fullPairingForm J hJ hJJ).orthogonalSum (zeroForm (R:=R) d) := by
  have hp : (matrixCircleClutchProjection J x).map (evaluationStar LoopCircle R 0)=
      fromBlocks 1 0 0 0 := by
    rw [matrixCircleClutch_projection_eval,circleClutch_zero,circleFlatTwo_block]
  have hK : ((matrixCircleClutchPairing J).map (constantStar LoopCircle R)).map
      (evaluationStar LoopCircle R 0)=matrixCircleClutchPairing J := rfl
  apply HermitianFormData.ext'
  · exact hp
  · change ((((matrixCircleClutchPairing J).map (constantStar LoopCircle R))*matrixCircleClutchProjection J x).map
        (evaluationStar LoopCircle R 0))=_
    rw [Matrix.map_mul,hp,hK]
    simp [matrixCircleClutchPairing,fromBlocks_multiply,fullPairingForm,projectionForm,orthogonalSum,zeroForm]
  · change ((matrixCircleClutchProjection J x*(matrixCircleClutchPairing J).map (constantStar LoopCircle R)).map
        (evaluationStar LoopCircle R 0))=_
    rw [Matrix.map_mul,hp,hK]
    simp [matrixCircleClutchPairing,fromBlocks_multiply,fullPairingForm,projectionForm,orthogonalSum,zeroForm]

def matrixClutchBaseIso : (fullPairingForm J hJ hJJ).Isometry (circleBaseForm (matrixClutchForm J hJ hJJ x)) :=
  ((sumZero (fullPairingForm J hJ hJJ) d).symm).castForms rfl (matrixClutch_base J hJ hJJ x).symm

def actualMatrixClutchT : CircleFormTransport (matrixClutchForm J hJ hJJ x) :=
  circleProjectionFormTransport (matrixCircleClutchProjection J x) (matrixCircleClutchPairing J)
    (matrixCircleClutch_projection_idem J x) (matrixCircleClutchPairing_star J hJ)
    (matrixCircleClutchPairing_sq J hJJ) (matrixCircleClutch_projection_orthogonal J x)
    (matrixCircleClutchTransport J x)

omit [NormedAlgebra ℂ R] [CompleteSpace R] [StarModule ℂ R] in
set_option backward.isDefEq.respectTransparency false in
theorem actualMatrixClutchT_forward :
    (actualMatrixClutchT J hJ hJJ x).endpoint.forward=fromBlocks x.u 0 0 0 := by
  unfold actualMatrixClutchT
  rw [circleProjectionFormTransport_endpoint_forward,matrixCircleClutch_projection_eval,circleClutch_zero]
  change circleFlatTwo (circleClutchTransport x 1)*circleFlatTwo circleClutchBase=_
  rw [circleClutchTransport_one,circleFlatTwo_block,circleFlatTwo_block,fromBlocks_multiply]
  simp

omit [NormedAlgebra ℂ R] [CompleteSpace R] [StarModule ℂ R] in
theorem actualMatrixClutchT_intertwine :
    (matrixClutchBaseIso J hJ hJJ x).forward*(fullPairingUnitary J hJ hJJ x).forward=
      (actualMatrixClutchT J hJ hJJ x).endpoint.forward*(matrixClutchBaseIso J hJ hJJ x).forward := by
  rw [actualMatrixClutchT_forward]
  simp only [matrixClutchBaseIso,Isometry.castForms_forward]
  change fromRows (1 : Matrix d d R) (0 : Matrix d d R)*x.u=
    fromBlocks x.u (0 : Matrix d d R) (0 : Matrix d d R) (0 : Matrix d d R)*
      fromRows (1 : Matrix d d R) (0 : Matrix d d R)
  simp [fromRows_mul,fromBlocks_mul_fromRows]

omit [NormedAlgebra ℂ R] [CompleteSpace R] [StarModule ℂ R] in
theorem actualMatrixClutchT_class (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    (actualMatrixClutchT J hJ hJJ x).monodromyClass H=
      hermitianTorusClass (fullPairingForm J hJ hJJ) (fullPairingUnitary J hJ hJJ x) H :=
  (hermitianTorus_conj H (matrixClutchBaseIso J hJ hJJ x) (fullPairingUnitary J hJ hJJ x)
    (actualMatrixClutchT J hJ hJJ x).endpoint (actualMatrixClutchT_intertwine J hJ hJJ x)).symm

def matrixClutchDifference : Witt C(LoopCircle,R) :=
  Witt.ofData (matrixClutchForm J hJ hJJ x)-Witt.ofData (matrixClutchReference J hJ hJJ)

omit [NormedAlgebra ℂ R] [CompleteSpace R] [StarModule ℂ R] in
theorem matrixClutchDifference_eval :
    Witt.map (evaluationStar LoopCircle R 0) (matrixClutchDifference J hJ hJJ x)=0 := by
  rw [matrixClutchDifference,map_sub,Witt.map_ofData,Witt.map_ofData]
  apply sub_eq_zero.mpr
  change Witt.ofData (circleBaseForm (matrixClutchForm J hJ hJJ x))=
    Witt.ofData (circleBaseForm (matrixClutchReference J hJ hJJ))
  rw [show circleBaseForm (matrixClutchReference J hJ hJJ)=fullPairingForm J hJ hJJ from
    circleBase_constant _]
  exact Witt.ofData_isometry _ _ (matrixClutchBaseIso J hJ hJJ x).symm

omit [StarModule ℂ R] in
theorem matrixClutchDifference_monodromy
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (H' : ProjectiveHomUniqueHalf (C:=RingFree C(I,R))) :
    circleWittMonodromy H H' (matrixClutchDifference J hJ hJJ x)=
      hermitianTorusClass (fullPairingForm J hJ hJJ) (fullPairingUnitary J hJ hJJ x) H := by
  rw [matrixClutchDifference,map_sub,circleWittMonodromy_ofData,circleWittMonodromy_ofData,
    actualCircleMonodromy_transport H H' (actualMatrixClutchT J hJ hJJ x)]
  have h := actualCircleMonodromy_constant H H' (fullPairingForm J hJ hJJ)
  change actualCircleMonodromy H (matrixClutchReference J hJ hJJ)=0 at h
  rw [h,sub_zero,actualMatrixClutchT_class]

omit [StarModule ℂ R] in
theorem matrixClutch_rational_torus_zero
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (H' : ProjectiveHomUniqueHalf (C:=RingFree C(I,R)))
    (h : (1:ℚ)⊗ₜ[ℤ] matrixClutchDifference J hJ hJJ x=0) :
    (1:ℚ)⊗ₜ[ℤ] hermitianTorusClass (fullPairingForm J hJ hJJ) (fullPairingUnitary J hJ hJJ x) H=0 := by
  have he := congrArg (rationalCircleWittMonodromy H H') h
  rw [map_zero] at he
  change (1:ℚ)⊗ₜ[ℤ] circleWittMonodromy H H' (matrixClutchDifference J hJ hJJ x)=0 at he
  rwa [matrixClutchDifference_monodromy] at he

end Novikov
