module

public import Novikov.LFormationCircleProjectionEndpoint
public import Novikov.LFormationCircleCommuting
public import Novikov.LFormationHyperbolicMonodromy
public import Novikov.BottClutchPath

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {ι : Type} [Fintype ι]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [Fintype ι] in
theorem circle_hyperbolic_projection_eval (p : Matrix ι ι C(LoopCircle,R)) (t : LoopCircle) :
    (BottIndex.hyperbolicProjection p).map (evaluationStar LoopCircle R t)=
      BottIndex.hyperbolicProjection (p.map (evaluationStar LoopCircle R t)) := by
  unfold BottIndex.hyperbolicProjection
  rw [fromBlocks_map]
  congr 1

set_option backward.isDefEq.respectTransparency false in
theorem exists_hyperbolicCircleTransport_zero (p : Matrix ι ι C(LoopCircle,R)) (hp : p*p=p)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    ∃ T : CircleFormTransport (HermitianFormData.hyperbolic p hp),T.monodromyClass H=0 := by
  let J : Matrix (ι⊕ι) (ι⊕ι) R := freeHyperbolicPairing
  let : DecidableEq (ι⊕ι) := Classical.decEq _
  let B := BottIndex.hyperbolicProjection p
  have hB : B*B=B := hyperbolicProjection_sq p hp
  have hJ : Jᴴ=J := freeHyperbolicPairing_star
  have hJJ : J*J=1 := by
    unfold J
    simp [freeHyperbolicPairing,fromBlocks_multiply]
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  have hJconst : J.map (constantStar LoopCircle R)=
      (freeHyperbolicPairing : Matrix (ι⊕ι) (ι⊕ι) C(LoopCircle,R)) :=
    map_freeHyperbolicPairing (constantStar LoopCircle R) rfl
  have hBJ : Bᴴ*J.map (constantStar LoopCircle R)=J.map (constantStar LoopCircle R)*B := by
    rw [hJconst]
    exact hyperbolicProjection_orth p
  have hform : circleProjectionFormData B J hB hJ hJJ hBJ=HermitianFormData.hyperbolic p hp := by
    apply HermitianFormData.ext'
    · rfl
    · change J.map (constantStar LoopCircle R)*B=(HermitianFormData.hyperbolic p hp).gram
      rw [hJconst]
      simp [B,BottIndex.hyperbolicProjection,freeHyperbolicPairing,HermitianFormData.hyperbolic,fromBlocks_multiply]
    · change B*J.map (constantStar LoopCircle R)=(HermitianFormData.hyperbolic p hp).inverse
      rw [hJconst]
      simp [B,BottIndex.hyperbolicProjection,freeHyperbolicPairing,HermitianFormData.hyperbolic,fromBlocks_multiply]
  have hE (t : LoopCircle) : Commute (firstBlock : Matrix (ι⊕ι) (ι⊕ι) R) (circleProjectionFamily B t) := by
    change Commute firstBlock ((BottIndex.hyperbolicProjection p).map (evaluationStar LoopCircle R t))
    rw [circle_hyperbolic_projection_eval]
    exact hyperbolicProjection_commute _
  obtain ⟨T,hT⟩ := exists_circleProjectionTransport_commuting (circleProjectionFamily B) J firstBlock
    (circleProjectionFamily_idem B hB) (circleProjectionFamily_orthogonal B J hBJ) hE
  let S := (circleProjectionFormTransport B J hB hJ hJJ hBJ T).castForm hform
  refine ⟨S,?_⟩
  let p₀ := p.map (evaluationStar LoopCircle R 0)
  have hp₀ : p₀*p₀=p₀ := by rw [← Matrix.map_mul,hp]
  have hbase : circleBaseForm (HermitianFormData.hyperbolic p hp)=HermitianFormData.hyperbolic p₀ hp₀ := by
    unfold circleBaseForm
    rw [map_hyperbolic]
  let U := S.endpoint.castForms hbase hbase
  have hF : Commute (firstBlock : Matrix (ι⊕ι) (ι⊕ι) R) U.forward := by
    rw [Isometry.castForms_forward]
    rw [show S.endpoint.forward=T.U 1*(B.map (evaluationStar LoopCircle R 0)) from
      (CircleFormTransport.castForm_endpoint_forward _ _).trans
        (circleProjectionFormTransport_endpoint_forward B J hB hJ hJJ hBJ T)]
    exact (hT 1).mul_right (hE 0)
  have hG : Commute (firstBlock : Matrix (ι⊕ι) (ι⊕ι) R) U.backward := by
    rw [Isometry.castForms_backward]
    rw [show S.endpoint.backward=(B.map (evaluationStar LoopCircle R 0))*T.V 1 from
      (CircleFormTransport.castForm_endpoint_backward _ _).trans
        (circleProjectionFormTransport_endpoint_backward B J hB hJ hJJ hBJ T)]
    exact (hE 0).mul_right (T.commute_inverse 1 (hT 1))
  exact (hermitianTorusClass_cast S.endpoint hbase H).trans
    (hermitianTorus_hyperbolic_block_zero p₀ hp₀ U (commute_firstBlock hF) (commute_firstBlock hG) H)

end Novikov
