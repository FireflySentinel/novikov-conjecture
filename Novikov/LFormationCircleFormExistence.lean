module

public import Novikov.LFormationCircleFormCompare
public import Novikov.LFormationCircleProjectionFormTransport

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {a : HermitianFormData C(LoopCircle,R) ι} {b : HermitianFormData C(LoopCircle,R) κ}

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
def transportCircleForm (S : CircleFormTransport b) (e : a.Isometry b) : CircleFormTransport a := by
  let E := circleBaseIso e
  let F : (circlePulledForm a).Isometry (circlePulledForm b) := e.map (circlePullbackStar (R:=R))
  let T := ((E.map (constantStar I R)).trans S.iso).trans F.symm
  refine ⟨T,?_,?_⟩
  · simp only [T,F,Isometry.trans,Isometry.map,Isometry.symm,Matrix.map_mul,
      circle_eval_constant_matrix,circle_eval_pull_zero_matrix,S.initialForward]
    change E.backward*((circleBaseForm b).projection*E.forward)=_
    rw [E.projection_forward,E.backward_forward]
  · simp only [T,F,Isometry.trans,Isometry.map,Isometry.symm,Matrix.map_mul,
      circle_eval_constant_matrix,circle_eval_pull_zero_matrix,S.initialBackward]
    change E.backward*(circleBaseForm b).projection*E.forward=_
    rw [E.backward_projection,E.backward_forward]

set_option backward.isDefEq.respectTransparency false in
theorem exists_circleFormTransport (a : HermitianFormData C(LoopCircle,R) ι) :
    Nonempty (CircleFormTransport a) := by
  obtain ⟨p,hp,hpJ,⟨e⟩⟩ := a.exists_freeProjection
  let b := projectionForm p freeHyperbolicPairing hp freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ
  have e₀ : a.Isometry b := e
  let J : Matrix (ι⊕ι) (ι⊕ι) R := freeHyperbolicPairing
  let : DecidableEq (ι⊕ι) := Classical.decEq _
  have hJ : Jᴴ=J := freeHyperbolicPairing_star
  have hJJ : J*J=1 := by
    unfold J
    simp [freeHyperbolicPairing,fromBlocks_multiply]
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  have hJconst : J.map (constantStar LoopCircle R)=
      (freeHyperbolicPairing : Matrix (ι⊕ι) (ι⊕ι) C(LoopCircle,R)) :=
    map_freeHyperbolicPairing (constantStar LoopCircle R) rfl
  have hpJ' : pᴴ*J.map (constantStar LoopCircle R)=J.map (constantStar LoopCircle R)*p := by
    rw [hJconst]
    exact hpJ
  have h : b=
      circleProjectionFormData p J hp hJ hJJ hpJ' := by
    apply HermitianFormData.ext'
    · rfl
    · change freeHyperbolicPairing*p=J.map (constantStar LoopCircle R)*p
      rw [hJconst]
    · change p*freeHyperbolicPairing=p*J.map (constantStar LoopCircle R)
      rw [hJconst]
  let f := e₀.castForms rfl h
  obtain ⟨T⟩ := exists_circleProjectionTransport (circleProjectionFamily p) J
    (circleProjectionFamily_idem p hp) (circleProjectionFamily_orthogonal p J hpJ')
  exact ⟨transportCircleForm (circleProjectionFormTransport p J hp hJ hJJ hpJ' T) f⟩

end Novikov
