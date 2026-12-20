module

public import Novikov.LFormationClutchClass

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [StarRing R] [ContinuousStar R]
  {d : Type} [Fintype d]
  {a : HermitianFormData R d} {U V : a.Isometry a}

variable (D : CircleClutchDatum a U)
  (G : (a.map (constantStar I R)).Isometry (a.map (constantStar I R)))
  (h0 : G.forward.map (torusEvaluation (0:I))=U.forward)
  (h1 : G.forward.map (torusEvaluation (1:I))=V.forward)

def clutchPathAdjust : (circleConstantForm D.form).Isometry (circleConstantForm D.form) :=
  (((((D.base.symm.map (constantStar I R)).trans G).trans
      (U.symm.map (constantStar I R))).trans (D.base.map (constantStar I R))))

include h0 in
theorem clutchPathAdjust_forward_zero :
    (clutchPathAdjust D G).forward.map (torusEvaluation (0:I))=(circleBaseForm D.form).projection := by
  simp only [clutchPathAdjust,Isometry.trans,Isometry.symm,Isometry.map,Matrix.map_mul,circle_eval_constant_matrix,h0]
  change D.base.forward*(U.backward*(U.forward*D.base.backward))=_
  rw [← Matrix.mul_assoc U.backward,U.backward_forward,D.base.projection_backward,D.base.forward_backward]

include h0 in
theorem clutchPathAdjust_backward_zero :
    (clutchPathAdjust D G).backward.map (torusEvaluation (0:I))=(circleBaseForm D.form).projection := by
  let X := ((clutchPathAdjust D G).map (torusEvaluation (0:I))).castForms
    (circleConstant_eval D.form 0) (circleConstant_eval D.form 0)
  have he : X.forward=(circleBaseForm D.form).projection :=
    (Isometry.castForms_forward _ _ _).trans (clutchPathAdjust_forward_zero D G h0)
  have h := X.forward_backward
  rw [he,X.projection_backward] at h
  exact (Isometry.castForms_backward _ _ _).symm.trans h

def clutchPathTransport : CircleFormTransport D.form := by
  let J := (clutchPathAdjust D G).trans D.transport.iso
  refine ⟨J,?_,?_⟩
  · simp only [J,Isometry.trans,Matrix.map_mul,clutchPathAdjust_forward_zero D G h0,D.transport.initialForward,
      (circleBaseForm D.form).projection_sq]
  · simp only [J,Isometry.trans,Matrix.map_mul,clutchPathAdjust_backward_zero D G h0,D.transport.initialBackward,
      (circleBaseForm D.form).projection_sq]

include h1 in
theorem clutchPathTransport_endpoint :
    D.base.forward*V.forward=(clutchPathTransport D G h0).endpoint.forward*D.base.forward := by
  rw [(clutchPathTransport D G h0).endpoint_forward]
  simp only [clutchPathTransport,Isometry.trans,Matrix.map_mul,clutchPathAdjust,Isometry.symm,
    Isometry.map,circle_eval_constant_matrix,h1]
  rw [← D.transport.endpoint_forward]
  calc
    _ = (D.base.forward*U.forward)*(U.backward*(V.forward*(D.base.backward*D.base.forward))) := by
      symm
      rw [D.base.backward_forward,V.forward_projection]
      calc
        _ = (D.base.forward*(U.forward*U.backward))*V.forward := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [U.forward_backward,D.base.forward_projection]
    _ = _ := by rw [D.intertwine]; simp only [Matrix.mul_assoc]

def pathClutchDatum : CircleClutchDatum a V :=
  ⟨D.ι,D.finite,D.form,clutchPathTransport D G h0,D.base,clutchPathTransport_endpoint D G h0 h1⟩

variable [NormedAlgebra ℝ R]

include D h0 h1 in
theorem automorphismClutchWitt_homotopy :
    automorphismClutchWitt a U=automorphismClutchWitt a V :=
  (automorphismClutchWitt_eq D).trans
    ((automorphismClutchWitt_eq (pathClutchDatum D G h0 h1)).symm)

end Novikov
