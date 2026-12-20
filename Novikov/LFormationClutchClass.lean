module

public import Novikov.LFormationClutchDatum
public import Novikov.LFormationCircleFormSum

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [StarRing R] [ContinuousStar R]
  {d e : Type} [Fintype d] [Fintype e]
  {a : HermitianFormData R d} {b : HermitianFormData R e}
  {U : a.Isometry a} {V : b.Isometry b}

namespace CircleClutchDatum

def witt (D : CircleClutchDatum a U) : Witt C(LoopCircle,R) :=
  Witt.ofData D.form-Witt.ofData (a.map (constantStar LoopCircle R))

variable (D : CircleClutchDatum a U) (C : CircleClutchDatum b V) (E : a.Isometry b)

def baseCompare : (circleBaseForm D.form).Isometry (circleBaseForm C.form) :=
  (D.base.symm.trans E).trans C.base

theorem baseCompare_intertwine (h : E.forward*U.forward=V.forward*E.forward) :
    (D.baseCompare C E).forward*D.transport.endpoint.forward=
      C.transport.endpoint.forward*(D.baseCompare C E).forward := by
  have he : D.base.backward*D.transport.endpoint.forward=U.forward*D.base.backward := by
    calc
      _ = D.base.backward*D.transport.endpoint.forward*(D.base.forward*D.base.backward) := by
        rw [D.base.forward_backward,Matrix.mul_assoc ((D.base.backward)) _ _,D.transport.endpoint.forward_projection]
      _ = D.base.backward*(D.transport.endpoint.forward*D.base.forward)*D.base.backward := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← D.intertwine,← Matrix.mul_assoc D.base.backward,D.base.backward_forward,U.projection_forward]
  change (C.base.forward*(E.forward*D.base.backward))*D.transport.endpoint.forward=
    C.transport.endpoint.forward*(C.base.forward*(E.forward*D.base.backward))
  calc
    _ = C.base.forward*E.forward*(D.base.backward*D.transport.endpoint.forward) := by simp only [Matrix.mul_assoc]
    _ = C.base.forward*(E.forward*U.forward)*D.base.backward := by rw [he]; simp only [Matrix.mul_assoc]
    _ = C.base.forward*(V.forward*E.forward)*D.base.backward := by rw [h]
    _ = (C.base.forward*V.forward)*(E.forward*D.base.backward) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [C.intertwine,Matrix.mul_assoc]

theorem conjugate_witt (h : E.forward*U.forward=V.forward*E.forward) : D.witt=C.witt := by
  rw [witt,witt,Witt.ofData_isometry _ _ (circleClutchIso_of_conjugate D.transport C.transport
    (D.baseCompare C E) (D.baseCompare_intertwine C E h)),
    Witt.ofData_isometry _ _ (E.map (constantStar LoopCircle R))]

theorem witt_eq : ∀ (D C : CircleClutchDatum a U),D.witt=C.witt := by
  intro D C
  apply D.conjugate_witt C (Isometry.refl a)
  exact U.projection_forward.trans U.forward_projection.symm

def constant (a : HermitianFormData R d) : CircleClutchDatum a (Isometry.refl a) :=
  ⟨d,inferInstance,a.map (constantStar LoopCircle R),circleConstantTransport a,
    (Isometry.refl a).castForms rfl (circleBase_constant a).symm,by
      simp only [Isometry.castForms_forward,Isometry.refl,circleConstantTransport_endpoint]
      have h := congrArg HermitianFormData.projection (circleBase_constant a)
      rw [h]⟩

theorem constant_witt (a : HermitianFormData R d) : (constant a).witt=0 := sub_self _

def sum : CircleClutchDatum (a.orthogonalSum b) (U.orthogonalSum V) := by
  let E := (D.base.orthogonalSum C.base).castForms rfl (circleBase_sum D.form C.form).symm
  refine ⟨D.ι⊕C.ι,inferInstance,D.form.orthogonalSum C.form,D.transport.sum C.transport,E,?_⟩
  simp only [E,Isometry.castForms_forward,Isometry.orthogonalSum,CircleFormTransport.sum_endpoint]
  simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,D.intertwine,C.intertwine]

theorem sum_witt : (D.sum C).witt=D.witt+C.witt := by
  unfold witt
  change Witt.ofData (D.form.orthogonalSum C.form)-Witt.ofData ((a.orthogonalSum b).map (constantStar LoopCircle R))=_
  rw [Witt.ofData_sum,map_orthogonalSum,Witt.ofData_sum]
  abel

end CircleClutchDatum

variable [NormedAlgebra ℝ R]

def automorphismClutchWitt (a : HermitianFormData R d) (U : a.Isometry a) : Witt C(LoopCircle,R) :=
  (actualClutchDatum a U).witt

theorem automorphismClutchWitt_eq (D : CircleClutchDatum a U) :
    automorphismClutchWitt a U=D.witt :=
  CircleClutchDatum.witt_eq _ _

theorem automorphismClutchWitt_conj (E : a.Isometry b)
    (h : E.forward*U.forward=V.forward*E.forward) :
    automorphismClutchWitt a U=automorphismClutchWitt b V :=
  (actualClutchDatum a U).conjugate_witt (actualClutchDatum b V) E h

theorem automorphismClutchWitt_identity (a : HermitianFormData R d) :
    automorphismClutchWitt a (Isometry.refl a)=0 :=
  (automorphismClutchWitt_eq (CircleClutchDatum.constant a)).trans (CircleClutchDatum.constant_witt a)

theorem automorphismClutchWitt_sum :
    automorphismClutchWitt (a.orthogonalSum b) (U.orthogonalSum V)=
      automorphismClutchWitt a U+automorphismClutchWitt b V :=
  (automorphismClutchWitt_eq ((actualClutchDatum a U).sum (actualClutchDatum b V))).trans
    ((actualClutchDatum a U).sum_witt (actualClutchDatum b V))

end Novikov
