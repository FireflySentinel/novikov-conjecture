module

public import Novikov.LFormationProjectiveClutchWittSum
public import Novikov.LFormationTorusUnitary

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive Matrix
open scoped Classical Matrix unitInterval TensorProduct

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData ProjectiveLFunctor AdditiveAdjoint

section Negative

variable {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]
  {ι κ : Type} [Fintype ι] [Fintype κ]

def HermitianFormData.Isometry.negateForms {a : HermitianFormData R ι} {b : HermitianFormData R κ}
    (U : a.Isometry b) : a.negative.Isometry b.negative where
  forward := U.forward
  backward := U.backward
  forward_corner := U.forward_corner
  backward_corner := U.backward_corner
  backward_forward := U.backward_forward
  forward_backward := U.forward_backward
  preserves_gram := by
    change U.forwardᴴ*(-b.gram)*U.forward= -a.gram
    rw [Matrix.mul_neg,Matrix.neg_mul,U.preserves_gram]

@[simp] theorem HermitianFormData.map_negative (f : R →⋆ₙ+* S) (a : HermitianFormData R ι) :
    a.negative.map f=(a.map f).negative := by
  apply HermitianFormData.ext'
  · rfl
  · ext i j
    exact map_neg f (a.gram i j)
  · ext i j
    exact map_neg f (a.inverse i j)

end Negative

section CircleNegative

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
    {ι : Type} [Fintype ι]

omit [NormedAlgebra ℝ R] in
theorem circleBaseForm_negative (a : HermitianFormData C(LoopCircle,R) ι) :
    circleBaseForm a.negative=(circleBaseForm a).negative :=
  HermitianFormData.map_negative _ _

omit [NormedAlgebra ℝ R] in
theorem circleConstantForm_negative (a : HermitianFormData C(LoopCircle,R) ι) :
    circleConstantForm a.negative=(circleConstantForm a).negative := by
  unfold circleConstantForm
  rw [circleBaseForm_negative,HermitianFormData.map_negative]

omit [NormedAlgebra ℝ R] in
theorem circlePulledForm_negative (a : HermitianFormData C(LoopCircle,R) ι) :
    circlePulledForm a.negative=(circlePulledForm a).negative :=
  HermitianFormData.map_negative _ _

def CircleFormTransport.negateForms {a : HermitianFormData C(LoopCircle,R) ι}
    (T : CircleFormTransport a) : CircleFormTransport a.negative := by
  let S := T.iso.negateForms.castForms (circleConstantForm_negative a).symm
    (circlePulledForm_negative a).symm
  refine ⟨S,?_,?_⟩
  · simp only [S,Isometry.castForms_forward,Isometry.negateForms,T.initialForward]
    all_goals rfl
  · simp only [S,Isometry.castForms_backward,Isometry.negateForms,T.initialBackward]
    all_goals rfl

omit [NormedAlgebra ℝ R] in
theorem CircleFormTransport.negateForms_endpoint_forward {a : HermitianFormData C(LoopCircle,R) ι}
    (T : CircleFormTransport a) :
    T.negateForms.endpoint.forward=T.endpoint.forward := by
  simp only [CircleFormTransport.endpoint_forward,CircleFormTransport.negateForms,
    Isometry.castForms_forward,Isometry.negateForms]

def CircleClutchDatum.negateForms {a : HermitianFormData R ι} {U : a.Isometry a}
    (D : CircleClutchDatum a U) : CircleClutchDatum a.negative U.negateForms where
  ι := D.ι
  finite := D.finite
  form := D.form.negative
  transport := D.transport.negateForms
  base := D.base.negateForms.castForms rfl (circleBaseForm_negative D.form).symm
  intertwine := by
    simp only [Isometry.castForms_forward,Isometry.negateForms,
      CircleFormTransport.negateForms_endpoint_forward]
    exact D.intertwine

variable [StarModule ℝ R]

theorem automorphismClutchWitt_negative (a : HermitianFormData R ι) (U : a.Isometry a) :
    automorphismClutchWitt a.negative U.negateForms= -automorphismClutchWitt a U := by
  let D := actualClutchDatum a U
  rw [automorphismClutchWitt_eq D.negateForms,automorphismClutchWitt_eq D]
  change Witt.ofData D.form.negative-Witt.ofData (a.negative.map (constantStar LoopCircle R))=
    -(Witt.ofData D.form-Witt.ofData (a.map (constantStar LoopCircle R)))
  rw [HermitianFormData.map_negative,Witt.ofData_negative,Witt.ofData_negative]
  abel

end CircleNegative

section ProjectiveNegative

variable {R : Type} [Ring R] [StarRing R]

local notation "d" => ringAdjoint R

theorem projectivePairingForm_negative {P : Karoubi (RingFree R)}
    (J : projectiveDualObj d P≅P) (hJ : pairingTranspose d J.hom=J.hom) :
    projectivePairingForm (negativeProjectivePairing J) (negativeProjectivePairing_symmetric J hJ)=
      (projectivePairingForm J hJ).negative := by
  apply HermitianFormData.ext'
  · rfl
  · rfl
  · rfl

theorem negativeProjectivePairing_isometry {P : Karoubi (RingFree R)} (J : projectiveDualObj d P≅P)
    (U : P≅P) (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom) :
    projectiveAdjoint d U.hom≫(negativeProjectivePairing J).hom≫U.hom=
      (negativeProjectivePairing J).hom := by
  change projectiveAdjoint d U.hom≫(-J.hom)≫U.hom= -J.hom
  rw [neg_comp,comp_neg,hU]

end ProjectiveNegative

section ProjectiveClutchNegative

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
  [StarModule ℝ R]

local notation "d" => ringAdjoint R

theorem projectiveAutomorphismClutch_negative {P : Karoubi (RingFree R)}
    (J : projectiveDualObj d P≅P) (hJ : pairingTranspose d J.hom=J.hom)
    (U : P≅P) (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom) :
    projectiveAutomorphismClutch (negativeProjectivePairing J) (negativeProjectivePairing_symmetric J hJ)
      U (negativeProjectivePairing_isometry J U hU)= -projectiveAutomorphismClutch J hJ U hU := by
  let a := projectivePairingForm J hJ
  let b := projectivePairingForm (negativeProjectivePairing J) (negativeProjectivePairing_symmetric J hJ)
  let u := projectivePairingFormIso J hJ J hJ U hU
  let v := projectivePairingFormIso (negativeProjectivePairing J) (negativeProjectivePairing_symmetric J hJ)
    (negativeProjectivePairing J) (negativeProjectivePairing_symmetric J hJ) U
    (negativeProjectivePairing_isometry J U hU)
  let h := projectivePairingForm_negative J hJ
  let e := (Isometry.refl a.negative).castForms h.symm rfl
  have hconj : e.forward*v.forward=u.negateForms.forward*e.forward := by
    simp only [e,Isometry.castForms_forward,Isometry.refl,Isometry.negateForms]
    change a.projection*u.forward=u.forward*a.projection
    rw [u.projection_forward,u.forward_projection]
  change automorphismClutchWitt b v= -automorphismClutchWitt a u
  exact (automorphismClutchWitt_conj e hconj).trans (automorphismClutchWitt_negative a u)

end ProjectiveClutchNegative

section HyperbolicSign

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [StarRing R] [ContinuousStar R] [StarModule ℝ R]

local notation "d" => ringAdjoint R

theorem formationHyperbolicClutch_sign
    (P : Karoubi (RingFree R)) (U V : formationHyperbolicObject d P≅formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V)
    (hUV : U.hom≫(formationSignIso P).hom=(formationSignIso P).hom≫V.hom) :
    formationHyperbolicClutch P U hU= -formationHyperbolicClutch P V hV := by
  let J := formationHyperbolicPairingIso d P
  let K := negativeProjectivePairing J
  have hJhom : J.hom=formationHyperbolicPairing d P := formationHyperbolicPairingIso_hom d P
  have hJ : pairingTranspose d J.hom=J.hom := by
    rw [hJhom,formationHyperbolicPairing_symmetric]
  let hK := negativeProjectivePairing_symmetric J hJ
  have hU' : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom := by
    rw [hJhom]
    exact hU
  have hV' : projectiveAdjoint d V.hom≫J.hom≫V.hom=J.hom := by
    rw [hJhom]
    exact hV
  let hV'' := negativeProjectivePairing_isometry J V hV'
  have hT : projectiveAdjoint d (formationSignIso P).hom≫J.hom≫(formationSignIso P).hom=K.hom := by
    change projectiveAdjoint d (formationSignIso P).hom≫J.hom≫(formationSignIso P).hom= -J.hom
    rw [hJhom]
    exact formationSignIso_pairing P
  have hc := projectiveAutomorphismClutch_conj J hJ K hK (formationSignIso P) hT U hU' V hV'' hUV
  change projectiveAutomorphismClutch J hJ U hU'= -projectiveAutomorphismClutch J hJ V hV'
  exact hc.trans (projectiveAutomorphismClutch_negative J hJ V hV')

theorem formationHyperbolicClutch_sign_rational_zero
    (P : Karoubi (RingFree R)) (U V : formationHyperbolicObject d P≅formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V)
    (hUV : U.hom≫(formationSignIso P).hom=(formationSignIso P).hom≫V.hom)
    (hc : formationHyperbolicClutch P V hV=formationHyperbolicClutch P U hU) :
    (1:ℚ)⊗ₜ[ℤ] formationHyperbolicClutch P U hU=0 := by
  let w := formationHyperbolicClutch P U hU
  have h : w= -w := (formationHyperbolicClutch_sign P U V hU hV hUV).trans (congrArg Neg.neg hc)
  have hh : w+w=0 := calc
    w+w = w+(-w) := congrArg (fun x => w+x) h
    _ = 0 := add_neg_cancel _
  have h₂ : (1:ℚ)⊗ₜ[ℤ](w+w)=0 := by rw [hh,TensorProduct.tmul_zero]
  rw [TensorProduct.tmul_add,← TensorProduct.add_tmul] at h₂
  have he := congrArg (TensorProduct.map ((1/2:ℚ)•(LinearMap.id : ℚ→ₗ[ℤ]ℚ))
    (LinearMap.id : Witt C(LoopCircle,R)→ₗ[ℤ] Witt C(LoopCircle,R))) h₂
  rw [map_zero,TensorProduct.map_tmul,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.id_apply] at he
  norm_num [smul_eq_mul] at he
  exact he

end HyperbolicSign

end Novikov
