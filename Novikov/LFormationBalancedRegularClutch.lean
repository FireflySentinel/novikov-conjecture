module

public import Novikov.LFormationClutchSign
public import Novikov.LFormationBalancedClutch
public import Novikov.LFormationTorusCayley
public import Novikov.FormationRegularBasis

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

namespace Novikov

open ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation BottIndex

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R]
    [StarModule ℝ R] [ContinuousStar R]

local notation "d" => ringAdjoint R
local notation "Hyp" => formationHyperbolicObject d
local notation "Dual" => projectiveDualObj d

set_option backward.isDefEq.respectTransparency false in
theorem balancedFormationClutch_regular_row_zero
    {P : Karoubi (RingFree R)} (a : SplitFormation d P (Dual P))
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (r : Dual P⟶P)
    (hr : a.differential≫r≫a.differential=a.differential)
    (hb : a.pairing≫r≫a.differential=0) :
    (1:ℚ)⊗ₜ[ℤ] balancedFormationClutch a H=0 := by
  let f := a.differential
  let b := a.pairing
  let e := r≫f
  have he : e≫e=e := by
    change (r≫f)≫(r≫f)=r≫f
    rw [Category.assoc,hr]
  have hf : f≫e=f := hr
  have hbe : b≫e=0 := hb
  let k : Dual P⟶Dual P := 𝟙 _-e-e
  have hkk : k≫k=𝟙 (Dual P) := by
    dsimp only [k]
    simp only [sub_comp,comp_sub,Category.id_comp,Category.comp_id,he]
    abel
  have hkf : f≫k= -f := by
    dsimp only [k]
    simp only [comp_sub,Category.comp_id,hf]
    abel
  have hkb : b≫k=b := by
    dsimp only [k]
    simp only [comp_sub,Category.comp_id,hbe,sub_zero]
  let K : Dual P≅Dual P := ⟨k,k,hkk,hkk⟩
  let U := a.unitaryIso H
  let hU := a.unitaryIso_pairing H
  let T := formationSignIso P
  let V := T.symm≪≫U≪≫T
  let J := formationHyperbolicPairing d P
  have hTinverse : T.inv=T.hom := rfl
  have hT : projectiveAdjoint d T.inv≫J≫T.inv= -J := by
    rw [hTinverse]
    exact formationSignIso_pairing P
  have hUNeg : projectiveAdjoint d U.hom≫(-J)≫U.hom= -J := by
    rw [neg_comp,comp_neg]
    exact congrArg Neg.neg hU
  have hV : IsFormationIsometry d V :=
    formConjugate_preserve J (-J) T.symm U hT hUNeg
  have hUV : U.hom≫T.hom=T.hom≫V.hom := by
    change U.hom≫T.hom=T.hom≫T.inv≫U.hom≫T.hom
    rw [Iso.hom_inv_id_assoc]
  let D := formationDiagonalIso d (formationDiagonalFromCorner d K)
  let hD := formationDiagonalIso_isometry d (formationDiagonalFromCorner d K)
  have hDfst : D.hom≫biprod.fst=biprod.fst≫K.hom := by
    change biprod.map (projectiveAdjoint d (formationDiagonalFromCorner d K).hom)
      (formationDiagonalFromCorner d K).inv≫biprod.fst=_
    rw [biprod.map_fst,formationDiagonalFromCorner_adjoint]
  have hTfst : T.hom≫(biprod.fst : Hyp P⟶Dual P)=biprod.fst := by
    change biprod.map (𝟙 (Dual P)) (-𝟙 P)≫biprod.fst=_
    rw [biprod.map_fst,Category.comp_id]
  have hTleft : (biprod.inl : Dual P⟶Hyp P)≫T.inv=biprod.inl := by
    change biprod.inl≫biprod.map (𝟙 (Dual P)) (-𝟙 P)=_
    rw [biprod.inl_map,Category.id_comp]
  have hTright : (biprod.inr : P⟶Hyp P)≫T.inv= -biprod.inr := by
    change biprod.inr≫biprod.map (𝟙 (Dual P)) (-𝟙 P)=_
    rw [biprod.inr_map,neg_comp,Category.id_comp]
  have hrowU : U.hom≫(biprod.fst : Hyp P⟶Dual P)=a.projection := unitaryIso_row a H
  have hrowV : formationUnitaryRow d P V=T.inv≫a.projection := by
    change (T.inv≫U.hom≫T.hom)≫biprod.fst=_
    simp only [Category.assoc,hTfst,hrowU]
  have hrowUD : formationUnitaryRow d P (U≪≫D)=a.projection≫K.hom := by
    change (U.hom≫D.hom)≫biprod.fst=_
    rw [Category.assoc,hDfst,← Category.assoc,hrowU]
  have hrow : T.inv≫a.projection=a.projection≫K.hom := by
    have hl : (biprod.inl : Dual P⟶Hyp P)≫a.projection=b := biprod.inl_desc _ _
    have hr' : (biprod.inr : P⟶Hyp P)≫a.projection=f := biprod.inr_desc _ _
    apply biprod.hom_ext'
    · calc
        _ = ((biprod.inl : Dual P⟶Hyp P)≫T.inv)≫a.projection := by
          simp only [Category.assoc]
        _ = b := by rw [hTleft,hl]
        _ = b≫K.hom := hkb.symm
        _ = _ := by rw [← Category.assoc,hl]
    · calc
        _ = ((biprod.inr : P⟶Hyp P)≫T.inv)≫a.projection := by
          simp only [Category.assoc]
        _ = -f := by rw [hTright,neg_comp,hr']
        _ = f≫K.hom := hkf.symm
        _ = _ := by rw [← Category.assoc,hr']
  have hUD := formationIsometry_comp d U D hU hD
  have hc : formationHyperbolicClutch P V hV=formationHyperbolicClutch P U hU := by
    have hh := formationHyperbolicClutch_row V (U≪≫D) hV hUD
      (hrowV.trans (hrow.trans hrowUD.symm))
    rw [formationHyperbolicClutch_comp U D hU hD hUD,
      formationHyperbolicClutch_diagonal_zero P (formationDiagonalFromCorner d K),add_zero] at hh
    exact hh
  exact formationHyperbolicClutch_sign_rational_zero P U V hU hV hUV hc

set_option backward.isDefEq.respectTransparency false in
theorem balancedFormationClutch_regular_rational_zero
    {P : Karoubi (RingFree R)} (a : SplitFormation d P (Dual P))
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (r : Dual P⟶P)
    (hr : a.differential≫r≫a.differential=a.differential) :
    (1:ℚ)⊗ₜ[ℤ] balancedFormationClutch a H=0 := by
  obtain ⟨c,hc,hR⟩ := exists_formationRegularUpperShear d a r hr
  let x := a.changeAmbient (formationUpperIso d c) (formationUpperIso_isometry d c hc)
  have hxf : x.differential=a.differential := by
    change (a.changeAmbient _ _).differential=a.differential
    rw [SplitFormation.changeAmbient_f,← Category.assoc,formationUpperIso_right]
    exact biprod.inr_desc _ _
  have hxb : x.pairing=a.pairing+c≫a.differential := by
    change (a.changeAmbient _ _).pairing=_
    rw [SplitFormation.changeAmbient_b,← Category.assoc,formationUpperIso_left,add_comp,Category.assoc]
    change biprod.inl≫formationProjection d a.differential a.pairing+
      c≫biprod.inr≫formationProjection d a.differential a.pairing=_
    unfold formationProjection
    rw [biprod.inl_desc,biprod.inr_desc]
  have hxr : x.differential≫r≫x.differential=x.differential := by rw [hxf]; exact hr
  have hbr : x.pairing≫r≫x.differential=0 := by rw [hxb,hxf]; exact hR
  have hzero := balancedFormationClutch_regular_row_zero x H r hxr hbr
  rw [show balancedFormationClutch x H=balancedFormationClutch a H from
    balancedFormationClutch_upper a H c hc] at hzero
  exact hzero

end Novikov
