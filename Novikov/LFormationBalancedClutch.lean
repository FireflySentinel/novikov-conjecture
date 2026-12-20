module

public import Novikov.LFormationHyperbolicClutch
public import Novikov.LFormationGaussFactor
public import Novikov.LFormationChangeBasis
public import Novikov.LFormationUnitaryProduct
public import Novikov.LFormationProjectiveClutchWittSum
public import Novikov.FormationPairAdded

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation BottIndex

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
    [StarModule ℝ R]

local notation "adjR" => ringAdjoint R
local notation "Hyp" => formationHyperbolicObject adjR
local notation "Dual" => projectiveDualObj adjR

theorem formationHyperbolicClutch_comp {P : Karoubi (RingFree R)} (U V : Hyp P≅Hyp P)
    (hU : IsFormationIsometry adjR U) (hV : IsFormationIsometry adjR V)
    (hUV : IsFormationIsometry adjR (U≪≫V)) :
    formationHyperbolicClutch P (U≪≫V) hUV=formationHyperbolicClutch P U hU+formationHyperbolicClutch P V hV := by
  apply projectiveAutomorphismClutch_comp

omit [StarModule ℝ R] in
theorem formationHyperbolicClutch_refl (P : Karoubi (RingFree R)) :
    formationHyperbolicClutch P (Iso.refl (Hyp P)) (formationIsometry_refl P)=0 := by
  apply projectiveAutomorphismClutch_refl

omit [StarModule ℝ R] in
theorem formationHyperbolicClutch_congr_iso {P : Karoubi (RingFree R)} {U V : Hyp P≅Hyp P}
    (hU : IsFormationIsometry adjR U) (hV : IsFormationIsometry adjR V) (h : U=V) :
    formationHyperbolicClutch P U hU=formationHyperbolicClutch P V hV := by
  subst V
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem formationHyperbolicClutch_row {P : Karoubi (RingFree R)} (U V : Hyp P≅Hyp P)
    (hU : IsFormationIsometry adjR U) (hV : IsFormationIsometry adjR V)
    (h : formationUnitaryRow adjR P U=formationUnitaryRow adjR P V) :
    formationHyperbolicClutch P U hU=formationHyperbolicClutch P V hV := by
  let W := U.symm≪≫V
  have hW : IsFormationIsometry adjR W := formationIsometry_comp adjR U.symm V (formationIsometry_inv adjR U hU) hV
  have hw : W.hom≫biprod.fst=biprod.fst := by
    change U.hom≫biprod.fst=V.hom≫biprod.fst at h
    change (U.inv≫V.hom)≫biprod.fst=biprod.fst
    rw [Category.assoc,←h,Iso.inv_hom_id_assoc]
  obtain ⟨b,hb,he⟩ := formationIsometry_upper_of_fst adjR W hW hw
  have hz : formationHyperbolicClutch P W hW=0 := by
    exact (formationHyperbolicClutch_congr_iso hW (formationUpperIso_isometry adjR b hb) he).trans
      (formationHyperbolicClutch_upper_zero P b hb)
  have he : U≪≫W=V := by
    apply Iso.ext
    change U.hom≫U.inv≫V.hom=V.hom
    rw [Iso.hom_inv_id_assoc]
  have hh := formationHyperbolicClutch_comp U W hU hW (formationIsometry_comp adjR U W hU hW)
  rw [hz,add_zero] at hh
  exact hh.symm.trans (formationHyperbolicClutch_congr_iso (formationIsometry_comp adjR U W hU hW) hV he)

def balancedFormationClutch {P : Karoubi (RingFree R)}
    (a : SplitFormation adjR P (Dual P)) (H : ProjectiveHomUniqueHalf (C:=RingFree R)) : Witt C(LoopCircle,R) :=
  formationHyperbolicClutch P (a.unitaryIso H) (a.unitaryIso_pairing H)

theorem balancedFormationClutch_congr {P : Karoubi (RingFree R)}
    (a b : SplitFormation adjR P (Dual P)) (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (hf : a.differential=b.differential) (hb : a.pairing=b.pairing) :
    balancedFormationClutch a H=balancedFormationClutch b H := by
  apply formationHyperbolicClutch_row
  rw [unitaryIso_row,unitaryIso_row]
  change formationProjection adjR a.differential a.pairing=formationProjection adjR b.differential b.pairing
  rw [hf,hb]

theorem balancedFormationClutch_ofUnitary {P : Karoubi (RingFree R)}
    (U : Hyp P≅Hyp P) (hU : IsFormationIsometry adjR U) (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    balancedFormationClutch (ofUnitary U hU) H=formationHyperbolicClutch P U hU := by
  apply formationHyperbolicClutch_row
  rw [unitaryIso_row]
  exact formationUnitary_projection adjR P U

set_option backward.isDefEq.respectTransparency false in
theorem balancedFormationClutch_changeAmbient {P : Karoubi (RingFree R)}
    (a : SplitFormation adjR P (Dual P)) (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (U : Hyp P≅Hyp P) (hU : IsFormationIsometry adjR U) :
    balancedFormationClutch (a.changeAmbient U hU) H=
      formationHyperbolicClutch P U hU+balancedFormationClutch a H := by
  let V := a.unitaryIso H
  let hV := a.unitaryIso_pairing H
  have h : formationUnitaryRow adjR P ((a.changeAmbient U hU).unitaryIso H)=formationUnitaryRow adjR P (U≪≫V) := by
    rw [unitaryIso_row,changeAmbient_projection]
    change U.hom≫a.projection=(U.hom≫V.hom)≫biprod.fst
    rw [Category.assoc]
    exact congrArg (fun f => U.hom≫f) (unitaryIso_row a H).symm
  have he := formationHyperbolicClutch_row _ _ ((a.changeAmbient U hU).unitaryIso_pairing H)
    (formationIsometry_comp adjR U V hU hV) h
  exact he.trans (formationHyperbolicClutch_comp U V hU hV _)

theorem balancedFormationClutch_upper {P : Karoubi (RingFree R)}
    (a : SplitFormation adjR P (Dual P)) (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (b : Dual P⟶P) (hb : pairingTranspose adjR b=-b) :
    balancedFormationClutch (a.changeAmbient (formationUpperIso adjR b) (formationUpperIso_isometry adjR b hb)) H=
      balancedFormationClutch a H := by
  rw [balancedFormationClutch_changeAmbient,formationHyperbolicClutch_upper_zero P b hb,zero_add]

theorem balancedFormationClutch_lower {P : Karoubi (RingFree R)}
    (a : SplitFormation adjR P (Dual P)) (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (c : P⟶Dual P) (hc : pairingTranspose adjR (formationSwappedPairing adjR c)=-formationSwappedPairing adjR c) :
    balancedFormationClutch (a.changeAmbient (formationLowerIso adjR c) (formationLowerIso_isometry adjR c hc)) H=
      balancedFormationClutch a H := by
  rw [balancedFormationClutch_changeAmbient,formationHyperbolicClutch_lower_zero P c hc,zero_add]


omit [NormedAlgebra ℝ R] [ContinuousStar R] [StarModule ℝ R] in
set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicBasisIso_pairing {P Q : Karoubi (RingFree R)} (e : P≅Q) :
    projectiveAdjoint adjR (hyperbolicBasisIso (d:=adjR) e).hom≫formationHyperbolicPairing adjR P≫
      (hyperbolicBasisIso (d:=adjR) e).hom=formationHyperbolicPairing adjR Q := by
  let F := hyperbolicBasisIso (d:=adjR) e
  let l : Dual P⟶Hyp P := biprod.inl
  let r : P⟶Hyp P := biprod.inr
  have hl : l≫F.hom=projectiveAdjoint adjR e.inv≫biprod.inl := biprod.inl_map _ _
  have hr : r≫F.hom=e.hom≫biprod.inr := biprod.inr_map _ _
  let l' : Dual Q⟶Hyp Q := biprod.inl
  let r' : Q⟶Hyp Q := biprod.inr
  have h₁ : projectiveAdjoint adjR F.hom≫(projectiveAdjoint adjR r≫l)≫F.hom=
      projectiveAdjoint adjR r'≫l' := by
    calc
      _ = projectiveAdjoint adjR (r≫F.hom)≫(l≫F.hom) := by
        rw [projectiveAdjoint_comp]
        simp only [Category.assoc]
      _ = projectiveAdjoint adjR r'≫
          (projectiveAdjoint adjR e.hom≫projectiveAdjoint adjR e.inv)≫l' := by
        rw [hr,hl,projectiveAdjoint_comp]
        simp only [Category.assoc,r',l']
      _ = _ := by rw [←projectiveAdjoint_comp,Iso.inv_hom_id,projectiveAdjoint_id,Category.id_comp]
  have h₂ : projectiveAdjoint adjR F.hom≫
      (projectiveAdjoint adjR l≫eqToHom (projectiveDualObj_dual adjR P)≫r)≫F.hom=
      projectiveAdjoint adjR l'≫eqToHom (projectiveDualObj_dual adjR Q)≫r' := by
    calc
      _ = projectiveAdjoint adjR (l≫F.hom)≫eqToHom (projectiveDualObj_dual adjR P)≫(r≫F.hom) := by
        rw [projectiveAdjoint_comp]
        simp only [Category.assoc]
      _ = projectiveAdjoint adjR l'≫
          (projectiveAdjoint adjR (projectiveAdjoint adjR e.inv)≫eqToHom (projectiveDualObj_dual adjR P))≫e.hom≫r' := by
        rw [hl,hr,projectiveAdjoint_comp]
        simp only [Category.assoc,r',l']
      _ = _ := by
        rw [projectiveAdjoint_involutive_transport,Category.assoc _ e.inv,Iso.inv_hom_id_assoc]
  change projectiveAdjoint adjR F.hom≫(projectiveAdjoint adjR r≫l+
    projectiveAdjoint adjR l≫eqToHom (projectiveDualObj_dual adjR P)≫r)≫F.hom=
    projectiveAdjoint adjR r'≫l'+projectiveAdjoint adjR l'≫eqToHom (projectiveDualObj_dual adjR Q)≫r'
  rw [add_comp,comp_add,h₁,h₂]

set_option backward.isDefEq.respectTransparency false in
theorem balancedFormationClutch_changeBasis {P Q : Karoubi (RingFree R)}
    (a : SplitFormation adjR P (Dual P)) (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (e : P≅Q) (v : Dual P≅Dual Q) :
    balancedFormationClutch (a.changeBasis e v) H=balancedFormationClutch a H := by
  let F := hyperbolicBasisIso (d:=adjR) e
  let w := formationAdjointIso adjR e.symm
  let t := w.symm≪≫v
  let D₀ := formationDiagonalIso adjR (formationDiagonalFromCorner adjR t)
  let U := a.unitaryIso H
  let V := F.symm≪≫U≪≫F
  have hU := a.unitaryIso_pairing H
  have hD := formationDiagonalIso_isometry adjR (formationDiagonalFromCorner adjR t)
  have he : projectiveAdjoint adjR F.hom≫formationHyperbolicPairing adjR P≫F.hom=formationHyperbolicPairing adjR Q :=
    hyperbolicBasisIso_pairing e
  have he' : projectiveAdjoint adjR F.inv≫formationHyperbolicPairing adjR Q≫F.inv=formationHyperbolicPairing adjR P := by
    have hcancel : projectiveAdjoint adjR F.inv≫projectiveAdjoint adjR F.hom=𝟙 _ := by
      rw [←projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
    calc
      _ = (projectiveAdjoint adjR F.inv≫projectiveAdjoint adjR F.hom)≫
          formationHyperbolicPairing adjR P≫(F.hom≫F.inv) := by rw [←he]; simp only [Category.assoc]
      _ = _ := by rw [hcancel,Iso.hom_inv_id,Category.id_comp,Category.comp_id]
  have hV : IsFormationIsometry adjR V := by
    change projectiveAdjoint adjR (F.inv≫U.hom≫F.hom)≫formationHyperbolicPairing adjR Q≫
      (F.inv≫U.hom≫F.hom)=formationHyperbolicPairing adjR Q
    have hU' : projectiveAdjoint adjR U.hom≫formationHyperbolicPairing adjR P≫U.hom=
        formationHyperbolicPairing adjR P := hU
    rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
    calc
      _ = projectiveAdjoint adjR F.hom≫
          (projectiveAdjoint adjR U.hom≫
            (projectiveAdjoint adjR F.inv≫formationHyperbolicPairing adjR Q≫F.inv)≫U.hom)≫F.hom := by
        simp only [Category.assoc]
      _ = _ := by rw [he',hU',he]
  have hVD := formationIsometry_comp adjR V D₀ hV hD
  have hFst : F.hom≫biprod.fst=biprod.fst≫w.hom := biprod.map_fst _ _
  have hDfst : D₀.hom≫biprod.fst=biprod.fst≫t.hom := by
    change biprod.map (projectiveAdjoint adjR (formationDiagonalFromCorner adjR t).hom)
        (formationDiagonalFromCorner adjR t).inv≫biprod.fst=_
    rw [biprod.map_fst,formationDiagonalFromCorner_adjoint]
  have hr : formationUnitaryRow adjR Q (V≪≫D₀)=(a.changeBasis e v).projection := by
    rw [show (a.changeBasis e v).projection=F.inv≫a.projection≫v.hom from basis_projection a e v]
    change ((F.inv≫U.hom≫F.hom)≫D₀.hom)≫biprod.fst=_
    calc
      _ = (F.inv≫U.hom)≫(F.hom≫biprod.fst)≫t.hom := by
        simp only [Category.assoc,hDfst]
      _ = F.inv≫(U.hom≫biprod.fst)≫v.hom := by
        rw [hFst]
        change (F.inv≫U.hom)≫(biprod.fst≫w.hom)≫w.inv≫v.hom=_
        simp only [Category.assoc,Iso.hom_inv_id_assoc]
      _ = _ := by rw [←unitaryIso_row a H]
  have hw : balancedFormationClutch (a.changeBasis e v) H=formationHyperbolicClutch Q (V≪≫D₀) hVD := by
    apply formationHyperbolicClutch_row
    rw [unitaryIso_row,hr]
  rw [hw,formationHyperbolicClutch_comp V D₀ hV hD hVD,
    formationHyperbolicClutch_diagonal_zero Q (formationDiagonalFromCorner adjR t),add_zero]
  let J := formationHyperbolicPairingIso adjR P
  let K := formationHyperbolicPairingIso adjR Q
  have hJhom : J.hom=formationHyperbolicPairing adjR P := formationHyperbolicPairingIso_hom adjR P
  have hKhom : K.hom=formationHyperbolicPairing adjR Q := formationHyperbolicPairingIso_hom adjR Q
  have hJ : pairingTranspose adjR J.hom=J.hom := by rw [hJhom,formationHyperbolicPairing_symmetric]
  have hK : pairingTranspose adjR K.hom=K.hom := by rw [hKhom,formationHyperbolicPairing_symmetric]
  have hF' : projectiveAdjoint adjR F.hom≫J.hom≫F.hom=K.hom := by
    rw [hJhom,hKhom]
    exact he
  have hU' : projectiveAdjoint adjR U.hom≫J.hom≫U.hom=J.hom := by
    rw [hJhom]
    exact hU
  have hV' : projectiveAdjoint adjR V.hom≫K.hom≫V.hom=K.hom := by
    rw [hKhom]
    exact hV
  have hUV : U.hom≫F.hom=F.hom≫V.hom := by
    change U.hom≫F.hom=F.hom≫F.inv≫U.hom≫F.hom
    rw [Iso.hom_inv_id_assoc]
  change projectiveAutomorphismClutch K hK V hV'=projectiveAutomorphismClutch J hJ U hU'
  exact (projectiveAutomorphismClutch_conj J hJ K hK F hF' U hU' V hV' hUV).symm


set_option backward.isDefEq.respectTransparency false in
theorem balancedFormationClutch_sum_of_rows {P Q : Karoubi (RingFree R)}
    (a : SplitFormation adjR P (Dual P)) (b : SplitFormation adjR Q (Dual Q))
    (c : SplitFormation adjR (P⊞Q) (Dual P⊞Dual Q))
    (hf : c.differential=biprod.map a.differential b.differential)
    (hb : c.pairing=(formationDualBiprodIso adjR P Q).hom≫biprod.map a.pairing b.pairing)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    balancedFormationClutch (c.changeBasis (Iso.refl _) (formationDualBiprodIso adjR P Q).symm) H=
      balancedFormationClutch a H+balancedFormationClutch b H := by
  let U := a.unitaryIso H
  let V := b.unitaryIso H
  let W := hyperbolicUnitarySum adjR P Q U V
  let hW := hyperbolicUnitarySum_isometry adjR P Q U V (a.unitaryIso_pairing H) (b.unitaryIso_pairing H)
  let x := ofUnitary W hW
  let y := c.changeBasis (Iso.refl _) (formationDualBiprodIso adjR P Q).symm
  have hyf : y.differential=x.differential := by
    change 𝟙 (P⊞Q)≫c.differential≫(formationDualBiprodIso adjR P Q).inv=
      formationUnitaryF adjR (P⊞Q) W
    rw [Category.id_comp,hf,←unitaryIso_f a H,←unitaryIso_f b H,
      ←hyperbolicUnitarySum_f adjR P Q U V,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hyb : y.pairing=x.pairing := by
    change projectiveAdjoint adjR (𝟙 (P⊞Q))≫c.pairing≫(formationDualBiprodIso adjR P Q).inv=
      formationUnitaryB adjR (P⊞Q) W
    rw [projectiveAdjoint_id,Category.id_comp,hb,←unitaryIso_b a H,←unitaryIso_b b H,
      ←hyperbolicUnitarySum_b adjR P Q U V,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [show balancedFormationClutch y H=balancedFormationClutch x H from balancedFormationClutch_congr _ _ H hyf hyb,
    balancedFormationClutch_ofUnitary]
  exact formationHyperbolicClutch_sum P Q U V _ _

theorem balancedFormationClutch_zeroBalanced (P : Karoubi (RingFree R))
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) : balancedFormationClutch (zeroBalanced adjR P) H=0 := by
  let U := Iso.refl (Hyp P)
  let hU := formationIsometry_refl P
  have hf : (zeroBalanced adjR P).differential=(ofUnitary U hU).differential := by
    rw [SplitFormation.zeroBalanced_differential]
    change 0=biprod.inr≫𝟙 _≫biprod.fst
    rw [Category.id_comp,biprod.inr_fst]
  have hb : (zeroBalanced adjR P).pairing=(ofUnitary U hU).pairing := by
    rw [SplitFormation.zeroBalanced_pairing]
    change 𝟙 _=biprod.inl≫𝟙 _≫biprod.fst
    rw [Category.id_comp,biprod.inl_fst]
  rw [balancedFormationClutch_congr _ _ H hf hb,balancedFormationClutch_ofUnitary]
  exact formationHyperbolicClutch_refl P

end Novikov
