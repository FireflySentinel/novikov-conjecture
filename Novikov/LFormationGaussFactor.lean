module

public import Novikov.LFormationGaussUpper
public import Novikov.LFormationDiagonal

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasFiniteBiproducts C] in
theorem projectiveAdjoint_eqToHom {P Q : Karoubi C} (h : P=Q) :
    projectiveAdjoint d (eqToHom h)=eqToHom (congrArg (projectiveDualObj d) h.symm) := by
  subst Q
  exact projectiveAdjoint_id d P

omit [HasFiniteBiproducts C] in
def formationDiagonalFromCorner {P : Karoubi C} (a : projectiveDualObj d P≅projectiveDualObj d P) : P≅P :=
  (eqToIso (projectiveDualObj_dual d P)).symm ≪≫ formationAdjointIso d a ≪≫ eqToIso (projectiveDualObj_dual d P)

set_option backward.isDefEq.respectTransparency false in
omit [HasFiniteBiproducts C] in
theorem formationDiagonalFromCorner_adjoint {P : Karoubi C} (a : projectiveDualObj d P≅projectiveDualObj d P) :
    projectiveAdjoint d (formationDiagonalFromCorner d a).hom=a.hom := by
  change projectiveAdjoint d (eqToHom (projectiveDualObj_dual d P).symm≫
    projectiveAdjoint d a.hom≫eqToHom (projectiveDualObj_dual d P))=_
  rw [projectiveAdjoint_comp,projectiveAdjoint_comp,projectiveAdjoint_eqToHom,projectiveAdjoint_eqToHom]
  rw [Category.assoc]
  change eqToHom (projectiveDualObj_dual d (projectiveDualObj d P)).symm≫
    projectiveAdjoint d (projectiveAdjoint d a.hom)≫eqToHom (projectiveDualObj_dual d (projectiveDualObj d P))=_
  exact projectiveAdjoint_involutive d a.hom

set_option backward.isDefEq.respectTransparency false in
theorem formationGaussFactor {P : Karoubi C}
    (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U)
    (a : projectiveDualObj d P ≅ projectiveDualObj d P)
    (ha : biprod.inl≫U.hom≫biprod.fst=a.hom) :
    ∃ c : P ⟶ projectiveDualObj d P, ∃ b : projectiveDualObj d P ⟶ P,
      pairingTranspose d (formationSwappedPairing d c)=-formationSwappedPairing d c ∧
      pairingTranspose d b=-b ∧
      U=formationLowerIso d c ≪≫ formationDiagonalIso d (formationDiagonalFromCorner d a) ≪≫ formationUpperIso d b := by
  let E := formationHyperbolicObject d P
  let l : projectiveDualObj d P⟶E := biprod.inl
  let r : P⟶E := biprod.inr
  let π : E⟶projectiveDualObj d P := biprod.fst
  let c₀ := r≫U.hom≫π
  let c := c₀≫a.inv
  let e := formationDiagonalFromCorner d a
  have hcol := formationIsometry_firstColumn d U hU
  dsimp only at hcol
  rw [ha] at hcol
  have hc : pairingTranspose d (formationSwappedPairing d c)=-formationSwappedPairing d c :=
    formationGaussLower_skew d a c₀ hcol
  let L := formationLowerIso d c
  let D := formationDiagonalIso d e
  let W := L≪≫D
  have hL : IsFormationIsometry d L := formationLowerIso_isometry d c hc
  have hD : IsFormationIsometry d D := formationDiagonalIso_isometry d e
  have hW : IsFormationIsometry d W := formationIsometry_comp d L D hL hD
  have hlπ : l≫π=𝟙 _ := biprod.inl_fst
  have hrπ : r≫π=0 := biprod.inr_fst
  have hd : D.hom≫π=π≫a.hom := by
    apply biprod.hom_ext'
    · change l≫D.hom≫π=l≫π≫a.hom
      rw [← Category.assoc l,formationDiagonalIso_left,Category.assoc,formationDiagonalFromCorner_adjoint]
      change a.hom≫l≫π=l≫π≫a.hom
      rw [hlπ,← Category.assoc l,hlπ,Category.comp_id,Category.id_comp]
    · change r≫D.hom≫π=r≫π≫a.hom
      rw [← Category.assoc r,formationDiagonalIso_right,Category.assoc]
      change e.inv≫r≫π=r≫π≫a.hom
      rw [hrπ,← Category.assoc r,hrπ,comp_zero,zero_comp]
  have hlL : l≫L.hom=l := formationLowerIso_left d c
  have hrL : r≫L.hom=r+c≫l := formationLowerIso_right d c
  have hw : W.hom≫π=U.hom≫π := by
    apply biprod.hom_ext'
    · change l≫(L.hom≫D.hom)≫π=l≫U.hom≫π
      calc
        _ = (l≫L.hom)≫D.hom≫π := by simp only [Category.assoc]
        _ = l≫π≫a.hom := by rw [hlL,hd]
        _ = _ := by rw [← Category.assoc l,hlπ,Category.id_comp]; exact ha.symm
    · change r≫(L.hom≫D.hom)≫π=r≫U.hom≫π
      calc
        _ = (r≫L.hom)≫D.hom≫π := by simp only [Category.assoc]
        _ = (r+c≫l)≫π≫a.hom := by rw [hrL,hd]
        _ = c≫a.hom := by rw [add_comp,Category.assoc,← Category.assoc r,hrπ,← Category.assoc l,hlπ,
          Category.id_comp,zero_comp,zero_add]
        _ = _ := by change (c₀≫a.inv)≫a.hom=c₀; rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let V := W.symm≪≫U
  have hV : IsFormationIsometry d V := formationIsometry_comp d W.symm U (formationIsometry_inv d W hW) hU
  have hv : V.hom≫π=π := by
    change (W.inv≫U.hom)≫π=π
    rw [Category.assoc,← hw,Iso.inv_hom_id_assoc]
  obtain ⟨b,hb,hV'⟩ := formationIsometry_upper_of_fst d V hV hv
  refine ⟨c,b,hc,hb,?_⟩
  have h : W≪≫V=U := by
    apply Iso.ext
    change W.hom≫W.inv≫U.hom=U.hom
    rw [Iso.hom_inv_id_assoc]
  rw [← h]
  change (L≪≫D)≪≫V=L≪≫D≪≫formationUpperIso d b
  rw [hV']
  apply Iso.ext
  exact Category.assoc _ _ _

end Novikov.AdditiveAdjoint
