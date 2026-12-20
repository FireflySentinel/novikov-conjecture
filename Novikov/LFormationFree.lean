module

public import Novikov.LFormationUnitaryModel
public import Novikov.LFormationDiagonal

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (P : Karoubi C)

omit [HasFiniteBiproducts C] in
abbrev formationComplement : Karoubi C where
  X := P.X
  p := 𝟙 P.X-P.p
  idem := by rw [sub_comp,Category.id_comp,comp_sub,Category.comp_id,P.idem,sub_self,sub_zero]

omit [HasFiniteBiproducts C] in
abbrev formationFreeObject : Karoubi C where
  X := P.X
  p := 𝟙 P.X
  idem := Category.id_comp _

omit [HasFiniteBiproducts C] in
def formationFreeIn : P ⟶ formationFreeObject P where
  f := P.p
  comm := by change P.p≫P.p≫𝟙 P.X=P.p; rw [Category.comp_id,P.idem]

omit [HasFiniteBiproducts C] in
def formationFreeOut : formationFreeObject P ⟶ P where
  f := P.p
  comm := by change 𝟙 P.X≫P.p≫P.p=P.p; rw [Category.id_comp,P.idem]

omit [Preadditive C] [HasFiniteBiproducts C] in
theorem formationFreeInOut : formationFreeIn P≫formationFreeOut P=𝟙 P :=
  Karoubi.hom_ext _ _ P.idem

def formationComplementIn : formationComplement P ⟶ formationFreeObject P :=
  formationFreeIn (formationComplement P)

def formationComplementOut : formationFreeObject P ⟶ formationComplement P :=
  formationFreeOut (formationComplement P)

omit [HasFiniteBiproducts C] in
theorem formationFreeCross : formationFreeIn P≫formationComplementOut P=0 := by
  apply Karoubi.hom_ext
  change P.p≫(𝟙 P.X-P.p)=0
  rw [comp_sub,Category.comp_id,P.idem,sub_self]

set_option backward.isDefEq.respectTransparency false in
def formationFreeIso : (P⊞formationComplement P) ≅ formationFreeObject P where
  hom := biprod.desc (formationFreeIn P) (formationComplementIn P)
  inv := biprod.lift (formationFreeOut P) (formationComplementOut P)
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,formationFreeInOut,Category.comp_id,biprod.inl_fst]
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inl_snd]
        exact formationFreeCross P
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inr_fst]
        apply Karoubi.hom_ext
        change (𝟙 P.X-P.p)≫P.p=0
        rw [sub_comp,Category.id_comp,P.idem,sub_self]
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inr_snd]
        exact Karoubi.hom_ext _ _ (formationComplement P).idem
  inv_hom_id := by
    rw [biprod.lift_desc]
    apply Karoubi.hom_ext
    change P.p≫P.p+(𝟙 P.X-P.p)≫(𝟙 P.X-P.p)=𝟙 P.X
    rw [P.idem,show (𝟙 P.X-P.p)≫(𝟙 P.X-P.p)=𝟙 P.X-P.p from (formationComplement P).idem]
    abel

namespace SplitFormation

def zeroBalanced : SplitFormation d P (projectiveDualObj d P) :=
  ((identity d (projectiveDualObj d P)).swap).changeBasis
    (eqToIso (projectiveDualObj_dual d P)) (Iso.refl _)

theorem zeroBalanced_class : (zeroBalanced d P).lClass=0 := by
  unfold zeroBalanced
  rw [← changeBasis_class,← swap_class,identity_class]

def toFree (a : SplitFormation d P (projectiveDualObj d P)) :
    SplitFormation d (formationFreeObject P) (projectiveDualObj d (formationFreeObject P)) :=
  (a.sum (zeroBalanced d (formationComplement P))).changeBasis (formationFreeIso P)
    ((formationDualBiprodIso d P (formationComplement P)).symm ≪≫
      formationAdjointIso d (formationFreeIso P).symm)

theorem toFree_class (a : SplitFormation d P (projectiveDualObj d P)) :
    (toFree d P a).lClass=a.lClass := by
  unfold toFree
  rw [← changeBasis_class,sum_class,zeroBalanced_class,add_zero]

theorem exists_free_unitary_double {P Q : Karoubi C} (a : SplitFormation d P Q)
    (H : ProjectiveHomUniqueHalf (C:=C)) :
    ∃ (S : Karoubi C)
      (U : formationHyperbolicObject d (formationFreeObject S) ≅ formationHyperbolicObject d (formationFreeObject S))
      (hU : IsFormationIsometry d U), (ofUnitary U hU).lClass=2•a.lClass := by
  let b := a.balanced H
  let c := toFree d _ b
  exact ⟨_,c.unitaryIso H,c.unitaryIso_pairing H,
    (c.unitaryIso_class H).trans ((toFree_class d _ b).trans (a.balanced_class H))⟩

end SplitFormation
end Novikov.AdditiveAdjoint
