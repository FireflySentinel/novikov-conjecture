module

public import Novikov.LFormationSwapClass
public import Novikov.LFormationBasis
public import Novikov.LFormationShear

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

structure SplitFormation (P Q : Karoubi C) where
  differential : P ⟶ Q
  pairing : projectiveDualObj d P ⟶ Q
  sectionHom : Q ⟶ (projectiveDualObj d P ⊞ P)
  retract : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q
  section_projection : sectionHom≫formationProjection d differential pairing=𝟙 _
  inclusion_retract : formationInclusion d differential pairing≫retract=𝟙 _
  inclusion_projection : formationInclusion d differential pairing≫formationProjection d differential pairing=0
  split_identity : formationProjection d differential pairing≫sectionHom+
    retract≫formationInclusion d differential pairing=𝟙 _

namespace SplitFormation

variable {d} {P Q : Karoubi C}

abbrev projection (a : SplitFormation d P Q) := formationProjection d a.differential a.pairing
abbrev inclusion (a : SplitFormation d P Q) := formationInclusion d a.differential a.pairing

def complex (a : SplitFormation d P Q) : SymmetricPoincareComplex d 1 :=
  formationPoincareComplex d a.differential a.pairing a.sectionHom a.retract
    a.section_projection a.inclusion_retract a.inclusion_projection a.split_identity

def lClass (a : SplitFormation d P Q) : ProjectiveSymmetricL d 1 :=
  symmetricLClass d a.complex

set_option backward.isDefEq.respectTransparency false in
theorem class_congr (a b : SplitFormation d P Q) (hf : a.differential=b.differential)
    (hb : a.pairing=b.pairing) : a.lClass=b.lClass := by
  exact formation_basis_class d a.differential a.pairing b.differential b.pairing
    (Iso.refl P) (Iso.refl Q) (by change 𝟙 _≫_= _≫𝟙 _; rw [Category.id_comp,Category.comp_id,hf])
    (by change projectiveAdjoint d (𝟙 P)≫a.pairing≫𝟙 Q=_; rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id,hb])
    a.sectionHom a.retract a.section_projection a.inclusion_retract a.inclusion_projection a.split_identity
    b.sectionHom b.retract b.section_projection b.inclusion_retract b.inclusion_projection b.split_identity

set_option backward.isDefEq.respectTransparency false in
theorem basis_class {P' Q' : Karoubi C} (a : SplitFormation d P Q) (b : SplitFormation d P' Q')
    (u : P≅P') (v : Q≅Q') (hf : u.hom≫b.differential=a.differential≫v.hom)
    (hb : projectiveAdjoint d u.hom≫a.pairing≫v.hom=b.pairing) : a.lClass=b.lClass :=
  formation_basis_class d a.differential a.pairing b.differential b.pairing u v hf hb
    a.sectionHom a.retract a.section_projection a.inclusion_retract a.inclusion_projection a.split_identity
    b.sectionHom b.retract b.section_projection b.inclusion_retract b.inclusion_projection b.split_identity

set_option backward.isDefEq.respectTransparency false in
def transform (a : SplitFormation d P Q) (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (u : (projectiveDualObj d P⊞P)≅(projectiveDualObj d P⊞P))
    (hF : u.hom≫a.projection=formationProjection d f b)
    (hI : a.inclusion≫u.inv=formationInclusion d f b) : SplitFormation d P Q where
  differential := f
  pairing := b
  sectionHom := a.sectionHom≫u.inv
  retract := u.hom≫a.retract
  section_projection := by
    rw [← hF,Category.assoc,Iso.inv_hom_id_assoc]
    exact a.section_projection
  inclusion_retract := by
    rw [← hI,Category.assoc,Iso.inv_hom_id_assoc]
    exact a.inclusion_retract
  inclusion_projection := by
    rw [← hF,← hI,Category.assoc,Iso.inv_hom_id_assoc]
    exact a.inclusion_projection
  split_identity := by
    rw [← hF,← hI]
    have h := congrArg (fun x => u.hom≫x≫u.inv) a.split_identity
    simpa only [Category.assoc,comp_add,add_comp,Category.id_comp,Iso.hom_inv_id] using h

set_option backward.isDefEq.respectTransparency false in
def swap (a : SplitFormation d P Q) : SplitFormation d (projectiveDualObj d P) Q := by
  let H := formationSwapSplit d a.differential a.pairing a.sectionHom a.retract
    a.section_projection a.inclusion_retract a.inclusion_projection a.split_identity
  have h := H.choose_spec.choose_spec
  exact ⟨a.pairing,formationSwappedPairing d a.differential,H.choose,H.choose_spec.choose,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem swap_class (a : SplitFormation d P Q) : a.lClass=a.swap.lClass := by
  exact formation_swap_class d a.differential a.pairing
    a.sectionHom a.retract a.section_projection a.inclusion_retract a.inclusion_projection a.split_identity
    a.swap.sectionHom a.swap.retract a.swap.section_projection a.swap.inclusion_retract a.swap.inclusion_projection a.swap.split_identity

set_option backward.isDefEq.respectTransparency false in
theorem upper_class (a b : SplitFormation d P Q) (c : projectiveDualObj d P ⟶ P)
    (hc : pairingTranspose d c=-c)
    (hf : b.differential=a.differential) (hb : b.pairing=a.pairing+c≫a.differential) :
    a.lClass=b.lClass := by
  cases a with
  | mk af ab as₀ ak h₁ h₂ h₃ h₄ =>
    cases b with
    | mk bf bb bs bk h₁' h₂' h₃' h₄' =>
      change bf=af at hf
      change bb=ab+c≫af at hb
      subst bf
      subst bb
      exact formation_shear_class d af ab c hc as₀ bs ak bk h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'

set_option backward.isDefEq.respectTransparency false in
theorem lower_class (a b : SplitFormation d P Q) (c : P ⟶ projectiveDualObj d P)
    (hc : pairingTranspose d (formationSwappedPairing d c)=-formationSwappedPairing d c)
    (hf : b.differential=a.differential+c≫a.pairing) (hb : b.pairing=a.pairing) :
    a.lClass=b.lClass := by
  have h : b.swap.differential=a.swap.differential := hb
  have h' : b.swap.pairing=a.swap.pairing+formationSwappedPairing d c≫a.swap.differential := by
    change formationSwappedPairing d b.differential =
      formationSwappedPairing d a.differential+formationSwappedPairing d c≫a.pairing
    rw [hf]
    unfold formationSwappedPairing
    rw [comp_add,Category.assoc]
  exact a.swap_class.trans ((upper_class a.swap b.swap (formationSwappedPairing d c) hc h h').trans b.swap_class.symm)

end SplitFormation

end Novikov.AdditiveAdjoint
