module

public import Novikov.LFormationData
public import Novikov.SymmetricStrictification

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (H : ProjectiveHomUniqueHalf (C:=C))

abbrev formationHalf {P Q : Karoubi C} (f : P ⟶ Q) := halfAddEquiv (H P Q) f

omit [HasFiniteBiproducts C] in
theorem formationHalf_comp {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) :
    formationHalf H f≫g=formationHalf H (f≫g) := by
  apply (H P R).injective
  change formationHalf H f≫g+formationHalf H f≫g=
    formationHalf H (f≫g)+formationHalf H (f≫g)
  rw [← add_comp,halfAddEquiv_double,halfAddEquiv_double]

omit [HasFiniteBiproducts C] in
theorem comp_formationHalf {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) :
    f≫formationHalf H g=formationHalf H (f≫g) := by
  apply (H P R).injective
  change f≫formationHalf H g+f≫formationHalf H g=
    formationHalf H (f≫g)+formationHalf H (f≫g)
  rw [← comp_add,halfAddEquiv_double,halfAddEquiv_double]

omit [HasFiniteBiproducts C] in
theorem formationHalf_add {P Q : Karoubi C} (f g : P ⟶ Q) :
    formationHalf H f+formationHalf H g=formationHalf H (f+g) :=
  (map_add (halfAddEquiv (H P Q)) f g).symm

omit [HasFiniteBiproducts C] in
theorem formationHalf_neg {P Q : Karoubi C} (f : P ⟶ Q) :
    -formationHalf H f=formationHalf H (-f) :=
  (map_neg (halfAddEquiv (H P Q)) f).symm

omit [HasFiniteBiproducts C] in
theorem formationHalf_double {P Q : Karoubi C} (f : P ⟶ Q) :
    formationHalf H (f+f)=f := by
  rw [← formationHalf_add,halfAddEquiv_double]

variable {P : Karoubi C} (J : projectiveDualObj d P ≅ P) (U : P≅P)

def torusF : P ⟶ P := U.hom-𝟙 P
def torusB : projectiveDualObj d P ⟶ P := J.hom≫(U.hom+𝟙 P)

def torusSection : P ⟶ (projectiveDualObj d P⊞P) :=
  biprod.lift (formationHalf H J.inv) (-formationHalf H (𝟙 P))

def torusRetract : (projectiveDualObj d P⊞P) ⟶ projectiveDualObj d P :=
  biprod.desc (formationHalf H (projectiveAdjoint d U.inv)) (formationHalf H (U.hom≫J.inv))

variable (hJ : pairingTranspose d J.hom=J.hom)
  (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom)

omit [HasFiniteBiproducts C] in
theorem torusF_adjoint :
    projectiveAdjoint d (torusF U)=projectiveAdjoint d U.hom-𝟙 _ := by
  change projectiveAdjoint d (U.hom-𝟙 P)=_
  rw [show projectiveAdjoint d (U.hom-𝟙 P)=projectiveAdjoint d U.hom-projectiveAdjoint d (𝟙 P) from
    map_sub (projectiveAdjointHom d P P) _ _,projectiveAdjoint_id]

omit [HasFiniteBiproducts C] in
include hJ in
theorem torusB_transpose :
    pairingTranspose d (torusB d J U)=(projectiveAdjoint d U.hom+𝟙 _)≫J.hom := by
  rw [torusB,pairingTranspose_comp,hJ,projectiveAdjoint_add,projectiveAdjoint_id]

omit [HasFiniteBiproducts C] in
theorem torusAdjoint_inverse₁ :
    projectiveAdjoint d U.hom≫projectiveAdjoint d U.inv=𝟙 _ := by
  rw [← projectiveAdjoint_comp,Iso.inv_hom_id,projectiveAdjoint_id]

omit [HasFiniteBiproducts C] in
theorem torusAdjoint_inverse₂ :
    projectiveAdjoint d U.inv≫projectiveAdjoint d U.hom=𝟙 _ := by
  rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]

omit [HasFiniteBiproducts C] in
include hU in
theorem torusJ_commute :
    J.hom≫U.hom=projectiveAdjoint d U.inv≫J.hom := by
  have h := congrArg (fun z => projectiveAdjoint d U.inv≫z) hU
  simpa only [← Category.assoc,torusAdjoint_inverse₂ d U,Category.id_comp] using h

omit [HasFiniteBiproducts C] in
include hU in
theorem torusJ_inv_commute :
    U.hom≫J.inv≫projectiveAdjoint d U.hom=J.inv := by
  have h := congrArg (fun z => J.inv≫z≫U.inv) hU
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.inv_hom_id_assoc] at h
  have h' := congrArg (fun z => U.hom≫z≫J.inv) h
  simpa only [Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp] using h'

set_option backward.isDefEq.respectTransparency false in
theorem torusSection_projection :
    torusSection d H J≫formationProjection d (torusF U) (torusB d J U)=𝟙 P := by
  rw [torusSection,formationProjection,biprod.lift_desc,neg_comp,formationHalf_comp,formationHalf_comp,
    formationHalf_neg,formationHalf_add]
  have h : J.inv≫torusB d J U - 𝟙 P≫torusF U=𝟙 P+𝟙 P := by
    change J.inv≫J.hom≫(U.hom+𝟙 P)-𝟙 P≫(U.hom-𝟙 P)=_
    rw [Iso.inv_hom_id_assoc,Category.id_comp]
    abel
  rw [← sub_eq_add_neg,h,formationHalf_double]

set_option backward.isDefEq.respectTransparency false in
include hJ hU in
theorem torusInclusion_projection :
    formationInclusion d (torusF U) (torusB d J U)≫
      formationProjection d (torusF U) (torusB d J U)=0 := by
  rw [formationInclusion,formationProjection,biprod.lift_desc,torusF_adjoint,torusB_transpose d J U hJ]
  change (projectiveAdjoint d U.hom-𝟙 _)≫J.hom≫(U.hom+𝟙 P)+
    ((projectiveAdjoint d U.hom+𝟙 _)≫J.hom)≫(U.hom-𝟙 P)=0
  simp only [sub_comp,comp_add,add_comp,Category.assoc,comp_sub,Category.id_comp,Category.comp_id,hU]
  abel

set_option backward.isDefEq.respectTransparency false in
include hJ hU in
theorem torusInclusion_retract :
    formationInclusion d (torusF U) (torusB d J U)≫torusRetract d H J U=𝟙 _ := by
  rw [formationInclusion,torusRetract,biprod.lift_desc,comp_formationHalf,comp_formationHalf,
    formationHalf_add,torusF_adjoint,torusB_transpose d J U hJ]
  have h : (projectiveAdjoint d U.hom-𝟙 _)≫projectiveAdjoint d U.inv+
      ((projectiveAdjoint d U.hom+𝟙 _)≫J.hom)≫U.hom≫J.inv=𝟙 _+𝟙 _ := by
    simp only [sub_comp,add_comp,Category.assoc,Category.id_comp,torusAdjoint_inverse₁ d U]
    have h₁ : projectiveAdjoint d U.hom≫J.hom≫U.hom≫J.inv=𝟙 _ := by
      simpa only [Category.assoc,Iso.hom_inv_id] using congrArg (fun z => z≫J.inv) hU
    have h₂ : J.hom≫U.hom≫J.inv=projectiveAdjoint d U.inv := by
      rw [← Category.assoc,torusJ_commute d J U hU,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rw [h₁,h₂]
    abel
  rw [h,formationHalf_double]

end Novikov.AdditiveAdjoint
