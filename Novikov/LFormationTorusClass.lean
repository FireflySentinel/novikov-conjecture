module

public import Novikov.LFormationTorusSplit
public import Novikov.LFormationZero
public import Novikov.LFormationSumRows

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def doubledIso {P Q : Karoubi C} (e : P≅Q) : P≅Q where
  hom := e.hom+e.hom
  inv := formationHalf H e.inv
  hom_inv_id := by
    rw [add_comp,comp_formationHalf,e.hom_inv_id,halfAddEquiv_double]
  inv_hom_id := by
    rw [comp_add,formationHalf_comp,e.inv_hom_id,halfAddEquiv_double]

variable {P Q : Karoubi C} (J : projectiveDualObj d P ≅ P)
  (K : projectiveDualObj d Q ≅ Q)

omit [HasFiniteBiproducts C] in
theorem torus_identity_isometry :
    projectiveAdjoint d (Iso.refl P).hom≫J.hom≫(Iso.refl P).hom=J.hom := by
  change projectiveAdjoint d (𝟙 P)≫J.hom≫𝟙 P=_
  rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem torus_identity_class (hJ : pairingTranspose d J.hom=J.hom) :
    (torusFormation d H J (Iso.refl P) hJ (torus_identity_isometry d J)).lClass=0 := by
  let a := torusFormation d H J (Iso.refl P) hJ (torus_identity_isometry d J)
  let b := SplitFormation.identity d (projectiveDualObj d P)
  have h := SplitFormation.basis_class b a.swap (Iso.refl _) (doubledIso H J)
  have hf : (Iso.refl (projectiveDualObj d P)).hom≫a.swap.differential=b.differential≫(doubledIso H J).hom := by
    change 𝟙 _≫torusB d J (Iso.refl P)=𝟙 _≫(J.hom+J.hom)
    rw [Category.id_comp,Category.id_comp,torusB]
    simp only [Iso.refl_hom,comp_add,Category.comp_id]
  have hb : projectiveAdjoint d (Iso.refl (projectiveDualObj d P)).hom≫b.pairing≫
      (doubledIso H J).hom=a.swap.pairing := by
    change projectiveAdjoint d (𝟙 _)≫0≫_=formationSwappedPairing d (torusF (Iso.refl P))
    rw [zero_comp,comp_zero,formationSwappedPairing,torusF,Iso.refl_hom,sub_self,comp_zero]
  exact a.swap_class.trans ((h hf hb).symm.trans (SplitFormation.identity_class d _))

set_option backward.isDefEq.respectTransparency false in
theorem torus_isometry_class (U : P≅P) (V : Q≅Q)
    (hJ : pairingTranspose d J.hom=J.hom) (hK : pairingTranspose d K.hom=K.hom)
    (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom)
    (hV : projectiveAdjoint d V.hom≫K.hom≫V.hom=K.hom)
    (e : P≅Q) (hE : projectiveAdjoint d e.hom≫J.hom≫e.hom=K.hom)
    (hUV : U.hom≫e.hom=e.hom≫V.hom) :
    (torusFormation d H J U hJ hU).lClass=(torusFormation d H K V hK hV).lClass := by
  apply SplitFormation.basis_class _ _ e e
  · change e.hom≫(V.hom-𝟙 Q)=(U.hom-𝟙 P)≫e.hom
    rw [comp_sub,sub_comp,Category.comp_id,Category.id_comp,hUV]
  · change projectiveAdjoint d e.hom≫(J.hom≫(U.hom+𝟙 P))≫e.hom=K.hom≫(V.hom+𝟙 Q)
    simp only [comp_add,add_comp,Category.assoc,Category.comp_id,hUV]
    rw [← Category.assoc J.hom,← Category.assoc (projectiveAdjoint d e.hom),hE]

end Novikov.AdditiveAdjoint
