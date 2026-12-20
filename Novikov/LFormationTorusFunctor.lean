module

public import Novikov.LFormationTorusClass
public import Novikov.LFormationFunctorClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

open ProjectiveLFunctor

universe u v w
variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  {F : Karoubi C ⥤ Karoubi D} [F.Additive] {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D}
  (E : DualityCompatibility F d d')

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P : Karoubi C} (J : projectiveDualObj d P≅P) (U : P≅P)

def torusMapPairing : projectiveDualObj d' (F.obj P)≅F.obj P :=
  (E.dualIso P).symm ≪≫ F.mapIso J

omit [F.Additive] [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem torusMapPairing_symmetric (hJ : pairingTranspose d J.hom=J.hom) :
    pairingTranspose d' (torusMapPairing E J).hom=(torusMapPairing E J).hom := by
  change pairingTranspose d' (ProjectiveLFunctor.mapProjectivePairing E J.hom)=ProjectiveLFunctor.mapProjectivePairing E J.hom
  rw [← ProjectiveLFunctor.mapProjectivePairing_transpose E,hJ]

omit [F.Additive] [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem torusMapPairing_unitary (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom) :
    projectiveAdjoint d' (F.mapIso U).hom≫(torusMapPairing E J).hom≫(F.mapIso U).hom=
      (torusMapPairing E J).hom := by
  change projectiveAdjoint d' (F.map U.hom)≫((E.dualIso P).inv≫F.map J.hom)≫F.map U.hom=
    (E.dualIso P).inv≫F.map J.hom
  simp only [Category.assoc]
  rw [← Category.assoc (projectiveAdjoint d' (F.map U.hom)) (E.dualIso P).inv,
    ProjectiveLFunctor.projectiveDualMapIso_natural_inv E]
  simp only [Category.assoc,← F.map_comp,hU]

theorem torusMap_class (H : ProjectiveHomUniqueHalf (C:=C)) (H' : ProjectiveHomUniqueHalf (C:=D))
    (hJ : pairingTranspose d J.hom=J.hom)
    (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom) :
    ProjectiveLFunctor.projectiveSymmetricLMap E 1 (torusFormation d H J U hJ hU).lClass=
      (torusFormation d' H' (torusMapPairing E J) (F.mapIso U)
        (torusMapPairing_symmetric E J hJ) (torusMapPairing_unitary E J U hU)).lClass := by
  rw [SplitFormation.map_class]
  apply SplitFormation.class_congr
  · change F.map (U.hom-𝟙 P)=F.map U.hom-𝟙 (F.obj P)
    rw [F.map_sub,F.map_id]
  · change (E.dualIso P).inv≫F.map (J.hom≫(U.hom+𝟙 P))=
      ((E.dualIso P).inv≫F.map J.hom)≫(F.map U.hom+𝟙 _)
    rw [F.map_comp,F.map_add,F.map_id,Category.assoc]

end Novikov.AdditiveAdjoint
