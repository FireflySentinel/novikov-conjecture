module

public import Novikov.LFormationDualSum
public import Novikov.LFormationSwapIsometry

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (P : Karoubi C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def formationHyperbolicPairingIso :
    projectiveDualObj d (formationHyperbolicObject d P) ≅ formationHyperbolicObject d P :=
  formationDualBiprodIso d (projectiveDualObj d P) P ≪≫
    biprod.mapIso (eqToIso (projectiveDualObj_dual d P)) (Iso.refl (projectiveDualObj d P)) ≪≫
    biprod.braiding P (projectiveDualObj d P)

theorem formationHyperbolicPairingIso_hom :
    (formationHyperbolicPairingIso d P).hom=formationHyperbolicPairing d P := by
  let D := projectiveDualObj d P
  let l : D⟶formationHyperbolicObject d P := biprod.inl
  let r : P⟶formationHyperbolicObject d P := biprod.inr
  apply biprod.hom_ext
  · change (formationHyperbolicPairingIso d P).hom≫biprod.fst=_
    unfold formationHyperbolicPairingIso
    rw [Iso.trans_hom,Category.assoc,Iso.trans_hom,Category.assoc]
    change (formationDualBiprodIso d D P).hom≫
      biprod.map (eqToHom (projectiveDualObj_dual d P)) (𝟙 D)≫
      biprod.lift biprod.snd biprod.fst≫biprod.fst=_
    rw [biprod.lift_fst,biprod.map_snd,Category.comp_id]
    change biprod.lift (projectiveAdjoint d l) (projectiveAdjoint d r)≫biprod.snd=_
    rw [biprod.lift_snd]
    unfold formationHyperbolicPairing
    simp only [add_comp,Category.assoc,biprod.inl_fst,Category.comp_id,biprod.inr_fst,comp_zero,add_zero]
    rfl
  · change (formationHyperbolicPairingIso d P).hom≫biprod.snd=_
    unfold formationHyperbolicPairingIso
    rw [Iso.trans_hom,Category.assoc,Iso.trans_hom,Category.assoc]
    change (formationDualBiprodIso d D P).hom≫
      biprod.map (eqToHom (projectiveDualObj_dual d P)) (𝟙 D)≫
      biprod.lift biprod.snd biprod.fst≫biprod.snd=_
    rw [biprod.lift_snd,biprod.map_fst]
    change biprod.lift (projectiveAdjoint d l) (projectiveAdjoint d r)≫biprod.fst≫
      eqToHom (projectiveDualObj_dual d P)=_
    rw [biprod.lift_fst_assoc]
    unfold formationHyperbolicPairing
    simp only [add_comp,Category.assoc,biprod.inl_snd,comp_zero,zero_add,biprod.inr_snd,Category.comp_id]
    rfl

end Novikov.AdditiveAdjoint
