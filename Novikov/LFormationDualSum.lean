module

public import Novikov.LFormationCompletion

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def formationDualBiprodIso (P Q : Karoubi C) :
    projectiveDualObj d (P⊞Q) ≅ projectiveDualObj d P⊞projectiveDualObj d Q where
  hom := biprod.lift (projectiveAdjoint d (biprod.inl : P ⟶ P⊞Q))
    (projectiveAdjoint d (biprod.inr : Q ⟶ P⊞Q))
  inv := biprod.desc (projectiveAdjoint d (biprod.fst : P⊞Q ⟶ P))
    (projectiveAdjoint d (biprod.snd : P⊞Q ⟶ Q))
  hom_inv_id := by
    rw [biprod.lift_desc,← projectiveAdjoint_comp,← projectiveAdjoint_comp,
      ← projectiveAdjoint_add,biprod.total,projectiveAdjoint_id]
  inv_hom_id := by
    apply biprod.hom_ext
    · apply biprod.hom_ext'
      · rw [Category.assoc,biprod.lift_fst,← Category.assoc,biprod.inl_desc,
          ← projectiveAdjoint_comp,biprod.inl_fst,projectiveAdjoint_id,Category.id_comp,biprod.inl_fst]
      · rw [Category.assoc,biprod.lift_fst,← Category.assoc,biprod.inr_desc,
          ← projectiveAdjoint_comp,biprod.inl_snd,projectiveAdjoint_zero,Category.id_comp,biprod.inr_fst]
    · apply biprod.hom_ext'
      · rw [Category.assoc,biprod.lift_snd,← Category.assoc,biprod.inl_desc,
          ← projectiveAdjoint_comp,biprod.inr_fst,projectiveAdjoint_zero,Category.id_comp,biprod.inl_snd]
      · rw [Category.assoc,biprod.lift_snd,← Category.assoc,biprod.inr_desc,
          ← projectiveAdjoint_comp,biprod.inr_snd,projectiveAdjoint_id,Category.id_comp,biprod.inr_snd]

def formationFourRotate (P Q R S : Karoubi C) : (P⊞Q)⊞(R⊞S) ≅ (P⊞R)⊞(Q⊞S) :=
  biprod.associator P Q (R⊞S) ≪≫
  biprod.mapIso (Iso.refl P) (biprod.associator Q R S).symm ≪≫
  biprod.mapIso (Iso.refl P) (biprod.mapIso (biprod.braiding Q R) (Iso.refl S)) ≪≫
  biprod.mapIso (Iso.refl P) (biprod.associator R Q S) ≪≫
  (biprod.associator P R (Q⊞S)).symm

end Novikov.AdditiveAdjoint
