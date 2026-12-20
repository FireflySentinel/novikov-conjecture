module

public import Novikov.FormationFiniteDual

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Idempotents
open scoped Classical

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {J : Type} [Fintype J]
  {P Q R : J → Karoubi C}

theorem finiteBiprod_map_comp (a : ∀ i, P i⟶Q i) (b : ∀ i, Q i⟶R i) :
    biproduct.map a≫biproduct.map b=biproduct.map (fun i => a i≫b i) := by
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc,biproduct.map_π,biproduct.map_π,← Category.assoc,biproduct.map_π,Category.assoc]

theorem finiteBiprod_map_add (a b : ∀ i, P i⟶Q i) :
    biproduct.map a+biproduct.map b=biproduct.map (fun i => a i+b i) := by
  apply biproduct.hom_ext
  intro i
  rw [add_comp,biproduct.map_π,biproduct.map_π,biproduct.map_π,comp_add]

theorem finiteBiprod_map_id : biproduct.map (fun i => 𝟙 (P i))=𝟙 (⨁ P) := by
  apply biproduct.hom_ext
  intro i
  rw [biproduct.map_π,Category.comp_id,Category.id_comp]

theorem finiteBiprod_map_zero : biproduct.map (fun i => (0 : P i⟶Q i))=0 := by
  apply biproduct.hom_ext
  intro i
  rw [biproduct.map_π,comp_zero,zero_comp]

variable (P Q)

def formationFiniteBiprodIso : (⨁ fun i => P i⊞Q i) ≅ (⨁ P)⊞(⨁ Q) where
  hom := biprod.lift (biproduct.map fun _ => biprod.fst) (biproduct.map fun _ => biprod.snd)
  inv := biprod.desc (biproduct.map fun _ => biprod.inl) (biproduct.map fun _ => biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc,finiteBiprod_map_comp,finiteBiprod_map_comp,finiteBiprod_map_add]
    have h : (fun i => (biprod.fst : P i⊞Q i⟶P i)≫biprod.inl+
        (biprod.snd : P i⊞Q i⟶Q i)≫biprod.inr)=fun i => 𝟙 (P i⊞Q i) := funext fun _ => biprod.total
    rw [h,finiteBiprod_map_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,finiteBiprod_map_comp]
        simp only [biprod.inl_fst,finiteBiprod_map_id,Category.id_comp,biprod.inl_fst]
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,finiteBiprod_map_comp]
        simp only [biprod.inl_snd,finiteBiprod_map_zero,Category.id_comp,biprod.inl_snd]
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,finiteBiprod_map_comp]
        simp only [biprod.inr_fst,finiteBiprod_map_zero,Category.id_comp,biprod.inr_fst]
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,finiteBiprod_map_comp]
        simp only [biprod.inr_snd,finiteBiprod_map_id,Category.id_comp,biprod.inr_snd]

end Novikov.AdditiveAdjoint
