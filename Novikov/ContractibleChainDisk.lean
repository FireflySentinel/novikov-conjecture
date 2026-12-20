module

public import Novikov.ChainIdempotentSplit
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical ZeroObject

namespace Novikov

universe u v

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] (P : A) (q : ℕ)

def chainDiskObj (i : ℕ) : A := if i=q ∨ i=q+1 then P else 0

def chainDiskObjIso (i : ℕ) (h : i=q ∨ i=q+1) : chainDiskObj P q i ≅ P :=
  eqToIso (ite_eq_left h)

omit [Preadditive A] in
theorem chainDiskObjZero (i : ℕ) (h : i≠q) (h' : i≠q+1) : IsZero (chainDiskObj P q i) := by
  unfold chainDiskObj
  rw [ite_eq_right (by tauto : ¬(i=q ∨ i=q+1))]
  exact isZero_zero _

def chainDiskDifferential (i : ℕ) : chainDiskObj P q (i+1) ⟶ chainDiskObj P q i :=
  if h : i=q then
    (chainDiskObjIso P q (i+1) (Or.inr (by omega))).hom ≫
      (chainDiskObjIso P q i (Or.inl h)).inv
  else 0

@[simp] theorem chainDiskDifferential_same :
    chainDiskDifferential P q q =
      (chainDiskObjIso P q (q+1) (Or.inr rfl)).hom ≫
      (chainDiskObjIso P q q (Or.inl rfl)).inv := by
  unfold chainDiskDifferential
  rw [dite_eq_left rfl]

theorem chainDiskDifferential_other (i : ℕ) (h : i≠q) : chainDiskDifferential P q i=0 := by
  unfold chainDiskDifferential
  rw [dite_eq_right h]

def chainDisk : ChainComplex A ℕ :=
  ChainComplex.of (chainDiskObj P q) (chainDiskDifferential P q) (by
    intro i
    by_cases h : i=q
    · have h' : i+1≠q := by omega
      rw [chainDiskDifferential_other _ _ _ h',zero_comp]
    · rw [chainDiskDifferential_other _ _ _ h,comp_zero])

def chainDiskContraction (i j : ℕ) : (chainDisk P q).X i ⟶ (chainDisk P q).X j :=
  if h : i=q ∧ j=q+1 then
    (chainDiskObjIso P q i (Or.inl h.1)).hom ≫ (chainDiskObjIso P q j (Or.inr h.2)).inv
  else 0

theorem chainDiskContraction_same :
    chainDiskContraction P q q (q+1) =
      (chainDiskObjIso P q q (Or.inl rfl)).hom ≫ (chainDiskObjIso P q (q+1) (Or.inr rfl)).inv := by
  unfold chainDiskContraction
  rw [dite_eq_left (show q=q ∧ q+1=q+1 from ⟨rfl,rfl⟩)]
  rfl

theorem chainDiskContraction_other (i j : ℕ) (h : ¬(i=q ∧ j=q+1)) :
    chainDiskContraction P q i j=0 := by
  unfold chainDiskContraction
  rw [dite_eq_right h]

theorem chainDisk_d (i : ℕ) : (chainDisk P q).d (i+1) i=chainDiskDifferential P q i := by
  simp [chainDisk]

set_option backward.isDefEq.respectTransparency false in
theorem chainDiskContractible_eq :
    Homotopy.nullHomotopicMap (chainDiskContraction P q) = 𝟙 (chainDisk P q) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=q
  · subst i
    cases q with
    | zero =>
      rw [ChainComplex.nullHomotopicMap_f_zero,chainDiskContraction_same,chainDisk_d,chainDiskDifferential_same]
      change _ = 𝟙 (chainDiskObj P 0 0)
      simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id]
      rfl
    | succ q =>
      rw [ChainComplex.nullHomotopicMap_f_succ,chainDiskContraction_same,chainDisk_d,chainDisk_d,
        chainDiskDifferential_same,chainDiskDifferential_other _ _ _ (by omega)]
      change _ = 𝟙 (chainDiskObj P (q+1) (q+1))
      simp only [zero_comp,zero_add,Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id]
      rfl
  by_cases hj : i=q+1
  · subst i
    rw [ChainComplex.nullHomotopicMap_f_succ,chainDisk_d,chainDisk_d,chainDiskDifferential_same,
      chainDiskContraction_same,chainDiskDifferential_other _ _ _ (by omega)]
    change _ = 𝟙 (chainDiskObj P q (q+1))
    simp only [comp_zero,add_zero,Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id]
    rfl
  · exact (chainDiskObjZero P q i hi hj).eq_of_src _ _

def chainDiskContractible : Homotopy (𝟙 (chainDisk P q)) 0 :=
  (Homotopy.ofEq (chainDiskContractible_eq P q).symm).trans
    (Homotopy.nullHomotopy (chainDiskContraction P q) (by
      intro i j h
      apply chainDiskContraction_other
      intro hh
      apply h
      rw [hh.1,hh.2]
      rfl))

variable [HasBinaryBiproducts A] (C : ChainComplex A ℕ)

def chainAddDiskEquiv : HomotopyEquiv (C ⊞ chainDisk P q) C where
  hom := biprod.fst
  inv := biprod.inl
  homotopyHomInvId := by
    have hh := ((chainDiskContractible P q).compLeft (biprod.snd : C ⊞ chainDisk P q ⟶ _)).compRight
      (biprod.inr : _ ⟶ C ⊞ chainDisk P q)
    have ht := (Homotopy.refl (biprod.fst ≫ (biprod.inl : C ⟶ C ⊞ chainDisk P q))).add hh.symm
    simpa only [Category.comp_id,comp_zero,zero_comp,add_zero,biprod.total] using ht
  homotopyInvHomId := Homotopy.ofEq (by simp)

end Novikov
