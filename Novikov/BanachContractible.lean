module

public import Novikov.BanachEuler

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits
open HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov.Banach

variable {C : Type*} [Category C] [Preadditive C]

section SplitIso

variable {D : Type*} [Category D] [Preadditive D] {P Q X : D} [HasBinaryBiproduct P Q]

def SplitSum.iso (s : SplitSum P Q X) : X ≅ P ⊞ Q where
  hom := biprod.lift s.p s.q
  inv := biprod.desc s.i s.j
  hom_inv_id := by rw [biprod.lift_desc,s.total]
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      simp [s.ip,s.iq,s.jp,s.jq]

end SplitIso

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [HasFiniteBiproducts C]

def diskSumChain (Z : ℤ → Karoubi C) : ProjectiveChain (C:=C) where
  X i := Z i ⊞ Z (i-1)
  d i j := if h : j=i-1 then biprod.snd ≫ eqToHom (congrArg Z h.symm) ≫ biprod.inl else 0
  shape i j hij := dite_eq_right (by
    intro h
    apply hij
    change j+1=i
    omega)
  d_comp_d' i j k hij hjk := by
    change j+1=i at hij
    change k+1=j at hjk
    simp only [dite_eq_left (show j=i-1 by omega),dite_eq_left (show k=j-1 by omega),Category.assoc,biprod.inl_snd_assoc,
      zero_comp,comp_zero]

theorem diskSumChain_d (Z : ℤ → Karoubi C) (i : ℤ) :
    (diskSumChain Z).d i (i-1)=biprod.snd ≫ biprod.inl := by
  change (if h : i-1=i-1 then biprod.snd ≫ eqToHom (congrArg Z h.symm) ≫ biprod.inl else 0)=_
  rw [dite_eq_left rfl,eqToHom_refl,Category.id_comp]

def diskSumChainIso {X : ProjectiveChain (C:=C)} (Z : ℤ → Karoubi C)
    (S : ∀ i, SplitSum (Z i) (Z (i-1)) (X.X i)) (hS : ∀ i, X.d i (i-1)=(S i).q ≫ (S (i-1)).i) :
    X ≅ diskSumChain Z := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i => (S i).iso) ?_
  intro i j hij
  change j+1=i at hij
  obtain rfl : j=i-1 := by omega
  rw [diskSumChain_d,hS]
  change biprod.lift (S i).p (S i).q ≫ biprod.snd ≫ biprod.inl=
    ((S i).q ≫ (S (i-1)).i) ≫ biprod.lift (S (i-1)).p (S (i-1)).q
  rw [← Category.assoc,biprod.lift_snd,Category.assoc]
  congr 1
  apply biprod.hom_ext <;> simp [ (S (i-1)).ip, (S (i-1)).iq]

theorem exists_contractible_diskSum {X : ProjectiveChain (C:=C)} (hX : boundedProjectiveChain X)
    (s : Homotopy (𝟙 X) 0) : ∃ (Z : ℤ → Karoubi C),
      (∃ a b : ℤ, ∀ i, i < a ∨ b < i → IsZero (Z i)) ∧ Nonempty (X ≅ diskSumChain Z) := by
  obtain ⟨Z,S,hZ,hS⟩ := exists_contraction_chain_summands s
  obtain ⟨a,b,h⟩ := hX
  exact ⟨Z,⟨a,b,fun i hi => hZ i (h i hi)⟩,⟨diskSumChainIso Z S hS⟩⟩

end Novikov.Banach
