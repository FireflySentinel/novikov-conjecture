module

public import Novikov.SurgeryQuotient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def binaryFirstSplitting (X Y : ChainComplex V ℤ) :
    DegreewiseSplit (binaryChainInl X Y) (binaryChainSnd X Y) where
  retract _ := biprod.fst
  sectionHom _ := biprod.inr
  inclusion_retract _ := biprod.inl_fst
  section_projection _ := biprod.inr_snd
  inclusion_projection _ := biprod.inl_snd
  section_retract _ := biprod.inr_fst
  split_identity i := by
    change (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :
      (X.X i ⊞ Y.X i) ⟶ _) = 𝟙 _
    apply biprod.hom_ext <;> simp

theorem splitKernel_homotopyEquiv {X E Y X' E' Y' : ChainComplex V ℤ}
    {f : X ⟶ E} {g : E ⟶ Y} {f' : X' ⟶ E'} {g' : E' ⟶ Y'}
    (s : DegreewiseSplit f g) (s' : DegreewiseSplit f' g')
    (a : X ⟶ X') (b : HomotopyEquiv E E') (c : HomotopyEquiv Y Y')
    (ha : a ≫ f' = f ≫ b.hom) (hc : b.hom ≫ g' = g ≫ c.hom) :
    HomologicalComplex.homotopyEquivalences _ _ a := by
  let r := coneDegreewiseSplit s s' ha hc
  have h₁ := (chainCone_contractible_iff b.hom).mpr ⟨b,rfl⟩
  have h₂ := (chainCone_contractible_iff c.hom).mpr ⟨c,rfl⟩
  let e := r.inclusionHomotopyEquiv (Classical.choice h₂)
  exact (chainCone_contractible_iff a).mp
    ⟨homotopyContractibleOfEquiv e (Classical.choice h₁)⟩

theorem splitChainCancellation {A B N M K Z W : ChainComplex V ℤ}
    {n : N ⟶ M} {p : M ⟶ B} {k : K ⟶ M} {q : M ⟶ Z}
    (s : DegreewiseSplit n p) (s' : DegreewiseSplit k q)
    (a : HomotopyEquiv A N) (w : W ⟶ K)
    [IsIso (a.hom ≫ n ≫ q)] [IsIso (w ≫ k ≫ p)] :
    HomologicalComplex.homotopyEquivalences _ _ w := by
  let b := binaryChainDesc (a.hom ≫ n) (w ≫ k)
  let eB := HomotopyEquiv.ofIso (asIso (w ≫ k ≫ p))
  have hnp : n ≫ p = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact s.inclusion_projection i
  have hkq : k ≫ q = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact s'.inclusion_projection i
  have h₁ : a.hom ≫ n = binaryChainInl A W ≫ b := (binaryChainInl_desc _ _).symm
  have h₂ : b ≫ p = binaryChainSnd A W ≫ eB.hom := by
    unfold b binaryChainDesc
    simp only [add_comp, Category.assoc, hnp, comp_zero, zero_add]
    rfl
  let e := splitMiddleHomotopyEquiv (binaryFirstSplitting A W) s a b eB h₁ h₂
  let eZ := HomotopyEquiv.ofIso (asIso (a.hom ≫ n ≫ q))
  have h₃ : w ≫ k = binaryChainInr A W ≫ e.hom := (binaryChainInr_desc _ _).symm
  have h₄ : e.hom ≫ q = binaryChainFst A W ≫ eZ.hom := by
    change b ≫ q = _
    unfold b binaryChainDesc
    simp only [add_comp,Category.assoc,hkq,comp_zero,add_zero]
    rfl
  exact splitKernel_homotopyEquiv (binarySecondSplitting A W) s' w e eZ h₃ h₄

end Novikov
