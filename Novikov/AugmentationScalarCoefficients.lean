module

public import Novikov.ConstantBarNerve
public import Novikov.ProjectiveRingEquivalence
public import Novikov.AlgebraicOrbitIsotropy
public import Novikov.ScalarProjectiveLCoefficients
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Category.ModuleCat.Ulift

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Novikov

def trivialGroupRingStarEquiv (H : Type) [Group H] [Subsingleton H] :
    MonoidAlgebra ℂ H ≃⋆+* ℂ :=
  { (MonoidAlgebra.uniqueAlgEquiv ℂ (A:=ℂ) H).toRingEquiv with
    map_star' := by
      let E := MonoidAlgebra.uniqueAlgEquiv ℂ (A:=ℂ) H
      intro a
      change E (star a) = star (E a)
      obtain ⟨z, rfl⟩ := E.symm.surjective a
      rw [E.apply_symm_apply]
      apply E.symm.injective
      rw [E.symm_apply_apply]
      simp only [E, MonoidAlgebra.uniqueAlgEquiv_symm_apply, groupRingStar_single, inv_one] }

def algebraicRegularScalarLEquiv (G : Type) [Group G] (n : ℤ) :
    AlgebraicTransportProjectiveL G G n ≃+ RingProjectiveL ℂ n :=
  ((algebraicOrbitIsotropyLGroupEquiv (⊥ : Subgroup G) n).trans
    (trivialOrbitAugmentationEquiv G (trivialOrbitObject G) n)).symm.trans
    (projectiveRingLStarEquiv (trivialGroupRingStarEquiv (⊥ : Subgroup G)) n)

def rationalRegularScalarLEquiv (G : Type) [Group G] (n : ℤ) :
    (ℚ ⊗[ℤ] AlgebraicTransportProjectiveL G G n) ≃ₗ[ℤ] rationalProjectiveRingL ℂ n :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (algebraicRegularScalarLEquiv G n).toIntLinearEquiv

def augmentationModuleEvenEquiv (G : Type) [Group G] (k : ℤ) :
    (augmentationModule G (2*k) : Type 1) ≃ₗ[ℚ] ℚ :=
  let e := (rationalRegularScalarLEquiv G (2*k)).trans (rationalScalarProjectiveLEvenEquiv k)
  { toAddEquiv := e.toAddEquiv
    map_smul' := map_rat_smul e.toAddEquiv }

theorem augmentationModuleOddSubsingleton (G : Type) [Group G] (n : ℤ) (hn : Odd n) :
    Subsingleton (augmentationModule G n : Type 1) := by
  let := rationalScalarProjectiveL_odd_subsingleton n hn
  exact ⟨fun a b => (rationalRegularScalarLEquiv G n).injective (Subsingleton.elim _ _)⟩

def augmentationModuleEvenIso (G : Type) [Group G] (k : ℤ) :
    augmentationModule G (2*k) ≅ ModuleCat.of ℚ (ULift.{1} ℚ) :=
  ((augmentationModuleEvenEquiv G k).trans ULift.moduleEquiv.symm).toModuleIso

end Novikov
