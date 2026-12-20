module

public import Novikov.FiniteStagePeriodicity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℂ C] (d : AdditiveAdjoint C)
  (hd : ∀ (P Q : C) (f : P ⟶ Q), d.adj P Q (Complex.I • f)=-(Complex.I • d.adj P Q f))

def finiteCategoryLTransition (n : ℤ) (s t : Finset C) (h : s ≤ t) :
    (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n →+
      (finiteFullAdjoint d t).matrixAdjointData.ProjectiveSymmetricL n :=
  finiteStageLMap d h n

abbrev FiniteCategoryLLimit (n : ℤ) := AddCommGroup.DirectLimit
  (fun s : Finset C => (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n)
  (finiteCategoryLTransition d n)

omit [CategoryTheory.Linear ℂ C] in
theorem finiteCategoryLTransition_ambient (n : ℤ) (s t : Finset C) (h : s ≤ t)
    (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n) :
    finiteStageAmbientLMap d t n (finiteCategoryLTransition d n s t h x)=finiteStageAmbientLMap d s n x :=
  DFunLike.congr_fun (finiteStageLMap_compAmbient d h n) x

def finiteCategoryLLimitMap (n : ℤ) : FiniteCategoryLLimit d n →+ d.matrixAdjointData.ProjectiveSymmetricL n :=
  AddCommGroup.DirectLimit.lift _ (finiteCategoryLTransition d n) _ (fun s => finiteStageAmbientLMap d s n)
    (finiteCategoryLTransition_ambient d n)

omit [CategoryTheory.Linear ℂ C] in
theorem finiteCategoryLLimitMap_of (n : ℤ) (s : Finset C)
    (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n) :
    finiteCategoryLLimitMap d n (AddCommGroup.DirectLimit.of _ (finiteCategoryLTransition d n) s x)=
      finiteStageAmbientLMap d s n x :=
  AddCommGroup.DirectLimit.lift_of _ _ (finiteCategoryLTransition_ambient d n) s x

def finiteCategoryLLimitEquiv (n : ℤ) : FiniteCategoryLLimit d n ≃+ d.matrixAdjointData.ProjectiveSymmetricL n := by
  apply AddEquiv.ofBijective (finiteCategoryLLimitMap d n)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih s a =>
      rw [finiteCategoryLLimitMap_of] at hx
      obtain ⟨t,ht,hz⟩ := finiteStageZeroProperty_all d hd n s a hx
      change finiteCategoryLTransition d n s t ht a=0 at hz
      rw [← AddCommGroup.DirectLimit.of_f (G := fun j : Finset C =>
        (finiteFullAdjoint d j).matrixAdjointData.ProjectiveSymmetricL n) (f := finiteCategoryLTransition d n) ht a, hz, map_zero]
  · intro x
    obtain ⟨s,hs⟩ := finiteStageL_lift d n x
    obtain ⟨y,hy⟩ := hs s (fun _ h => h)
    refine ⟨AddCommGroup.DirectLimit.of _ (finiteCategoryLTransition d n) s y,?_⟩
    rw [finiteCategoryLLimitMap_of,finiteStageAmbientLMap_eq_generic]
    exact hy

theorem finiteCategoryLLimitEquiv_of (n : ℤ) (s : Finset C)
    (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n) :
    finiteCategoryLLimitEquiv d hd n (AddCommGroup.DirectLimit.of _ (finiteCategoryLTransition d n) s x)=
      finiteStageAmbientLMap d s n x :=
  finiteCategoryLLimitMap_of d n s x

end Novikov
