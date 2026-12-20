module

public import Novikov.FiniteCategoryLimit
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit

@[expose] public section

noncomputable section

open CategoryTheory Novikov.AdditiveAdjoint
open scoped Classical TensorProduct

namespace Novikov

variable {C : Type} [Category C] [Preadditive C] [CategoryTheory.Linear ℂ C] (d : AdditiveAdjoint C)
  (hd : ∀ (P Q : C) (f : P ⟶ Q), d.adj P Q (Complex.I • f)=-(Complex.I • d.adj P Q f))

abbrev StageLGroup (n : ℤ) (s : Finset C) := (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n

def finiteStageLinearLMap (n : ℤ) (s t : Finset C) (h : s ≤ t) : StageLGroup d n s →ₗ[ℤ] StageLGroup d n t :=
  (finiteStageLMap d h n).toIntLinearMap

abbrev FiniteCategoryLModuleLimit (n : ℤ) := Module.DirectLimit (StageLGroup d n) (finiteStageLinearLMap d n)

def finiteCategoryLModuleLimitMap (n : ℤ) : FiniteCategoryLModuleLimit d n →ₗ[ℤ] d.matrixAdjointData.ProjectiveSymmetricL n :=
  Module.DirectLimit.lift ℤ _ _ (finiteStageLinearLMap d n) (fun s => (finiteStageAmbientLMap d s n).toIntLinearMap)
    (fun _ _ h x => DFunLike.congr_fun (finiteStageLMap_compAmbient d h n) x)

set_option backward.isDefEq.respectTransparency false in
def finiteCategoryLModuleLimitEquiv (n : ℤ) :
    FiniteCategoryLModuleLimit d n ≃ₗ[ℤ] d.matrixAdjointData.ProjectiveSymmetricL n := by
  apply LinearEquiv.ofBijective (finiteCategoryLModuleLimitMap d n)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    induction x using Module.DirectLimit.induction_on with
    | ih s a =>
      rw [finiteCategoryLModuleLimitMap,Module.DirectLimit.lift_of] at hx
      obtain ⟨t,ht,hz⟩ := finiteStageZeroProperty_all d hd n s a hx
      change finiteStageLinearLMap d n s t ht a=0 at hz
      rw [← Module.DirectLimit.of_f (R:=ℤ) (G:=StageLGroup d n) (f:=finiteStageLinearLMap d n) (hij:=ht) (x:=a),hz,map_zero]
  · intro x
    obtain ⟨s,hs⟩ := finiteStageL_lift d n x
    obtain ⟨y,hy⟩ := hs s (fun _ h => h)
    refine ⟨Module.DirectLimit.of ℤ _ _ (finiteStageLinearLMap d n) s y,?_⟩
    rw [finiteCategoryLModuleLimitMap,Module.DirectLimit.lift_of]
    change finiteStageAmbientLMap d s n y=x
    rw [finiteStageAmbientLMap_eq_generic]
    exact hy

def finiteStageRationalLinearMap (n : ℤ) (s t : Finset C) (h : s ≤ t) :
    (ℚ ⊗[ℤ] StageLGroup d n s) →ₗ[ℤ] (ℚ ⊗[ℤ] StageLGroup d n t) := (finiteStageLinearLMap d n s t h).lTensor ℚ

abbrev FiniteCategoryRationalLLimit (n : ℤ) := Module.DirectLimit (R:=ℤ)
  (fun s : Finset C => ℚ ⊗[ℤ] StageLGroup d n s)
  (finiteStageRationalLinearMap d n)

def finiteCategoryRationalLLimitEquiv (n : ℤ) : FiniteCategoryRationalLLimit d n ≃ₗ[ℤ]
    (ℚ ⊗[ℤ] d.matrixAdjointData.ProjectiveSymmetricL n) :=
  (TensorProduct.directLimitRight (finiteStageLinearLMap d n) ℚ).symm.trans
    (TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (finiteCategoryLModuleLimitEquiv d hd n))

set_option backward.isDefEq.respectTransparency false in
theorem finiteCategoryLModuleLimitEquiv_of (n : ℤ) (s : Finset C) (a : StageLGroup d n s) :
    finiteCategoryLModuleLimitEquiv d hd n (Module.DirectLimit.of ℤ _ _ (finiteStageLinearLMap d n) s a)=
      finiteStageAmbientLMap d s n a := by
  change finiteCategoryLModuleLimitMap d n _=_
  rw [finiteCategoryLModuleLimitMap,Module.DirectLimit.lift_of]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem finiteCategoryRationalLLimitEquiv_of_tmul (n : ℤ) (s : Finset C) (q : ℚ) (a : StageLGroup d n s) :
    finiteCategoryRationalLLimitEquiv d hd n (Module.DirectLimit.of ℤ _ _ (finiteStageRationalLinearMap d n) s (q ⊗ₜ[ℤ] a))=
      q ⊗ₜ[ℤ] finiteStageAmbientLMap d s n a := by
  change TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (finiteCategoryLModuleLimitEquiv d hd n)
    ((TensorProduct.directLimitRight (finiteStageLinearLMap d n) ℚ).symm
      (Module.DirectLimit.of ℤ _ _ (fun s t h => (finiteStageLinearLMap d n s t h).lTensor ℚ) s (q ⊗ₜ[ℤ] a)))=_
  rw [TensorProduct.directLimitRight_symm_of_tmul,TensorProduct.congr_tmul,LinearEquiv.refl_apply,finiteCategoryLModuleLimitEquiv_of]

end Novikov
