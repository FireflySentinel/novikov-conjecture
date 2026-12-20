module

public import Novikov.LFormationKernelCorrection
public import Novikov.LFormationFreeRepresentation
public import Novikov.ProjectiveProductCompatibility

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Matrix
open scoped Classical Matrix TensorProduct

namespace Novikov

open LTheory ProjectiveLFunctor

variable {B C : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  (f : B →⋆ₐ[ℂ] C) (s : C →⋆ₐ[ℂ] B)

def formationSplitDifference : RingL B 1 →+ RingL B 1 :=
  AddMonoidHom.id _-(ringLMap (formationSection s) 1).comp (ringLMap (formationQuotient f) 1)

def rationalFormationSplitDifference : (ℚ ⊗[ℤ] RingL B 1) →ₗ[ℤ] ℚ ⊗[ℤ] RingL B 1 :=
  TensorProduct.map LinearMap.id (formationSplitDifference f s).toIntLinearMap

omit [StarModule ℂ B] [StarModule ℂ C] in
theorem rationalFormationSplitDifference_apply (x : ℚ ⊗[ℤ] RingL B 1) :
    rationalFormationSplitDifference f s x=x-rationalRingLMap (formationSection s) 1
      (rationalRingLMap (formationQuotient f) 1 x) := by
  have h : rationalFormationSplitDifference f s = LinearMap.id-
      (rationalRingLMap (formationSection s) 1).comp (rationalRingLMap (formationQuotient f) 1) := by
    apply TensorProduct.ext'
    intro r a
    change r ⊗ₜ[ℤ] (a-ringLMap (formationSection s) 1 (ringLMap (formationQuotient f) 1 a))=
      r ⊗ₜ[ℤ] a-r ⊗ₜ[ℤ] ringLMap (formationSection s) 1 (ringLMap (formationQuotient f) 1 a)
    exact TensorProduct.tmul_sub _ _ _
  exact DFunLike.congr_fun h x

variable [Nontrivial C]
  (hs : f.comp s=StarAlgHom.id ℂ C)
  (hMul : ∀ (κ : Type) [Fintype κ] (a b : MatrixHyperbolicUnitary B κ),
    freeMatrixFormation (a.mul b)=freeMatrixFormation a+freeMatrixFormation b)

include hMul in
omit [Algebra ℂ B] [StarModule ℂ B] in
theorem freeMatrixFormation_inv_of_mul {κ : Type} [Fintype κ] (a : MatrixHyperbolicUnitary B κ) :
    freeMatrixFormation a.inv=-freeMatrixFormation a := by
  have h := hMul κ a a.inv
  rw [a.mul_inv_cancel,freeMatrixFormation_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

include hMul in
omit [StarModule ℂ B] [StarModule ℂ C] [Nontrivial C] in
theorem formationScalarCorrection_class {κ : Type} [Fintype κ] (a : MatrixHyperbolicUnitary B κ) :
    freeMatrixFormation (a.scalarCorrection f s)=formationSplitDifference f s (freeMatrixFormation a) := by
  let v := (a.map (formationQuotient f) (map_one f)).map (formationSection s) (map_one s)
  have hv : freeMatrixFormation v=ringLMap (formationSection s) 1
      (ringLMap (formationQuotient f) 1 (freeMatrixFormation a)) := by
    rw [freeMatrixFormation_natural (formationQuotient f) (map_one f),freeMatrixFormation_natural (formationSection s) (map_one s)]
  change freeMatrixFormation (a.mul v.inv)=_
  rw [hMul κ,freeMatrixFormation_inv_of_mul hMul,hv]
  rfl

include hs hMul in
set_option backward.isDefEq.respectTransparency false in
theorem formationSplitDifference_generator_double_lift (p : AdditiveAdjoint.SymmetricPoincareComplex (ringAdjoint B) 1) :
    ∃ y : RingL (Unitization ℂ (kernelAlgebra f)) 1,
      ringLMap (augmentation (kernelAlgebra f)) 1 y=0 ∧
      ringLMap (kernelUnitizationMap f) 1 y=formationSplitDifference f s (2•AdditiveAdjoint.symmetricLClass (ringAdjoint B) p) := by
  obtain ⟨P,a,ha⟩ := ringL_one_generator_free_double p
  let b := a.relativeLift f s hs
  refine ⟨freeMatrixFormation b,?_,?_⟩
  · rw [freeMatrixFormation_natural (augmentation (kernelAlgebra f)) rfl,a.relativeLift_aug f s hs,freeMatrixFormation_one]
  · rw [freeMatrixFormation_natural (kernelUnitizationMap f) (formationKernelMap_one f),a.relativeLift_map f s hs]
    rw [formationScalarCorrection_class f s hMul,ha]

include hs hMul in
theorem formationSplitDifference_double_lift (x : RingL B 1) :
    ∃ y : RingL (Unitization ℂ (kernelAlgebra f)) 1,
      ringLMap (augmentation (kernelAlgebra f)) 1 y=0 ∧
      ringLMap (kernelUnitizationMap f) 1 y=formationSplitDifference f s (2•x) := by
  let q := QuotientAddGroup.mk' (AdditiveAdjoint.symmetricLRelations (ringAdjoint B) 1)
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (AdditiveAdjoint.symmetricLRelations (ringAdjoint B) 1) x
  change ∃ y : RingL (Unitization ℂ (kernelAlgebra f)) 1,
    ringLMap (augmentation (kernelAlgebra f)) 1 y=0 ∧
    ringLMap (kernelUnitizationMap f) 1 y=formationSplitDifference f s (2•q z)
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0,by simp,by simp⟩
  | of p => exact formationSplitDifference_generator_double_lift f s hs hMul p
  | neg a ha =>
    obtain ⟨y,hy,hmap⟩ := ha
    refine ⟨-y,by rw [map_neg,hy,neg_zero],?_⟩
    rw [map_neg,map_neg,smul_neg,map_neg,hmap]
  | add a b ha hb =>
    obtain ⟨u,hu,hmapu⟩ := ha
    obtain ⟨v,hv,hmapv⟩ := hb
    refine ⟨u+v,by rw [map_add,hu,hv,add_zero],?_⟩
    rw [map_add,map_add,nsmul_add,map_add,hmapu,hmapv]

end Novikov
