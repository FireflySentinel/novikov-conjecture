module

public import Novikov.LFormationSplitDifference

@[expose] public section

noncomputable section

open scoped Classical TensorProduct

namespace Novikov

open LTheory ProjectiveLFunctor

variable {B C : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  (f : B →⋆ₐ[ℂ] C) (s : C →⋆ₐ[ℂ] B)

abbrev formationRationalKernelMap : ReducedProjectiveRationalL (kernelAlgebra f) 1 →ₗ[ℤ] ℚ ⊗[ℤ] RingL B 1 :=
  (rationalRingLMap (kernelUnitizationMap f) 1).comp (LinearMap.ker (projectiveAugmentationMap (kernelAlgebra f) 1)).subtype

theorem formationRationalKernelMap_image_zero (y : ReducedProjectiveRationalL (kernelAlgebra f) 1) :
    rationalRingLMap (formationQuotient f) 1 (formationRationalKernelMap f y)=0 := by
  have haug : rationalRingLMap (augmentation (kernelAlgebra f)) 1=projectiveAugmentationMap (kernelAlgebra f) 1 :=
    rationalRingLMap_of_unital (Unitization.fstHom ℂ (kernelAlgebra f)).toRingHom Unitization.fst_star 1
  let z : ℚ ⊗[ℤ] RingL (Unitization ℂ (kernelAlgebra f)) 1 := y.val
  have hz : rationalRingLMap (augmentation (kernelAlgebra f)) 1 z=0 :=
    (DFunLike.congr_fun haug y.val).trans y.property
  change rationalRingLMap (formationQuotient f) 1 (rationalRingLMap (kernelUnitizationMap f) 1 z)=0
  rw [← LinearMap.comp_apply,← rationalRingLMap_comp,kernelUnitization_comp,rationalRingLMap_comp,LinearMap.comp_apply,hz,map_zero]

variable [Nontrivial C]
  (hs : f.comp s=StarAlgHom.id ℂ C)
  (hMul : ∀ (κ : Type) [Fintype κ] (a b : MatrixHyperbolicUnitary B κ),
    freeMatrixFormation (a.mul b)=freeMatrixFormation a+freeMatrixFormation b)

include hs hMul in
set_option backward.isDefEq.respectTransparency false in
theorem rationalFormationSplitDifference_lift (x : ℚ ⊗[ℤ] RingL B 1) :
    ∃ y : ReducedProjectiveRationalL (kernelAlgebra f) 1,
      formationRationalKernelMap f y=rationalFormationSplitDifference f s x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    obtain ⟨u,hu,hmap⟩ := formationSplitDifference_double_lift f s hs hMul a
    let y : rationalProjectiveRingL (Unitization ℂ (kernelAlgebra f)) 1 := (r/2) ⊗ₜ[ℤ] u
    have hy : projectiveAugmentationMap (kernelAlgebra f) 1 y=0 := by
      have haug : rationalRingLMap (augmentation (kernelAlgebra f)) 1=projectiveAugmentationMap (kernelAlgebra f) 1 :=
        rationalRingLMap_of_unital (Unitization.fstHom ℂ (kernelAlgebra f)).toRingHom Unitization.fst_star 1
      have h : (r/2) ⊗ₜ[ℤ] ringLMap (augmentation (kernelAlgebra f)) 1 u=0 := by rw [hu,TensorProduct.tmul_zero]
      exact (DFunLike.congr_fun haug y).symm.trans h
    refine ⟨⟨y,hy⟩,?_⟩
    change (r/2) ⊗ₜ[ℤ] ringLMap (kernelUnitizationMap f) 1 u=r ⊗ₜ[ℤ] formationSplitDifference f s a
    rw [hmap,map_nsmul,show (2:ℕ)•formationSplitDifference f s a=(2:ℤ)•formationSplitDifference f s a from (natCast_zsmul _ 2).symm,← TensorProduct.smul_tmul]
    congr 1
    rw [zsmul_eq_mul]
    ring
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩

include hs hMul in
theorem formationRationalKernel_exact_one (x : ℚ ⊗[ℤ] RingL B 1) :
    rationalRingLMap (formationQuotient f) 1 x=0 ↔
      ∃ y : ReducedProjectiveRationalL (kernelAlgebra f) 1, formationRationalKernelMap f y=x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := rationalFormationSplitDifference_lift f s hs hMul x
    rw [rationalFormationSplitDifference_apply,h,map_zero,sub_zero] at hy
    exact ⟨y,hy⟩
  · rintro ⟨y,rfl⟩
    exact formationRationalKernelMap_image_zero f y

end Novikov
