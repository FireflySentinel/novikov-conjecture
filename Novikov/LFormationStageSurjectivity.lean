module

public import Novikov.LFormationStageApprox
public import Novikov.LFormationCanonicalNaturality
public import Novikov.LFormationUnitaryLocal
public import Novikov.LFormationFreeRepresentation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Matrix
open scoped Classical Matrix Matrix.Norms.Operator TensorProduct

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {I : Type*} [Nonempty I]
  (S : I → StarSubalgebra ℝ R) (hD : Directed (· ≤ ·) S)
  (hDense : Dense (⋃ i, (S i : Set R))) (hClosed : ∀ i, IsClosed (S i : Set R))

local instance formationStageLinear : CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : R) (f : R)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : R) (f : R)

include hD hDense hClosed in
set_option backward.isDefEq.respectTransparency false in
theorem ringL_one_exists_stage_generator_double_lift (p : SymmetricPoincareComplex (ringAdjoint R) 1) :
    ∃ (i : I) (y : RingL (S i) 1), ringLMap (stageInclusion S i) 1 y=2•symmetricLClass (ringAdjoint R) p := by
  have H : ProjectiveHomUniqueHalf (C:=RingFree R) := karoubiComplexUniqueHalf (C:=RingFree R)
  obtain ⟨P,b,hb⟩ := ringL_one_generator_free_double p
  let F := formationMatrixFreeObject (R:=R) P.X.ι
  have hF : projectiveMatrix F=1 := projectiveMatrix_free F rfl
  have hb' : (freeFormationOfMatrix hF b).lClass=2•symmetricLClass (ringAdjoint R) p :=
    (freeFormationOfMatrix_class_canonical hF b).trans hb
  obtain ⟨ε,hε,hclose⟩ := freeFormationOfMatrix_class_local hF b H
  obtain ⟨i,w,hw⟩ := exists_stage_hyperbolic_unitary_close S hD hDense hClosed b ε hε
  refine ⟨i,freeMatrixFormation w,?_⟩
  rw [freeMatrixFormation_natural (stageInclusion S i) rfl,
    ← freeFormationOfMatrix_class_canonical hF]
  exact (hclose _ hw).trans hb'

include hD hDense hClosed in
theorem ringL_one_exists_stage_double_lift (x : RingL R 1) :
    ∃ (i : I) (y : RingL (S i) 1), ringLMap (stageInclusion S i) 1 y=2•x := by
  let q := QuotientAddGroup.mk' (symmetricLRelations (ringAdjoint R) 1)
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (symmetricLRelations (ringAdjoint R) 1) x
  change ∃ (i : I) (y : RingL (S i) 1), ringLMap (stageInclusion S i) 1 y=2•q z
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨Classical.arbitrary I,0,by simp only [map_zero,nsmul_zero]⟩
  | of a => exact ringL_one_exists_stage_generator_double_lift S hD hDense hClosed a
  | neg a ha =>
    obtain ⟨i,w,hw⟩ := ha
    exact ⟨i,-w,by rw [map_neg,map_neg,hw,smul_neg]⟩
  | add a b ha hb =>
    obtain ⟨i,u,hu⟩ := ha
    obtain ⟨j,v,hv⟩ := hb
    obtain ⟨k,hik,hjk⟩ := hD i j
    refine ⟨k,ringLMap (stageTransition S hik) 1 u+ringLMap (stageTransition S hjk) 1 v,?_⟩
    rw [map_add,map_add,nsmul_add,← AddMonoidHom.comp_apply,← ringLMap_comp,stageInclusion_comp,hu,
      ← AddMonoidHom.comp_apply,← ringLMap_comp,stageInclusion_comp,hv]

include hD hDense hClosed in
theorem rationalRingL_one_exists_stage_lift (x : ℚ ⊗[ℤ] RingL R 1) :
    ∃ (i : I) (y : ℚ ⊗[ℤ] RingL (S i) 1), rationalRingLMap (stageInclusion S i) 1 y=x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    obtain ⟨i,b,hb⟩ := ringL_one_exists_stage_double_lift S hD hDense hClosed a
    refine ⟨i,(r/2) ⊗ₜ[ℤ] b,?_⟩
    change (r/2) ⊗ₜ[ℤ] ringLMap (stageInclusion S i) 1 b=r ⊗ₜ[ℤ] a
    rw [hb,show (2:ℕ)•a=(2:ℤ)•a from (natCast_zsmul a 2).symm,← TensorProduct.smul_tmul]
    congr 1
    rw [zsmul_eq_mul]
    ring
  | add a b ha hb =>
    obtain ⟨i,u,hu⟩ := ha
    obtain ⟨j,v,hv⟩ := hb
    obtain ⟨k,hik,hjk⟩ := hD i j
    refine ⟨k,rationalRingLMap (stageTransition S hik) 1 u+rationalRingLMap (stageTransition S hjk) 1 v,?_⟩
    rw [map_add,← LinearMap.comp_apply,← rationalRingLMap_comp,stageInclusion_comp,hu,
      ← LinearMap.comp_apply,← rationalRingLMap_comp,stageInclusion_comp,hv]

end Novikov
