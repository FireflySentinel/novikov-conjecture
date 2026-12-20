module

public import Novikov.FiniteCategoryRationalLimit

@[expose] public section

noncomputable section

open CategoryTheory Novikov.AdditiveAdjoint
open scoped Classical TensorProduct

namespace Novikov

variable {C : Type} [Category C] [Preadditive C] (d : AdditiveAdjoint C)

theorem finiteStageLMap_id (s : Finset C) (n : ℤ) :
    finiteStageLMap d (show s⊆s from fun _ h => h) n=AddMonoidHom.id _ :=
  projectiveSymmetricLMap_id (finiteFullAdjoint d s) n

def finiteStageAmbientRationalLMap (s : Finset C) (n : ℤ) :
    (ℚ ⊗[ℤ] StageLGroup d n s) →ₗ[ℤ] (ℚ ⊗[ℤ] d.matrixAdjointData.ProjectiveSymmetricL n) :=
  (finiteStageAmbientLMap d s n).toIntLinearMap.lTensor ℚ

instance finiteStageRationalDirectedSystem (n : ℤ) :
    DirectedSystem (fun s : Finset C => ℚ ⊗[ℤ] StageLGroup d n s)
      (finiteStageRationalLinearMap d n · · ·) where
  map_self := by
    intro s a
    have h : finiteStageRationalLinearMap d n s s le_rfl=LinearMap.id := by
      apply TensorProduct.ext'
      intro q x
      change q ⊗ₜ[ℤ] finiteStageLMap d (show s⊆s from fun _ h=>h) n x=q ⊗ₜ[ℤ] x
      rw [finiteStageLMap_id,AddMonoidHom.id_apply]
    exact DFunLike.congr_fun h a
  map_map := by
    intro r t s h k a
    have he : (finiteStageRationalLinearMap d n t r k).comp (finiteStageRationalLinearMap d n s t h)=
        finiteStageRationalLinearMap d n s r (h.trans k) := by
      apply TensorProduct.ext'
      intro q x
      change q ⊗ₜ[ℤ] (finiteStageLMap d k n (finiteStageLMap d h n x))=
        q ⊗ₜ[ℤ] finiteStageLMap d (h.trans k) n x
      exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (finiteStageLMap_comp d h k n) x)
    exact DFunLike.congr_fun he a

variable [CategoryTheory.Linear ℂ C]
    (hd : ∀ (P Q : C) (f : P ⟶ Q),d.adj P Q (Complex.I • f)=-(Complex.I • d.adj P Q f))

theorem finiteCategoryRationalLLimitEquiv_of (n : ℤ) (s : Finset C) (a : ℚ ⊗[ℤ] StageLGroup d n s) :
    finiteCategoryRationalLLimitEquiv d hd n
      (Module.DirectLimit.of ℤ _ _ (finiteStageRationalLinearMap d n) s a)=
    finiteStageAmbientRationalLMap d s n a := by
  let E := finiteCategoryRationalLLimitEquiv d hd n
  have h : E.toLinearMap.comp (Module.DirectLimit.of ℤ _ _ (finiteStageRationalLinearMap d n) s)=
      finiteStageAmbientRationalLMap d s n := by
    apply TensorProduct.ext'
    intro q x
    exact finiteCategoryRationalLLimitEquiv_of_tmul d hd n s q x
  exact DFunLike.congr_fun h a

include hd in
theorem finiteStageRational_lift (n : ℤ) (x : ℚ ⊗[ℤ] d.matrixAdjointData.ProjectiveSymmetricL n) :
    ∃ s a, finiteStageAmbientRationalLMap d s n a=x := by
  let E := finiteCategoryRationalLLimitEquiv d hd n
  obtain ⟨s,a,ha⟩ := Module.DirectLimit.exists_of (E.symm x)
  refine ⟨s,a,?_⟩
  rw [← finiteCategoryRationalLLimitEquiv_of d hd n s a,ha]
  exact E.apply_symm_apply x

include hd in
theorem finiteStageRational_zero (n : ℤ) (s : Finset C) (a : ℚ ⊗[ℤ] StageLGroup d n s)
    (h : finiteStageAmbientRationalLMap d s n a=0) :
    ∃ t, ∃ hst : s⊆t, finiteStageRationalLinearMap d n s t hst a=0 := by
  let E := finiteCategoryRationalLLimitEquiv d hd n
  have he : Module.DirectLimit.of ℤ _ _ (finiteStageRationalLinearMap d n) s a=0 := by
    apply E.injective
    rw [map_zero,finiteCategoryRationalLLimitEquiv_of d hd n s a,h]
  exact Module.DirectLimit.of.zero_exact he

end Novikov
