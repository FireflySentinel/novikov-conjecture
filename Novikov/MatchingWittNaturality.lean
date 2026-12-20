module

public import Novikov.MatchingProjectiveKernel
public import Novikov.LabelledTransportCorner

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open ProjectiveLFunctor

section Transition

variable {G S A B : Type} [Group G] [MulAction G S] [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    {ι κ : Type} (e : ι ↪ κ) (y : κ → S) (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

set_option backward.isDefEq.respectTransparency false in
theorem labelledTransitionLMap_coefficient (n : ℤ) :
    (labelledCoefficientLMap α β y f hf n).comp (labelledTransitionLMap α e y n)=
      (labelledTransitionLMap β e y n).comp (labelledCoefficientLMap α β (y ∘ e) f hf n) := by
  let d := labelledTransportAdjoint α (y ∘ e)
  let d₁ := labelledTransportAdjoint α y
  let d₂ := labelledTransportAdjoint β (y ∘ e)
  let d' := labelledTransportAdjoint β y
  have h₁ := projectiveSymmetricLMap_comp d (labelledTransitionFunctor α e y)
    (labelledCoefficientFunctor α β y f hf) d₁ d' (fun _=>rfl)
      (labelledCoefficientFunctor_adjoint α β y f hf) n
  have h₂ := projectiveSymmetricLMap_comp d (labelledCoefficientFunctor α β (y ∘ e) f hf)
    (labelledTransitionFunctor β e y) d₂ d' (labelledCoefficientFunctor_adjoint α β (y ∘ e) f hf)
      (fun _=>rfl) n
  exact h₁.symm.trans h₂

theorem labelledTransitionRationalLMap_coefficient (n : ℤ) :
    (labelledCoefficientRationalLMap α β y f hf n).comp (labelledTransitionRationalLMap α e y n)=
      (labelledTransitionRationalLMap β e y n).comp (labelledCoefficientRationalLMap α β (y ∘ e) f hf n) := by
  apply TensorProduct.ext'
  intro q a
  exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (labelledTransitionLMap_coefficient α β e y f hf n) a)

end Transition

section ReducedTransition

open FiniteTransportProjectives

variable {G S A : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (y : κ → S)

def labelledReducedTransitionLMap (n : ℤ) :
    ReducedLabelledTransportL α (y ∘ e) n →ₗ[ℤ] ReducedLabelledTransportL α y n :=
  (labelledTransitionRationalLMap (cstarUnitizationAction α) e y n).restrict (fun a ha => by
    have h := DFunLike.congr_fun (labelledTransitionRationalLMap_coefficient
      (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G)) e y
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) n) a
    exact h.trans (by
      change labelledTransitionRationalLMap (AlgebraicTransport.trivialAction (G:=G)) e y n
        (labelledAugmentationLMap α (y ∘ e) n a)=0
      change labelledAugmentationLMap α (y ∘ e) n a=0 at ha
      rw [ha,map_zero]))

omit [Fintype ι] [Fintype κ] in
theorem labelledReducedTransitionLMap_ambient (n : ℤ) :
    (labelledReducedAmbientLMap α y n).comp (labelledReducedTransitionLMap α e y n)=
      labelledReducedAmbientLMap α (y ∘ e) n := by
  apply LinearMap.ext
  intro a
  exact Subtype.ext (DFunLike.congr_fun (labelledTransitionRationalLMap_ambient (cstarUnitizationAction α) e y n) a.val)

def matchingUnitalCorner : matchingUnitalAlgebra (cstarUnitizationAction α) (y ∘ e) →⋆ₙₐ[ℂ]
    matchingUnitalAlgebra (cstarUnitizationAction α) y :=
  matchingCornerMap (cstarUnitizationAction α) e (fun _=>rfl)

theorem matchingUnitizationInclusion_corner :
    (matchingUnitalCorner α e y).comp (matchingUnitizationInclusion α (y ∘ e))=
      (matchingUnitizationInclusion α y).comp (matchingCornerMap α e (fun _=>rfl)) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change extendMatrix e (a.val.map (crossedCStarUnitizationInclusion α)) i j=
    crossedCStarUnitizationInclusion α (extendMatrix e a.val i j)
  by_cases hi : i∈Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j∈Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [extendMatrix_apply,extendMatrix_apply]
      rfl
    · rw [extendMatrix_right_zero _ _ _ _ hj,extendMatrix_right_zero _ _ _ _ hj,map_zero]
  · rw [extendMatrix_left_zero _ _ _ _ hi,extendMatrix_left_zero _ _ _ _ hi,map_zero]

end ReducedTransition
end Novikov
