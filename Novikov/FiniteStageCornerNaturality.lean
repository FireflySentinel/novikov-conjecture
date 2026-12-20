module

public import Novikov.FiniteStageGeneratorCorner

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.FiniteCategoryProjectives Novikov.ProjectiveLFunctor
open scoped Classical TensorProduct

namespace Novikov

universe u v w

theorem adjointMap_eq_of_fields {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D}
    (M N : AdjointMap d d') (hobj : M.obj=N.obj)
    (hm : ∀ X Y (f : X ⟶ Y), HEq (M.map f) (N.map f)) : M=N := by
  cases M with
  | mk X f hf ha =>
    cases N with
    | mk Y g hg hb =>
      dsimp at hobj hm
      subst Y
      have he : @f=@g := by
        funext X Y
        ext h
        exact heq_iff_eq.mp (hm X Y h)
      subst g
      rfl

section Stages

variable {C : Type} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

local instance finiteStageFintype (s : Finset C) : Fintype (finiteFullSubcategory s) :=
  Fintype.ofEquiv {x // x∈s} ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.obj,x.property⟩,fun _ => rfl,fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem finiteStageGeneratorCorner_natural {s t : Finset C} (h : s ⊆ t) (n : ℤ)
    (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n) :
    ringLMap (stageGeneratorCorner d h) n (finiteCategoryProjectiveLEquiv (finiteFullAdjoint d s) n x)=
      finiteCategoryProjectiveLEquiv (finiteFullAdjoint d t) n (finiteStageLMap d h n x) := by
  let d₀ := finiteFullAdjoint d s
  let d₁ := finiteFullAdjoint d t
  let M := padAdjointMap d₀
  let N := entrywiseAdjointMap (stageGeneratorCorner d h)
  let M' := adjointMapFromFunctor (finiteStageTransition h) d₀ d₁ (fun _ => rfl)
  let N' := padAdjointMap d₁
  have he : M.comp N=M'.comp N' := by
    apply adjointMap_eq_of_fields
    · rfl
    · intro X Y f
      apply heq_of_eq
      apply Mat_.hom_ext
      intro i j
      exact stageGeneratorCorner_corner d h (f i j)
  change ProjectiveLFunctor.projectiveSymmetricLMap N.duality n (ProjectiveLFunctor.projectiveSymmetricLMap M.duality n x)=
    ProjectiveLFunctor.projectiveSymmetricLMap N'.duality n (finiteStageLMap d h n x)
  have hf : ProjectiveLFunctor.projectiveSymmetricLMap M'.duality n=finiteStageLMap d h n :=
    adjointMapFromFunctor_LMap (finiteStageTransition h) d₀ d₁ (fun _ => rfl) n
  rw [← hf,← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,
    ← AdjointMap.projectiveSymmetricLMap_comp,← AdjointMap.projectiveSymmetricLMap_comp,he]

end Stages
end Novikov
