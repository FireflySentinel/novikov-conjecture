module

public import Novikov.FiniteStageCornerNaturality

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical TensorProduct

namespace Novikov

open FiniteCategoryProjectives ProjectiveLFunctor

universe v

variable {C D : Type} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
    [Fintype C] [Fintype D] (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (F : C ⥤ D) [F.Additive]
    (hF : ∀ {i j : C} (f : i ⟶ j), F.map (d.adj i j f)=d'.adj (F.obj i) (F.obj j) (F.map f))
    (m : GeneratorRing d →⋆ₙ+* GeneratorRing d')
    (hm : ∀ {i j : C} (f : i ⟶ j), m (corner d i j f)=corner d' (F.obj i) (F.obj j) (F.map f))

include hm in
set_option backward.isDefEq.respectTransparency false in
theorem finiteCategoryProjectiveLEquiv_natural_of_corner (n : ℤ)
    (a : d.matrixAdjointData.ProjectiveSymmetricL n) :
    ringLMap m n (finiteCategoryProjectiveLEquiv d n a)=
      finiteCategoryProjectiveLEquiv d' n (Novikov.projectiveSymmetricLMap F d d' hF n a) := by
  let M := padAdjointMap d
  let N := entrywiseAdjointMap m
  let M' := adjointMapFromFunctor F d d' hF
  let N' := padAdjointMap d'
  have he : M.comp N=M'.comp N' := by
    apply adjointMap_eq_of_fields
    · rfl
    · intro X Y f
      apply heq_of_eq
      apply Mat_.hom_ext
      intro i j
      exact hm (f i j)
  change ProjectiveLFunctor.projectiveSymmetricLMap N.duality n (ProjectiveLFunctor.projectiveSymmetricLMap M.duality n a)=
    ProjectiveLFunctor.projectiveSymmetricLMap N'.duality n (Novikov.projectiveSymmetricLMap F d d' hF n a)
  rw [← adjointMapFromFunctor_LMap F d d' hF n,← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,
    ← AdjointMap.projectiveSymmetricLMap_comp,← AdjointMap.projectiveSymmetricLMap_comp,he]

end Novikov
