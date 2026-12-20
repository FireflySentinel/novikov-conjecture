module

public import Novikov.LabelledTransportStage
public import Novikov.FiniteStageCornerNaturality
public import Novikov.MatchingCoefficient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open FiniteCategoryProjectives FiniteTransportProjectives ProjectiveLFunctor

variable {G S A B : Type} [Group G] [MulAction G S] [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    {ι : Type} [Fintype ι] (x : ι → S) (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

def labelledCoefficientFunctor : labelledTransportCategory α x ⥤ labelledTransportCategory β x where
  obj i := i
  map a := InducedCategory.homMk ((transportCoefficientFunctor α β f hf).map a.hom)
  map_id _ := InducedCategory.hom_ext ((transportCoefficientFunctor α β f hf).map_id _)
  map_comp a b := InducedCategory.hom_ext ((transportCoefficientFunctor α β f hf).map_comp a.hom b.hom)

instance labelledCoefficientFunctor_additive : (labelledCoefficientFunctor α β x f hf).Additive where
  map_add := by intros; exact InducedCategory.hom_ext ((transportCoefficientFunctor α β f hf).map_add)

omit [Fintype ι] in
theorem labelledCoefficientFunctor_adjoint {i j : labelledTransportCategory α x} (a : i ⟶ j) :
    (labelledCoefficientFunctor α β x f hf).map ((labelledTransportAdjoint α x).adj i j a)=
      (labelledTransportAdjoint β x).adj _ _ ((labelledCoefficientFunctor α β x f hf).map a) :=
  InducedCategory.hom_ext (transportCoefficientFunctor_adjoint α β f hf a.hom)

def labelledGeneratorCoefficientMap : GeneratorRing (labelledTransportAdjoint α x) →⋆ₙ+*
    GeneratorRing (labelledTransportAdjoint β x) :=
  (labelledGeneratorMatchingEquiv β x).symm.toNonUnitalStarRingHom.comp
    ((NonUnitalStarRingHom.ofClass (matchingUnitalCoefficientHom α β x f hf)).comp
      (labelledGeneratorMatchingEquiv α x).toNonUnitalStarRingHom)

set_option backward.isDefEq.respectTransparency false in
theorem labelledGeneratorCoefficientMap_entry (a : GeneratorRing (labelledTransportAdjoint α x))
    (i j : labelledTransportCategory α x) :
    generatorHom (labelledTransportAdjoint β x) (labelledGeneratorCoefficientMap α β x f hf a) i j=
      (labelledCoefficientFunctor α β x f hf).map (generatorHom (labelledTransportAdjoint α x) a i j) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem labelledGeneratorCoefficientMap_corner {i j : labelledTransportCategory α x} (a : i ⟶ j) :
    labelledGeneratorCoefficientMap α β x f hf (corner (labelledTransportAdjoint α x) i j a)=
      corner (labelledTransportAdjoint β x) i j ((labelledCoefficientFunctor α β x f hf).map a) := by
  apply (Function.LeftInverse.injective (ofGeneratorHom_hom (labelledTransportAdjoint β x)))
  apply Mat_.hom_ext
  intro k l
  rw [labelledGeneratorCoefficientMap_entry]
  by_cases hki : k=i
  · subst k
    by_cases hlj : l=j
    · subst l
      rw [corner_entry,corner_entry]
    · have h₀ := corner_entry_zero (labelledTransportAdjoint α x) i j i l a (.inr hlj)
      have h₁ := corner_entry_zero (labelledTransportAdjoint β x) i j i l
        ((labelledCoefficientFunctor α β x f hf).map a) (.inr hlj)
      rw [h₀,h₁]
      exact (labelledCoefficientFunctor α β x f hf).map_zero _ _
  · have h₀ := corner_entry_zero (labelledTransportAdjoint α x) i j k l a (.inl hki)
    have h₁ := corner_entry_zero (labelledTransportAdjoint β x) i j k l
      ((labelledCoefficientFunctor α β x f hf).map a) (.inl hki)
    rw [h₀,h₁]
    exact (labelledCoefficientFunctor α β x f hf).map_zero _ _

def labelledCoefficientLMap (n : ℤ) :
    (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n →+
      (labelledTransportAdjoint β x).matrixAdjointData.ProjectiveSymmetricL n :=
  Novikov.projectiveSymmetricLMap (labelledCoefficientFunctor α β x f hf)
    (labelledTransportAdjoint α x) (labelledTransportAdjoint β x)
    (labelledCoefficientFunctor_adjoint α β x f hf) n

set_option backward.isDefEq.respectTransparency false in
theorem labelledGeneratorCoefficientMap_natural (n : ℤ)
    (a : (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n) :
    ringLMap (labelledGeneratorCoefficientMap α β x f hf) n
      (finiteCategoryProjectiveLEquiv (labelledTransportAdjoint α x) n a)=
      finiteCategoryProjectiveLEquiv (labelledTransportAdjoint β x) n
        (labelledCoefficientLMap α β x f hf n a) := by
  let d₀ := labelledTransportAdjoint α x
  let d₁ := labelledTransportAdjoint β x
  let M := padAdjointMap d₀
  let N := entrywiseAdjointMap (labelledGeneratorCoefficientMap α β x f hf)
  let M' := adjointMapFromFunctor (labelledCoefficientFunctor α β x f hf) d₀ d₁
    (labelledCoefficientFunctor_adjoint α β x f hf)
  let N' := padAdjointMap d₁
  have he : M.comp N=M'.comp N' := by
    apply adjointMap_eq_of_fields
    · rfl
    · intro X Y m
      apply heq_of_eq
      apply Mat_.hom_ext
      intro i j
      exact labelledGeneratorCoefficientMap_corner α β x f hf (m i j)
  change ProjectiveLFunctor.projectiveSymmetricLMap N.duality n (ProjectiveLFunctor.projectiveSymmetricLMap M.duality n a)=
    ProjectiveLFunctor.projectiveSymmetricLMap N'.duality n (labelledCoefficientLMap α β x f hf n a)
  have hM' : ProjectiveLFunctor.projectiveSymmetricLMap M'.duality n=labelledCoefficientLMap α β x f hf n :=
    adjointMapFromFunctor_LMap (labelledCoefficientFunctor α β x f hf) d₀ d₁
      (labelledCoefficientFunctor_adjoint α β x f hf) n
  rw [← hM',← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,
    ← AdjointMap.projectiveSymmetricLMap_comp,← AdjointMap.projectiveSymmetricLMap_comp,he]

end Novikov
