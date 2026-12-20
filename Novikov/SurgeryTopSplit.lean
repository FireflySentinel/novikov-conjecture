module

public import Novikov.SurgeryTruncation
public import Novikov.SurgerySplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] [HasFiniteBiproducts V]

def chainTopGradedSection (X : ChainComplex V ℤ) (t i : ℤ) :
    (chainConcentrated (X.X t) t).X i ⟶ X.X i :=
  if hi : i=t then chainTopSection X hi else 0

omit [HasFiniteBiproducts V] in
theorem chainTopGradedSection_projection (X : ChainComplex V ℤ) (t i : ℤ)
    (ht : ∀ j, t < j → IsZero (X.X j)) :
    chainTopGradedSection X t i ≫ (chainTopProjection X t ht).f i = 𝟙 _ := by
  by_cases hi : i=t
  · unfold chainTopGradedSection
    rw [dite_eq_left hi]
    exact chainTopSection_projection X ht hi
  · exact (chainConcentrated_isZero (X.X t) hi).eq_of_src _ _

omit [HasFiniteBiproducts V] in
theorem chainTopGradedSection_truncation (X : ChainComplex V ℤ) (t i : ℤ) :
    chainTopGradedSection X t i ≫ complexTruncationProjection X t i = 0 := by
  by_cases hi : i=t
  · exact (complexTruncationObj_isZero X (le_of_eq hi.symm)).eq_of_tgt _ _
  · unfold chainTopGradedSection
    rw [dite_eq_right hi,zero_comp]

omit [HasFiniteBiproducts V] in
theorem chainTopGradedSection_split_identity (X : ChainComplex V ℤ) (t i : ℤ)
    (ht : ∀ j, t < j → IsZero (X.X j)) :
    complexTruncationProjection X t i ≫ complexTruncationComponent X t i +
      (chainTopProjection X t ht).f i ≫ chainTopGradedSection X t i = 𝟙 _ := by
  rcases lt_trichotomy i t with hlt | he | hgt
  · rw [complexTruncationProjection_identity X hlt,chainTopProjection_zero X ht (ne_of_lt hlt),
      zero_comp,add_zero]
  · have hz : complexTruncationProjection X t i = 0 :=
      (complexTruncationObj_isZero X (le_of_eq he.symm)).eq_of_tgt _ _
    unfold chainTopGradedSection
    rw [dite_eq_left he,hz,zero_comp,zero_add]
    exact chainTopProjection_section X ht he
  · exact (ht i hgt).eq_of_src _ _

omit [HasFiniteBiproducts V] in
def chainTopSplitting (X : ChainComplex V ℤ) (t : ℤ)
    (ht : ∀ j, t < j → IsZero (X.X j)) :
    DegreewiseSplit (complexTruncationInclusion X t) (chainTopProjection X t ht) where
  retract := complexTruncationProjection X t
  sectionHom := chainTopGradedSection X t
  inclusion_retract i := complexTruncationComponent_identity X t i
  section_projection i := chainTopGradedSection_projection X t i ht
  inclusion_projection i := congrArg (fun f => HomologicalComplex.Hom.f f i)
    (chainTruncation_topProjection_zero X t ht)
  section_retract i := chainTopGradedSection_truncation X t i
  split_identity i := chainTopGradedSection_split_identity X t i ht

def chainTopExtensionIso (X : ChainComplex V ℤ) (t : ℤ)
    (ht : ∀ j, t < j → IsZero (X.X j)) : extensionChain (chainTopSplitting X t ht).datum ≅ X :=
  (chainTopSplitting X t ht).chainIso

end Novikov
