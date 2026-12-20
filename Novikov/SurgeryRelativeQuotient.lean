module

public import Novikov.SurgeryRelativeRetract
public import Novikov.SurgeryTopSplit
public import Novikov.SurgeryConeSplit
public import Novikov.SurgeryDualSplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {t : ℤ} (ht : 1 < t) (hTop : ∀ j, t < j → IsZero (p.chain.X j))
  (hX : ∀ j : ℤ, j ≠ 0 → IsZero (p.boundaryChain.X j))

abbrev relativeSurgeryTopQuotient : ProjectiveChain (C:=C) := chainConcentrated (p.chain.X t) t

theorem relativeTopInteriorMap_topProjection :
    relativeTopInteriorMap d p ht hTop hX ≫ chainTopProjection p.chain t hTop = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=t
  · exact (relativeTopDual_isZero d p t (show i ≠ 1-t by omega)).eq_of_src _ _
  · exact (chainConcentrated_isZero (p.chain.X t) hi).eq_of_tgt _ _

def relativeSurgeryQuotient :
    relativeSurgeryCompareChain d p ht hTop hX ⟶ relativeSurgeryTopQuotient d p (t:=t) :=
  desc _ (chainTopProjection p.chain t hTop)
    (Homotopy.ofEq (relativeTopInteriorMap_topProjection d p ht hTop hX))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem relativeSurgeryQuotient_inl {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (relativeTopInteriorMap d p ht hTop hX) j i hij ≫
      (relativeSurgeryQuotient d p ht hTop hX).f i = 0 :=
  inlX_desc_f _ _ _ _ _ hij

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem relativeSurgeryQuotient_inr (i : ℤ) :
    inrX (relativeTopInteriorMap d p ht hTop hX) i ≫ (relativeSurgeryQuotient d p ht hTop hX).f i =
      (chainTopProjection p.chain t hTop).f i :=
  inrX_desc_f _ _ _ i

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryCompare_quotient :
    relativeSurgeryCompare d p ht hTop hX ≫ relativeSurgeryQuotient d p ht hTop hX = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  apply ext_from_X (relativeTopTruncationMap d p ht hTop hX) j i hij
  · change _ ≫ ((relativeSurgeryCompare d p ht hTop hX).f i ≫
      (relativeSurgeryQuotient d p ht hTop hX).f i) = _ ≫ (0 : _ ⟶ _)
    unfold relativeSurgeryCompare
    rw [chainConeMap_inl_assoc,relativeSurgeryQuotient_inl,comp_zero,comp_zero]
  · change _ ≫ ((relativeSurgeryCompare d p ht hTop hX).f i ≫
      (relativeSurgeryQuotient d p ht hTop hX).f i) = _ ≫ (0 : _ ⟶ _)
    unfold relativeSurgeryCompare
    rw [chainConeMap_inr_assoc,relativeSurgeryQuotient_inr,comp_zero]
    exact congrArg (fun m => HomologicalComplex.Hom.f m i) (chainTruncation_topProjection_zero p.chain t hTop)

set_option backward.isDefEq.respectTransparency false in
def relativeSurgeryQuotientSplitting :
    DegreewiseSplit (relativeSurgeryCompare d p ht hTop hX) (relativeSurgeryQuotient d p ht hTop hX) where
  retract := relativeSurgeryGradedRetract d p ht hTop hX
  sectionHom i := chainTopGradedSection p.chain t i ≫ inrX (relativeTopInteriorMap d p ht hTop hX) i
  inclusion_retract := relativeSurgeryCompare_retract d p ht hTop hX
  section_projection i := by
    rw [Category.assoc,relativeSurgeryQuotient_inr]
    exact chainTopGradedSection_projection p.chain t i hTop
  inclusion_projection i := congrArg (fun m => HomologicalComplex.Hom.f m i)
    (relativeSurgeryCompare_quotient d p ht hTop hX)
  section_retract i := by
    rw [Category.assoc,relativeSurgeryGradedRetract_inr,← Category.assoc,
      chainTopGradedSection_truncation,zero_comp]
  split_identity i := by
    let j := i-1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    let a := relativeTopTruncationMap d p ht hTop hX
    let b := relativeTopInteriorMap d p ht hTop hX
    apply ext_from_X b j i hij
    · rw [comp_add,relativeSurgeryGradedRetract_inl_assoc,relativeSurgeryQuotient_inl_assoc,zero_comp,add_zero]
      unfold relativeSurgeryCompare
      rw [chainConeMap_inl,HomologicalComplex.id_f,Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [comp_add,relativeSurgeryGradedRetract_inr_assoc,relativeSurgeryQuotient_inr_assoc]
      unfold relativeSurgeryCompare
      rw [chainConeMap_inr]
      change complexTruncationProjection p.chain t i ≫ complexTruncationComponent p.chain t i ≫ inrX b i +
        (chainTopProjection p.chain t hTop).f i ≫ chainTopGradedSection p.chain t i ≫ inrX b i = inrX b i ≫ 𝟙 _
      rw [← Category.assoc (complexTruncationProjection p.chain t i),
        ← Category.assoc ((chainTopProjection p.chain t hTop).f i),← add_comp,
        chainTopGradedSection_split_identity p.chain t i hTop,Category.id_comp]
      exact (Category.comp_id _).symm

end Novikov.AdditiveAdjoint
