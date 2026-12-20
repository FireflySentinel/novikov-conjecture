module

public import Novikov.SurgeryRelativeTop
public import Novikov.SurgeryRetract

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

abbrev relativeSurgeryCompareChain : ProjectiveChain (C:=C) :=
  homotopyCofiber (relativeTopInteriorMap d p ht hTop hX)

def relativeSurgeryCompare :
    relativeSurgeryInterior d p ht hTop hX ⟶ relativeSurgeryCompareChain d p ht hTop hX :=
  chainConeMap (𝟙 _) (complexTruncationInclusion p.chain t)
    ((relativeTopTruncationMap_comp d p ht hTop hX).trans (Category.id_comp _).symm)

@[reassoc]
theorem relativeSurgeryInclusion_compare :
    relativeSurgeryInclusion d p ht hTop hX ≫ relativeSurgeryCompare d p ht hTop hX =
      p.inclusion ≫ inr (relativeTopInteriorMap d p ht hTop hX) := by
  unfold relativeSurgeryInclusion relativeSurgeryCompare
  have h : inr (relativeTopTruncationMap d p ht hTop hX) ≫
      chainConeMap (𝟙 (relativeTopDual d p t)) (complexTruncationInclusion p.chain t)
        ((relativeTopTruncationMap_comp d p ht hTop hX).trans (Category.id_comp _).symm) =
      complexTruncationInclusion p.chain t ≫ inr (relativeTopInteriorMap d p ht hTop hX) := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact chainConeMap_inr (𝟙 (relativeTopDual d p t)) (complexTruncationInclusion p.chain t)
      ((relativeTopTruncationMap_comp d p ht hTop hX).trans (Category.id_comp _).symm) i
  rw [Category.assoc, h, ← Category.assoc, complexTruncationLift_inclusion]

set_option backward.isDefEq.respectTransparency false in
def relativeSurgeryGradedRetract (i : ℤ) :
    (relativeSurgeryCompareChain d p ht hTop hX).X i ⟶
      (relativeSurgeryInterior d p ht hTop hX).X i :=
  let a := relativeTopTruncationMap d p ht hTop hX
  let b := relativeTopInteriorMap d p ht hTop hX
  let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  fstX b i (i-1) hij ≫ inlX a (i-1) i hij +
    sndX b i ≫ complexTruncationProjection p.chain t i ≫ inrX a i

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem relativeSurgeryGradedRetract_inl (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (relativeTopInteriorMap d p ht hTop hX) j i hij ≫
      relativeSurgeryGradedRetract d p ht hTop hX i =
        inlX (relativeTopTruncationMap d p ht hTop hX) j i hij := by
  have hj : j = i-1 := by have hh : j+1=i := hij; omega
  subst j
  simp only [relativeSurgeryGradedRetract, comp_add, inlX_fstX_assoc,
    inlX_sndX_assoc, zero_comp, add_zero]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem relativeSurgeryGradedRetract_inr (i : ℤ) :
    inrX (relativeTopInteriorMap d p ht hTop hX) i ≫
      relativeSurgeryGradedRetract d p ht hTop hX i =
        complexTruncationProjection p.chain t i ≫ inrX (relativeTopTruncationMap d p ht hTop hX) i := by
  simp only [relativeSurgeryGradedRetract, comp_add, inrX_fstX_assoc,
    inrX_sndX_assoc, zero_comp, zero_add]

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryCompare_retract (i : ℤ) :
    (relativeSurgeryCompare d p ht hTop hX).f i ≫ relativeSurgeryGradedRetract d p ht hTop hX i =
      𝟙 _ := by
  let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  apply ext_from_X (relativeTopTruncationMap d p ht hTop hX) (i-1) i hij
  · unfold relativeSurgeryCompare
    rw [← Category.assoc, chainConeMap_inl]
    simp only [HomologicalComplex.id_f, Category.id_comp]
    exact (relativeSurgeryGradedRetract_inl d p ht hTop hX i (i-1) hij).trans (Category.comp_id _).symm
  · unfold relativeSurgeryCompare
    rw [← Category.assoc, chainConeMap_inr, Category.assoc, relativeSurgeryGradedRetract_inr]
    change complexTruncationComponent p.chain t i ≫
      complexTruncationProjection p.chain t i ≫ inrX (relativeTopTruncationMap d p ht hTop hX) i =
      inrX (relativeTopTruncationMap d p ht hTop hX) i ≫ 𝟙 _
    rw [← Category.assoc, complexTruncationComponent_identity, Category.id_comp, Category.comp_id]

theorem relativeSurgeryCompare_isZeroAbove {i : ℤ} (hi : t < i) :
    IsZero ((relativeSurgeryCompareChain d p ht hTop hX).X i) := by
  apply HomologicalComplex.homotopyCofiber.isZero_X (relativeTopInteriorMap d p ht hTop hX) i
  · exact hTop i hi
  · intro j h
    have hh : j+1=i := h
    exact relativeTopDual_isZero d p t (show j ≠ 1-t by omega)

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryCompare_reverseRetract {i : ℤ} (hi : i ≠ t) :
    relativeSurgeryGradedRetract d p ht hTop hX i ≫ (relativeSurgeryCompare d p ht hTop hX).f i =
      𝟙 _ := by
  by_cases hit : i < t
  · let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X (relativeTopInteriorMap d p ht hTop hX) (i-1) i hij
    · rw [← Category.assoc, relativeSurgeryGradedRetract_inl]
      unfold relativeSurgeryCompare
      rw [chainConeMap_inl, HomologicalComplex.id_f, Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [← Category.assoc, relativeSurgeryGradedRetract_inr, Category.assoc]
      unfold relativeSurgeryCompare
      rw [chainConeMap_inr]
      change complexTruncationProjection p.chain t i ≫ complexTruncationComponent p.chain t i ≫
        inrX (relativeTopInteriorMap d p ht hTop hX) i =
        inrX (relativeTopInteriorMap d p ht hTop hX) i ≫ 𝟙 _
      rw [← Category.assoc, complexTruncationProjection_identity p.chain hit,
        Category.id_comp, Category.comp_id]
  · exact (relativeSurgeryCompare_isZeroAbove d p ht hTop hX (show t < i by omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryPairing_restrict (n : ℤ)
    (b : GradedPairing d (relativeSurgeryCompareChain d p ht hTop hX) n)
    (hb : ∀ q, q.val.1=t ∨ q.val.2=t → b q=0) :
    pushPairing d (relativeSurgeryCompare d p ht hTop hX) n
      (gradedPullPairing d (relativeSurgeryGradedRetract d p ht hTop hX) n b) = b := by
  apply pushPairing_gradedPull d
  intro q
  by_cases hq : q.val.1 = t ∨ q.val.2 = t
  · rw [hb q hq, zero_comp, comp_zero]
  · push Not at hq
    rw [relativeSurgeryCompare_reverseRetract d p ht hTop hX hq.1,
      relativeSurgeryCompare_reverseRetract d p ht hTop hX hq.2,
      projectiveAdjoint_id, Category.id_comp, Category.comp_id]

end Novikov.AdditiveAdjoint
