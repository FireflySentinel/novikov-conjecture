module

public import Novikov.SurgeryPairing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject (Karoubi C)]
    [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem cofiber_splitIdentity {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    fstX f i j hij ≫ inlX f j i hij + sndX f i ≫ inrX f i = 𝟙 (HomologicalComplex.homotopyCofiber f).X i := by
  apply ext_to_X f i j hij
  · change _ = 𝟙 (HomologicalComplex.homotopyCofiber.X f i) ≫ _
    simp only [add_comp,Category.assoc,inlX_fstX,inrX_fstX,Category.comp_id,comp_zero,add_zero,Category.id_comp]
  · change _ = 𝟙 (HomologicalComplex.homotopyCofiber.X f i) ≫ _
    simp only [add_comp,Category.assoc,inlX_sndX,inrX_sndX,Category.comp_id,comp_zero,zero_add,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryGradedRetract (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) (i : ℤ) :
    (projectiveSurgeryPairChain d X ht hb φ).X i ⟶ (projectiveSurgeryChain d X ht hb φ).X i :=
  let a := projectiveTopTruncationArrow d X ht hb φ
  let b := projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ
  let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  fstX b i (i-1) hij ≫ inlX a (i-1) i hij + sndX b i ≫ complexTruncationProjection X t i ≫ inrX a i

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem projectiveSurgeryGradedRetract_inl (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) j i hij ≫
      projectiveSurgeryGradedRetract d X ht hb φ i =
        inlX (projectiveTopTruncationArrow d X ht hb φ) j i hij := by
  have hj : j = i-1 := by have hh : j+1=i := hij; omega
  subst j
  simp only [projectiveSurgeryGradedRetract, comp_add,inlX_fstX_assoc,inlX_sndX_assoc,
    zero_comp,add_zero]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem projectiveSurgeryGradedRetract_inr (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) (i : ℤ) :
    inrX (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) i ≫
      projectiveSurgeryGradedRetract d X ht hb φ i =
        complexTruncationProjection X t i ≫ inrX (projectiveTopTruncationArrow d X ht hb φ) i := by
  simp only [projectiveSurgeryGradedRetract, comp_add,inrX_fstX_assoc,inrX_sndX_assoc,
    zero_comp,zero_add]

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryPairMap_retract (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) (i : ℤ) :
    (projectiveSurgeryPairMap d X ht hb φ).f i ≫
      projectiveSurgeryGradedRetract d X ht hb φ i = 𝟙 _ := by
  let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  apply ext_from_X (projectiveTopTruncationArrow d X ht hb φ) (i-1) i hij
  · unfold projectiveSurgeryPairMap
    rw [← Category.assoc,chainConeMap_inl]
    simp only [HomologicalComplex.id_f,Category.id_comp]
    exact (projectiveSurgeryGradedRetract_inl d X ht hb φ i (i-1) hij).trans (Category.comp_id _).symm
  · unfold projectiveSurgeryPairMap
    rw [← Category.assoc,chainConeMap_inr,Category.assoc,projectiveSurgeryGradedRetract_inr]
    change complexTruncationComponent X t i ≫
      complexTruncationProjection X t i ≫ inrX (projectiveTopTruncationArrow d X ht hb φ) i =
      inrX (projectiveTopTruncationArrow d X ht hb φ) i ≫ 𝟙 _
    rw [← Category.assoc,complexTruncationComponent_identity,Category.id_comp,Category.comp_id]

theorem projectiveSurgeryPairMap_isZeroAbove (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X)
    {i : ℤ} (hi : t < i) :
    IsZero ((projectiveSurgeryPairChain d X ht hb φ).X i) := by
  apply HomologicalComplex.homotopyCofiber.isZero_X
    (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) i
  · exact hb i hi
  · intro j h
    have hh : j+1=i := h
    exact projectiveTopDual_isZero d X t (show j ≠ -t by omega)

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryPairMap_reverseRetract (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X)
    {i : ℤ} (hi : i ≠ t) :
    projectiveSurgeryGradedRetract d X ht hb φ i ≫
      (projectiveSurgeryPairMap d X ht hb φ).f i = 𝟙 _ := by
  by_cases hit : i < t
  · let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) (i-1) i hij
    · rw [← Category.assoc,projectiveSurgeryGradedRetract_inl]
      unfold projectiveSurgeryPairMap
      rw [chainConeMap_inl,HomologicalComplex.id_f,Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [← Category.assoc,projectiveSurgeryGradedRetract_inr,Category.assoc]
      unfold projectiveSurgeryPairMap
      rw [chainConeMap_inr]
      change complexTruncationProjection X t i ≫ complexTruncationComponent X t i ≫
        inrX (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) i =
        inrX (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ) i ≫ 𝟙 _
      rw [← Category.assoc,complexTruncationProjection_identity X hit,Category.id_comp,Category.comp_id]
  · exact (projectiveSurgeryPairMap_isZeroAbove d X ht hb φ (show t < i by omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryPairing_restrict (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) (n : ℤ)
    (p : GradedPairing d (projectiveSurgeryPairChain d X ht hb φ) n)
    (hp : ∀ q, q.val.1 = t ∨ q.val.2 = t → p q=0) :
    pushPairing d (projectiveSurgeryPairMap d X ht hb φ) n
      (gradedPullPairing d (projectiveSurgeryGradedRetract d X ht hb φ) n p) = p := by
  apply pushPairing_gradedPull d
  intro q
  by_cases hq : q.val.1 = t ∨ q.val.2 = t
  · rw [hp q hq,zero_comp,comp_zero]
  · push Not at hq
    rw [projectiveSurgeryPairMap_reverseRetract d X ht hb φ hq.1,
      projectiveSurgeryPairMap_reverseRetract d X ht hb φ hq.2,projectiveAdjoint_id,Category.id_comp,Category.comp_id]

end Novikov.AdditiveAdjoint
