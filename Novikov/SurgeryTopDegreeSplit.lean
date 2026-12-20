module

public import Novikov.SurgeryTopDegree
public import Novikov.SurgeryQuotient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject (Karoubi C)]
  [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasFiniteBiproducts C] in
theorem projectiveTopDegree_isotropic (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) :
    projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ ≫ chainTopProjection X t hb = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = m-t
  · exact (chainConcentrated_isZero (X.X t) (show i ≠ t by omega)).eq_of_tgt _ _
  · exact (projectiveTopDualDegree_isZero d X m t hi).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def surgeryConeRetract (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) (i : ℤ) :
    (surgeryFullCone d X hb φ).X i ⟶ (surgeryTruncatedCone d X ht hb φ).X i :=
  let a := projectiveTopDegreeArrow d X ht hb φ
  let b := projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ
  let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  fstX b i (i-1) hij ≫ inlX a (i-1) i hij + sndX b i ≫ complexTruncationProjection X t i ≫ inrX a i

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem surgeryConeRetract_inl (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) j i hij ≫
      surgeryConeRetract d X ht hb φ i =
        inlX (projectiveTopDegreeArrow d X ht hb φ) j i hij := by
  have hj : j = i-1 := by have hh : j+1=i := hij; omega
  subst j
  simp only [surgeryConeRetract, comp_add,inlX_fstX_assoc,inlX_sndX_assoc,
    zero_comp,add_zero]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem surgeryConeRetract_inr (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) (i : ℤ) :
    inrX (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) i ≫
      surgeryConeRetract d X ht hb φ i =
        complexTruncationProjection X t i ≫ inrX (projectiveTopDegreeArrow d X ht hb φ) i := by
  simp only [surgeryConeRetract, comp_add,inrX_fstX_assoc,inrX_sndX_assoc,
    zero_comp,zero_add]

set_option backward.isDefEq.respectTransparency false in
theorem surgeryConeInclusion_retract (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) (i : ℤ) :
    (surgeryConeInclusion d X ht hb φ).f i ≫
      surgeryConeRetract d X ht hb φ i = 𝟙 _ := by
  let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  apply ext_from_X (projectiveTopDegreeArrow d X ht hb φ) (i-1) i hij
  · unfold surgeryConeInclusion
    rw [← Category.assoc,chainConeMap_inl]
    simp only [HomologicalComplex.id_f,Category.id_comp]
    exact (surgeryConeRetract_inl d X ht hb φ i (i-1) hij).trans (Category.comp_id _).symm
  · unfold surgeryConeInclusion
    rw [← Category.assoc,chainConeMap_inr,Category.assoc,surgeryConeRetract_inr]
    change complexTruncationComponent X t i ≫
      complexTruncationProjection X t i ≫ inrX (projectiveTopDegreeArrow d X ht hb φ) i =
      inrX (projectiveTopDegreeArrow d X ht hb φ) i ≫ 𝟙 _
    rw [← Category.assoc,complexTruncationComponent_identity,Category.id_comp,Category.comp_id]

theorem surgeryFullCone_isZeroAbove (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X)
    {i : ℤ} (hi : t < i) :
    IsZero ((surgeryFullCone d X hb φ).X i) := by
  apply HomologicalComplex.homotopyCofiber.isZero_X
    (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) i
  · exact hb i hi
  · intro j h
    have hh : j+1=i := h
    exact projectiveTopDualDegree_isZero d X m t (show j ≠ m-t by omega)

set_option backward.isDefEq.respectTransparency false in
theorem surgeryConeRetract_inclusion (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X)
    {i : ℤ} (hi : i ≠ t) :
    surgeryConeRetract d X ht hb φ i ≫
      (surgeryConeInclusion d X ht hb φ).f i = 𝟙 _ := by
  by_cases hit : i < t
  · let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) (i-1) i hij
    · rw [← Category.assoc,surgeryConeRetract_inl]
      unfold surgeryConeInclusion
      rw [chainConeMap_inl,HomologicalComplex.id_f,Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [← Category.assoc,surgeryConeRetract_inr,Category.assoc]
      unfold surgeryConeInclusion
      rw [chainConeMap_inr]
      change complexTruncationProjection X t i ≫ complexTruncationComponent X t i ≫
        inrX (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) i =
        inrX (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) i ≫ 𝟙 _
      rw [← Category.assoc,complexTruncationProjection_identity X hit,Category.id_comp,Category.comp_id]
  · exact (surgeryFullCone_isZeroAbove d X ht hb φ (show t < i by omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
theorem surgeryPairing_restrict (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) (n : ℤ)
    (p : GradedPairing d (surgeryFullCone d X hb φ) n)
    (hp : ∀ q, q.val.1 = t ∨ q.val.2 = t → p q=0) :
    pushPairing d (surgeryConeInclusion d X ht hb φ) n
      (gradedPullPairing d (surgeryConeRetract d X ht hb φ) n p) = p := by
  apply pushPairing_gradedPull d
  intro q
  by_cases hq : q.val.1 = t ∨ q.val.2 = t
  · rw [hp q hq,zero_comp,comp_zero]
  · push Not at hq
    rw [surgeryConeRetract_inclusion d X ht hb φ hq.1,
      surgeryConeRetract_inclusion d X ht hb φ hq.2,projectiveAdjoint_id,Category.id_comp,Category.comp_id]

def surgeryConeProjection (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) :
    surgeryFullCone d X hb φ ⟶ chainConcentrated (X.X t) t :=
  desc _ (chainTopProjection X t hb) (Homotopy.ofEq
    ((Category.assoc _ _ _).trans (projectiveTopDegree_isotropic d X ht hb φ)))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem surgeryConeProjection_inl (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) j i hij ≫
      (surgeryConeProjection d X ht hb φ).f i = 0 :=
  inlX_desc_f _ _ _ _ _ hij

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem surgeryConeProjection_inr (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) (i : ℤ) :
    inrX (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) i ≫
      (surgeryConeProjection d X ht hb φ).f i = (chainTopProjection X t hb).f i :=
  inrX_desc_f _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem surgeryConeInclusion_projection (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) :
    surgeryConeInclusion d X ht hb φ ≫ surgeryConeProjection d X ht hb φ = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  apply ext_from_X (projectiveTopDegreeArrow d X ht hb φ) j i hij
  · change _ ≫ ((surgeryConeInclusion d X ht hb φ).f i ≫
      (surgeryConeProjection d X ht hb φ).f i) = _ ≫ (0 : _ ⟶ _)
    unfold surgeryConeInclusion
    rw [chainConeMap_inl_assoc,surgeryConeProjection_inl,comp_zero,comp_zero]
  · change _ ≫ ((surgeryConeInclusion d X ht hb φ).f i ≫
      (surgeryConeProjection d X ht hb φ).f i) = _ ≫ (0 : _ ⟶ _)
    unfold surgeryConeInclusion
    rw [chainConeMap_inr_assoc,surgeryConeProjection_inr,comp_zero]
    exact congrArg (fun m => HomologicalComplex.Hom.f m i) (chainTruncation_topProjection_zero X t hb)

set_option backward.isDefEq.respectTransparency false in
def surgeryConeSplitting (X : ProjectiveChain (C := C)) {m t : ℤ} (ht : m+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d m X ⟶ X) :
    DegreewiseSplit (surgeryConeInclusion d X ht hb φ) (surgeryConeProjection d X ht hb φ) where
  retract := surgeryConeRetract d X ht hb φ
  sectionHom i := chainTopGradedSection X t i ≫ inrX (projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ) i
  inclusion_retract := surgeryConeInclusion_retract d X ht hb φ
  section_projection i := by
    rw [Category.assoc,surgeryConeProjection_inr]
    exact chainTopGradedSection_projection X t i hb
  inclusion_projection i := congrArg (fun m => HomologicalComplex.Hom.f m i)
    (surgeryConeInclusion_projection d X ht hb φ)
  section_retract i := by
    rw [Category.assoc, surgeryConeRetract_inr,← Category.assoc,
      chainTopGradedSection_truncation,zero_comp]
  split_identity i := by
    let j := i-1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    let a := projectiveTopDegreeArrow d X ht hb φ
    let b := projectiveDualChainMap d m (chainTopProjection X t hb) ≫ φ
    apply ext_from_X b j i hij
    · rw [comp_add,surgeryConeRetract_inl_assoc,surgeryConeProjection_inl_assoc,zero_comp,add_zero]
      unfold surgeryConeInclusion
      rw [chainConeMap_inl,HomologicalComplex.id_f,Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [comp_add,surgeryConeRetract_inr_assoc,surgeryConeProjection_inr_assoc]
      unfold surgeryConeInclusion
      rw [chainConeMap_inr]
      change complexTruncationProjection X t i ≫ complexTruncationComponent X t i ≫ inrX b i +
        (chainTopProjection X t hb).f i ≫ chainTopGradedSection X t i ≫ inrX b i = inrX b i ≫ 𝟙 _
      rw [← Category.assoc (complexTruncationProjection X t i),← Category.assoc ((chainTopProjection X t hb).f i),
        ← add_comp,chainTopGradedSection_split_identity X t i hb,Category.id_comp]
      exact (Category.comp_id _).symm

end Novikov.AdditiveAdjoint
