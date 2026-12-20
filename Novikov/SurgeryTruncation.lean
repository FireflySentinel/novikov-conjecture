module

public import Novikov.WittLComparison
public import Novikov.SurgeryCone

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical ZeroObject

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]

abbrev complexTruncationObj (X : ChainComplex V ℤ) (t i : ℤ) : V :=
  if i < t then X.X i else 0

def complexTruncationComponent (X : ChainComplex V ℤ) (t i : ℤ) : complexTruncationObj X t i ⟶ X.X i :=
  if h : i < t then eqToHom (ite_eq_left h) else 0

def complexTruncationProjection (X : ChainComplex V ℤ) (t i : ℤ) : X.X i ⟶ complexTruncationObj X t i :=
  if h : i < t then eqToHom (ite_eq_left h).symm else 0

theorem complexTruncationObj_isZero (X : ChainComplex V ℤ) {t i : ℤ} (h : t ≤ i) :
    IsZero (complexTruncationObj X t i) := by
  unfold complexTruncationObj
  rw [ite_eq_right (not_lt_of_ge h)]
  exact isZero_zero _

theorem complexTruncationComponent_identity (X : ChainComplex V ℤ) (t i : ℤ) :
    complexTruncationComponent X t i ≫ complexTruncationProjection X t i =
      𝟙 (complexTruncationObj X t i) := by
  by_cases h : i < t
  · simp only [complexTruncationComponent,complexTruncationProjection,dite_eq_left h,eqToHom_trans,eqToHom_refl]
  · exact (complexTruncationObj_isZero X (le_of_not_gt h)).eq_of_src _ _

theorem complexTruncationProjection_identity (X : ChainComplex V ℤ) {t i : ℤ} (h : i < t) :
    complexTruncationProjection X t i ≫ complexTruncationComponent X t i = 𝟙 (X.X i) := by
  simp only [complexTruncationComponent,complexTruncationProjection,dite_eq_left h,eqToHom_trans,eqToHom_refl]

def complexTruncationD (X : ChainComplex V ℤ) (t i j : ℤ) :
    complexTruncationObj X t i ⟶ complexTruncationObj X t j :=
  complexTruncationComponent X t i ≫ X.d i j ≫ complexTruncationProjection X t j

theorem complexTruncationD_component (X : ChainComplex V ℤ) (t i j : ℤ) :
    complexTruncationD X t i j ≫ complexTruncationComponent X t j =
      complexTruncationComponent X t i ≫ X.d i j := by
  by_cases hi : i < t
  · by_cases hij : (ComplexShape.down ℤ).Rel i j
    · have hh : j+1=i := hij
      have hj : j<t := by omega
      simp [complexTruncationD,Category.assoc,complexTruncationProjection_identity X hj]
    · simp [complexTruncationD,X.shape _ _ hij]
  · exact (complexTruncationObj_isZero X (le_of_not_gt hi)).eq_of_src _ _

abbrev complexTruncation (X : ChainComplex V ℤ) (t : ℤ) : ChainComplex V ℤ where
  X := complexTruncationObj X t
  d := complexTruncationD X t
  shape i j h := by simp [complexTruncationD,X.shape _ _ h]
  d_comp_d' i j k _ _ := by
    change complexTruncationD X t i j ≫
      (complexTruncationComponent X t j ≫ X.d j k ≫ complexTruncationProjection X t k) = 0
    rw [← Category.assoc,complexTruncationD_component,Category.assoc,
      HomologicalComplex.d_comp_d_assoc,zero_comp,comp_zero]

def complexTruncationInclusion (X : ChainComplex V ℤ) (t : ℤ) : complexTruncation X t ⟶ X where
  f := complexTruncationComponent X t
  comm' i j _ := (complexTruncationD_component X t i j).symm

def complexTruncationLift {X Y : ChainComplex V ℤ} (t : ℤ) (f : Y ⟶ X)
    (hf : ∀ i, t ≤ i → f.f i = 0) : Y ⟶ complexTruncation X t where
  f i := f.f i ≫ complexTruncationProjection X t i
  comm' i j _ := by
    change (f.f i ≫ complexTruncationProjection X t i) ≫
      (complexTruncationComponent X t i ≫ X.d i j ≫ complexTruncationProjection X t j) =
        Y.d i j ≫ (f.f j ≫ complexTruncationProjection X t j)
    have hh : f.f i ≫ complexTruncationProjection X t i ≫ complexTruncationComponent X t i = f.f i := by
      by_cases hi : i < t
      · rw [complexTruncationProjection_identity X hi,Category.comp_id]
      · simp [hf i (le_of_not_gt hi)]
    calc
      _ = (f.f i ≫ complexTruncationProjection X t i ≫ complexTruncationComponent X t i) ≫
          X.d i j ≫ complexTruncationProjection X t j := by simp only [Category.assoc]
      _ = _ := by rw [hh, ← f.comm_assoc]

theorem complexTruncationLift_inclusion {X Y : ChainComplex V ℤ} (t : ℤ) (f : Y ⟶ X)
    (hf : ∀ i, t ≤ i → f.f i = 0) :
    complexTruncationLift t f hf ≫ complexTruncationInclusion X t = f := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (f.f i ≫ complexTruncationProjection X t i) ≫ complexTruncationComponent X t i = f.f i
  by_cases hi : i < t
  · simp [Category.assoc,complexTruncationProjection_identity X hi]
  · simp [hf i (le_of_not_gt hi)]

abbrev chainConcentratedObj (P : V) (t i : ℤ) : V := if i = t then P else 0

abbrev chainConcentrated (P : V) (t : ℤ) : ChainComplex V ℤ where
  X := chainConcentratedObj P t
  d _ _ := 0

theorem chainConcentrated_isZero (P : V) {t i : ℤ} (h : i ≠ t) :
    IsZero ((chainConcentrated P t).X i) := by
  change IsZero (if i = t then P else 0)
  rw [ite_eq_right h]
  exact isZero_zero _

def chainTopProjection (X : ChainComplex V ℤ) (t : ℤ) (ht : ∀ i, t < i → IsZero (X.X i)) :
    X ⟶ chainConcentrated (X.X t) t where
  f i := if h : i = t then
    eqToHom (by subst i; rfl) ≫ eqToHom (ite_eq_left h).symm
    else 0
  comm' i j h := by
    by_cases hj : j = t
    · have hh : j+1=i := h
      exact (ht i (by omega)).eq_of_src _ _
    · exact (chainConcentrated_isZero (X.X t) hj).eq_of_tgt _ _

theorem chainTopProjection_zero (X : ChainComplex V ℤ) {t i : ℤ} (ht : ∀ j, t < j → IsZero (X.X j))
    (hi : i ≠ t) : (chainTopProjection X t ht).f i = 0 :=
  (chainConcentrated_isZero (X.X t) hi).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
def chainTopSection (X : ChainComplex V ℤ) {t i : ℤ} (h : i = t) :
    (chainConcentrated (X.X t) t).X i ⟶ X.X i :=
  eqToHom (show chainConcentratedObj (X.X t) t i = X.X t from ite_eq_left h) ≫
    eqToHom (congrArg X.X h.symm)

set_option backward.isDefEq.respectTransparency false in
theorem chainTopSection_projection (X : ChainComplex V ℤ) {t i : ℤ}
    (ht : ∀ j, t < j → IsZero (X.X j)) (h : i = t) :
    chainTopSection X h ≫ (chainTopProjection X t ht).f i = 𝟙 _ := by
  subst i
  unfold chainTopSection chainTopProjection
  dsimp only
  rw [dite_eq_left (show t=t from rfl)]
  change (eqToHom (ite_eq_left (show t=t from rfl)) ≫ 𝟙 _) ≫
    (𝟙 _ ≫ eqToHom (ite_eq_left (show t=t from rfl)).symm) = 𝟙 _
  simp only [Category.comp_id,Category.id_comp,eqToHom_trans,eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
theorem chainTopProjection_section (X : ChainComplex V ℤ) {t i : ℤ}
    (ht : ∀ j, t < j → IsZero (X.X j)) (h : i = t) :
    (chainTopProjection X t ht).f i ≫ chainTopSection X h = 𝟙 _ := by
  subst i
  unfold chainTopSection chainTopProjection
  dsimp only
  rw [dite_eq_left (show t=t from rfl)]
  change (𝟙 _ ≫ eqToHom (ite_eq_left (show t=t from rfl)).symm) ≫
    (eqToHom (ite_eq_left (show t=t from rfl)) ≫ 𝟙 _) = 𝟙 _
  simp only [Category.comp_id,Category.id_comp,eqToHom_trans,eqToHom_refl]

theorem chainTruncation_topProjection_zero (X : ChainComplex V ℤ) (t : ℤ)
    (ht : ∀ i, t < i → IsZero (X.X i)) :
    complexTruncationInclusion X t ≫ chainTopProjection X t ht = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = t
  · exact (complexTruncationObj_isZero X (le_of_eq hi.symm)).eq_of_src _ _
  · exact (chainConcentrated_isZero (X.X t) hi).eq_of_tgt _ _

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject (Karoubi C)]
    (d : AdditiveAdjoint C)

theorem projectiveTopDual_isZero (X : ProjectiveChain (C := C)) (t : ℤ)
    {i : ℤ} (hi : i ≠ -t) :
    IsZero ((projectiveDualChain d 0 (chainConcentrated (X.X t) t)).X i) := by
  exact projectiveDualObj_isZero d (chainConcentrated_isZero (X.X t) (show 0-i ≠ t by omega))

theorem projectiveTopIsotropic (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ ≫ chainTopProjection X t hb = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = -t
  · exact (chainConcentrated_isZero (X.X t) (show i ≠ t by omega)).eq_of_tgt _ _
  · exact (projectiveTopDual_isZero d X t hi).eq_of_src _ _

def projectiveTopTruncationArrow (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    projectiveDualChain d 0 (chainConcentrated (X.X t) t) ⟶ complexTruncation X t :=
  complexTruncationLift t (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ)
    (fun i hi => (projectiveTopDual_isZero d X t (show i ≠ -t by omega)).eq_of_src _ _)

theorem projectiveTopTruncationArrow_inclusion (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    projectiveTopTruncationArrow d X ht hb φ ≫ complexTruncationInclusion X t =
      projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ :=
  complexTruncationLift_inclusion _ _ _

section SurgeryChain

variable [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev projectiveSurgeryChain (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    ProjectiveChain (C := C) :=
  HomologicalComplex.homotopyCofiber (projectiveTopTruncationArrow d X ht hb φ)

abbrev projectiveSurgeryPairChain (X : ProjectiveChain (C := C)) {t : ℤ} (_ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    ProjectiveChain (C := C) :=
  HomologicalComplex.homotopyCofiber (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ φ)

def projectiveSurgeryPairMap (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X) :
    projectiveSurgeryChain d X ht hb φ ⟶ projectiveSurgeryPairChain d X ht hb φ :=
  chainConeMap (𝟙 _) (complexTruncationInclusion X t)
    ((projectiveTopTruncationArrow_inclusion d X ht hb φ).trans (Category.id_comp _).symm)

theorem projectiveSurgeryChain_top_isZero (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X)
    {i : ℤ} (hi : t ≤ i) : IsZero ((projectiveSurgeryChain d X ht hb φ).X i) := by
  apply HomologicalComplex.homotopyCofiber.isZero_X (projectiveTopTruncationArrow d X ht hb φ) i
  · exact complexTruncationObj_isZero X hi
  · intro j h
    have hh : j+1=i := h
    exact projectiveTopDual_isZero d X t (show j ≠ -t by omega)

theorem projectiveSurgeryChain_bounded (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d 0 X ⟶ X)
    (hx : boundedProjectiveChain X) :
    boundedProjectiveChain (projectiveSurgeryChain d X ht hb φ) := by
  obtain ⟨l,r,hr⟩ := hx
  refine ⟨min l (1-t),t-1,?_⟩
  intro i hi
  rcases hi with hi | hi
  · apply HomologicalComplex.homotopyCofiber.isZero_X (projectiveTopTruncationArrow d X ht hb φ) i
    · have hil : i < l := lt_of_lt_of_le hi (min_le_left _ _)
      have hit : i < t := by have := lt_of_lt_of_le hi (min_le_right l (1-t)); omega
      change IsZero (if i<t then X.X i else 0)
      rw [ite_eq_left hit]
      exact hr i (Or.inl hil)
    · intro j h
      have hh : j+1=i := h
      have hm := lt_of_lt_of_le hi (min_le_right l (1-t))
      exact projectiveTopDual_isZero d X t (show j ≠ -t by omega)
  · exact projectiveSurgeryChain_top_isZero d X ht hb φ (by omega)

end SurgeryChain

end AdditiveAdjoint

end Novikov
