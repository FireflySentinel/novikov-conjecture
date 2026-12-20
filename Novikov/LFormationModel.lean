module

public import Novikov.LFormation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  (d : AdditiveAdjoint D)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def formationChainObject (P Q : Karoubi D) (i : ℤ) : Karoubi D :=
  if i = 0 then Q else if i = 1 then P else 0

def formationChain {P Q : Karoubi D} (f : P ⟶ Q) : ProjectiveChain (C := D) where
  X := formationChainObject P Q
  d i j := if h : i = 1 ∧ j = 0 then
      eqToHom (by rw [h.1]; rfl) ≫ f ≫ eqToHom (by rw [h.2]; rfl)
    else 0
  shape i j h := by
    apply dite_eq_right
    rintro ⟨rfl,rfl⟩
    exact h (by decide)
  d_comp_d' i j k _ _ := by
    by_cases h : i = 1 ∧ j = 0
    · have h' : ¬ (j = 1 ∧ k = 0) := fun h' => (by omega : False)
      rw [dite_eq_right h', comp_zero]
    · rw [dite_eq_right h, zero_comp]

@[simp] theorem formationChain_d {P Q : Karoubi D} (f : P ⟶ Q) :
    (formationChain f).d 1 0 = f := by
  change (if h : (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 then
    eqToHom _ ≫ f ≫ eqToHom _ else 0) = f
  rw [dite_eq_left (show (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 from ⟨rfl,rfl⟩)]
  change 𝟙 P ≫ f ≫ 𝟙 Q = f
  rw [Category.id_comp, Category.comp_id]

theorem formationChain_isZero {P Q : Karoubi D} (f : P ⟶ Q) {i : ℤ}
    (h₀ : i ≠ 0) (h₁ : i ≠ 1) : IsZero ((formationChain f).X i) := by
  change IsZero (formationChainObject P Q i)
  rw [formationChainObject, ite_eq_right h₀, ite_eq_right h₁]
  exact isZero_zero _

def formationPairing {P Q : Karoubi D} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    GradedPairing d (formationChain f) 1 := fun p =>
  if h : p.val.1 = 1 ∧ p.val.2 = 0 then
    eqToHom (by rw [h.1]; rfl) ≫ b ≫ eqToHom (by rw [h.2]; rfl)
  else if h : p.val.1 = 0 ∧ p.val.2 = 1 then
    eqToHom (by rw [h.1]; rfl) ≫ pairingTranspose d b ≫ eqToHom (by rw [h.2]; rfl)
  else 0

theorem formationPairing_one_zero {P Q : Karoubi D} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    formationPairing d f b ⟨(1,0),rfl⟩ = b := by
  unfold formationPairing
  rw [dite_eq_left (show (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 from ⟨rfl,rfl⟩)]
  change 𝟙 (projectiveDualObj d P) ≫ b ≫ 𝟙 Q = b
  rw [Category.id_comp, Category.comp_id]

theorem formationPairing_zero_one {P Q : Karoubi D} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    formationPairing d f b ⟨(0,1),rfl⟩ = pairingTranspose d b := by
  unfold formationPairing
  rw [dite_eq_right (show ¬ ((0 : ℤ) = 1 ∧ (1 : ℤ) = 0) by decide),
    dite_eq_left (show (0 : ℤ) = 0 ∧ (1 : ℤ) = 1 from ⟨rfl,rfl⟩)]
  change 𝟙 (projectiveDualObj d Q) ≫ pairingTranspose d b ≫ 𝟙 P = pairingTranspose d b
  rw [Category.id_comp, Category.comp_id]

theorem formationPairing_cycle {P Q : Karoubi D} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (h : formationInclusion d f b ≫ formationProjection d f b = 0) :
    pairingBoundary d (formationChain f) 1 (formationPairing d f b) = 0 := by
  funext p
  obtain ⟨⟨i,j⟩,hij⟩ := p
  change i+j=1-1 at hij
  by_cases hi : i=0
  · subst i
    have hj : j=0 := by omega
    subst j
    change projectiveAdjoint d ((formationChain f).d 1 0) ≫ formationPairing d f b ⟨(1,0),rfl⟩ +
      orientationSign 0 • (formationPairing d f b ⟨(0,1),rfl⟩ ≫ (formationChain f).d 1 0) = 0
    have hz : orientationSign 0 = 1 := by norm_num [orientationSign]
    rw [formationChain_d, formationPairing_one_zero, formationPairing_zero_one, hz, one_zsmul]
    change projectiveAdjoint d f ≫ b + pairingTranspose d b ≫ f = (0 : projectiveDualObj d Q ⟶ Q)
    simpa only [formationInclusion, formationProjection, biprod.lift_desc] using h
  by_cases hi₁ : i=1
  · have hj₀ : j ≠ 0 := by omega
    have hj₁ : j ≠ 1 := by omega
    exact (formationChain_isZero f hj₀ hj₁).eq_of_tgt _ _
  exact (projectiveDualObj_isZero d (formationChain_isZero f hi hi₁)).eq_of_src _ _

theorem formationPairing_symmetric {P Q : Karoubi D} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ Q) :
    gradedTranspose d (formationChain f) 1 (formationPairing d f b) = formationPairing d f b := by
  funext p
  obtain ⟨⟨i,j⟩,hij⟩ := p
  change i+j=1 at hij
  have hz : orientationSign 0 = 1 := by norm_num [orientationSign]
  by_cases hi : i=0
  · subst i
    have hj : j=1 := by omega
    subst j
    change orientationSign 0 • pairingTranspose d (formationPairing d f b ⟨(1,0),rfl⟩) =
      formationPairing d f b ⟨(0,1),rfl⟩
    rw [formationPairing_one_zero, formationPairing_zero_one, hz, one_zsmul]
    rfl
  by_cases hi₁ : i=1
  · subst i
    have hj : j=0 := by omega
    subst j
    change orientationSign 0 • pairingTranspose d (formationPairing d f b ⟨(0,1),rfl⟩) =
      formationPairing d f b ⟨(1,0),rfl⟩
    rw [formationPairing_one_zero, formationPairing_zero_one, hz, one_zsmul]
    exact pairingTranspose_transpose d b
  exact (projectiveDualObj_isZero d (formationChain_isZero f hi hi₁)).eq_of_src _ _

def formationSymmetricStructure {P Q : Karoubi D} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (h : formationInclusion d f b ≫ formationProjection d f b = 0) :
    SymmetricStructure d (formationChain f) 1 where
  leading := formationPairing d f b
  higher _ := 0
  leadingCycle := formationPairing_cycle d f b h
  firstBoundary p := by
    rw [map_zero, formationPairing_symmetric]
    simp only [Pi.zero_apply, sub_self]
  higherBoundary _ _ := by
    simp only [map_zero, Pi.zero_apply, smul_zero, add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem formationLeadingEquivalence {X : ProjectiveChain (C := D)}
    (φ : SymmetricStructure d X 1)
    (hX : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (X.X i))
    (ht : gradedTranspose d X 1 φ.leading = φ.leading)
    (s : X.X 0 ⟶ (projectiveDualObj d (X.X 1) ⊞ X.X 1))
    (k : (projectiveDualObj d (X.X 1) ⊞ X.X 1) ⟶ projectiveDualObj d (X.X 0)) :
    let F := formationProjection d (X.d 1 0) ((φ.chainMap d).f 0)
    let I := formationInclusion d (X.d 1 0) ((φ.chainMap d).f 0)
    s ≫ F = 𝟙 _ → I ≫ k = 𝟙 _ → F ≫ s + k ≫ I = 𝟙 _ →
      homotopyEquivalences _ _ (φ.chainMap d) := by
  dsimp only
  intro hs hk hsk
  let F := formationProjection d (X.d 1 0) ((φ.chainMap d).f 0)
  let I := formationInclusion d (X.d 1 0) ((φ.chainMap d).f 0)
  let K := homotopyCofiber (φ.chainMap d)
  let c := formationCofiberCoordinates d φ hX ht
  let sK : K.X 0 ⟶ K.X 1 := c.lower.hom ≫ s ≫ c.middle.inv
  let kK : K.X 1 ⟶ K.X 2 := c.middle.hom ≫ k ≫ c.upper.inv
  have hF : K.d 1 0 = c.middle.hom ≫ F ≫ c.lower.inv := by
    change K.d 1 0 = c.middle.hom ≫ formationProjection d (X.d 1 0) ((φ.chainMap d).f 0) ≫ c.lower.inv
    rw [← c.lowerMap]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact ((congrArg (fun t => K.d 1 0 ≫ t) c.lower.hom_inv_id).trans (Category.comp_id _)).symm
  have hI : K.d 2 1 = c.upper.hom ≫ I ≫ c.middle.inv := by
    change K.d 2 1 = c.upper.hom ≫ formationInclusion d (X.d 1 0) ((φ.chainMap d).f 0) ≫ c.middle.inv
    rw [← c.upperMap]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact ((congrArg (fun t => K.d 2 1 ≫ t) c.middle.hom_inv_id).trans (Category.comp_id _)).symm
  have hsK : sK ≫ K.d 1 0 = 𝟙 _ := by
    rw [hF]
    change (c.lower.hom ≫ s ≫ c.middle.inv) ≫ (c.middle.hom ≫ F ≫ c.lower.inv) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc s F, hs, Category.id_comp, Iso.hom_inv_id]
  have hkK : K.d 2 1 ≫ kK = 𝟙 _ := by
    rw [hI]
    change (c.upper.hom ≫ I ≫ c.middle.inv) ≫ (c.middle.hom ≫ k ≫ c.upper.inv) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc I k, hk, Category.id_comp, Iso.hom_inv_id]
  have hskK : K.d 1 0 ≫ sK + kK ≫ K.d 2 1 = 𝟙 _ := by
    rw [hF,hI]
    change (c.middle.hom ≫ F ≫ c.lower.inv) ≫ (c.lower.hom ≫ s ≫ c.middle.inv) +
      (c.middle.hom ≫ k ≫ c.upper.inv) ≫ (c.upper.hom ≫ I ≫ c.middle.inv) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have H := congrArg (fun t => c.middle.hom ≫ t ≫ c.middle.inv) hsk
    exact (by simpa only [Category.assoc, comp_add, add_comp, Category.id_comp, Iso.hom_inv_id] using H)
  have hz (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₂ : i ≠ 2) : IsZero (K.X i) := by
    apply isZero_X (φ.chainMap d) i (hX i h₀ h₁)
    intro j hij
    have hij' : j + 1 = i := hij
    exact projectiveDualObj_isZero d (hX (1-j) (by omega) (by omega))
  exact (chainCone_contractible_iff (φ.chainMap d)).mp
    ⟨threeTermChainContraction K hz sK kK hsK hkK hskK⟩

set_option backward.isDefEq.respectTransparency false in
def formationPoincareComplex {P Q : Karoubi D} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (s : Q ⟶ (projectiveDualObj d P ⊞ P)) (k : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q)
    (hs : s ≫ formationProjection d f b = 𝟙 _)
    (hk : formationInclusion d f b ≫ k = 𝟙 _)
    (hi : formationInclusion d f b ≫ formationProjection d f b = 0)
    (hsk : formationProjection d f b ≫ s + k ≫ formationInclusion d f b = 𝟙 _) :
    SymmetricPoincareComplex d 1 := by
  let φ := formationSymmetricStructure d f b hi
  have hb : (φ.chainMap d).f 0 = b := formationPairing_one_zero d f b
  have hsym : gradedTranspose d (formationChain f) 1 φ.leading = φ.leading :=
    formationPairing_symmetric d f b
  have h := formationLeadingEquivalence d φ (fun _ => formationChain_isZero f) hsym s k
  dsimp only at h
  rw [formationChain_d, hb] at h
  have he := h hs hk hsk
  let e := he.choose
  exact {
    chain := formationChain f
    bounded := ⟨0,1,fun i hi => formationChain_isZero f (by omega) (by omega)⟩
    structureData := φ
    homotopyInverse := e.inv
    formInv := by
      rw [← he.choose_spec]
      exact e.homotopyHomInvId
    invForm := by
      rw [← he.choose_spec]
      exact e.homotopyInvHomId }

end Novikov.AdditiveAdjoint
