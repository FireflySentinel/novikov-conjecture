module

public import Novikov.LZeroMiddle

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  (d : AdditiveAdjoint D)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def threeTermContractingComponent (K : ChainComplex D ℤ)
    (s : K.X 0 ⟶ K.X 1) (k : K.X 1 ⟶ K.X 2) (i j : ℤ) : K.X i ⟶ K.X j :=
  if h : i = 0 ∧ j = 1 then
    eqToHom (congrArg K.X h.1) ≫ s ≫ eqToHom (congrArg K.X h.2.symm)
  else if h : i = 1 ∧ j = 2 then
    eqToHom (congrArg K.X h.1) ≫ k ≫ eqToHom (congrArg K.X h.2.symm)
  else 0

def threeTermChainContraction (K : ChainComplex D ℤ)
    (hK : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → i ≠ 2 → IsZero (K.X i))
    (s : K.X 0 ⟶ K.X 1) (k : K.X 1 ⟶ K.X 2)
    (hs : s ≫ K.d 1 0 = 𝟙 _) (hk : K.d 2 1 ≫ k = 𝟙 _)
    (hsk : K.d 1 0 ≫ s + k ≫ K.d 2 1 = 𝟙 _) :
    Homotopy (𝟙 K) 0 where
  hom := threeTermContractingComponent K s k
  zero i j h := by
    have h₀ : ¬ (i = 0 ∧ j = 1) := by
      rintro ⟨rfl,rfl⟩
      exact h (by decide)
    have h₁ : ¬ (i = 1 ∧ j = 2) := by
      rintro ⟨rfl,rfl⟩
      exact h (by decide)
    simp only [threeTermContractingComponent, dite_eq_right h₀, dite_eq_right h₁]
  comm i := by
    by_cases h₀ : i = 0
    · subst i
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide)]
      change 𝟙 _ = K.d 0 (-1) ≫ threeTermContractingComponent K s k (-1) 0 +
        threeTermContractingComponent K s k 0 1 ≫ K.d 1 0 + 0
      have hz : K.d 0 (-1) = 0 := (hK (-1) (by decide) (by decide) (by decide)).eq_of_tgt _ _
      rw [hz, zero_comp, zero_add, add_zero]
      simpa [threeTermContractingComponent] using hs.symm
    by_cases h₁ : i = 1
    · subst i
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 2 1 by decide)]
      change 𝟙 _ = K.d 1 0 ≫ threeTermContractingComponent K s k 0 1 +
        threeTermContractingComponent K s k 1 2 ≫ K.d 2 1 + 0
      simpa [threeTermContractingComponent] using hsk.symm
    by_cases h₂ : i = 2
    · subst i
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 2 1 by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 3 2 by decide)]
      change 𝟙 _ = K.d 2 1 ≫ threeTermContractingComponent K s k 1 2 +
        threeTermContractingComponent K s k 2 3 ≫ K.d 3 2 + 0
      have hz : K.d 3 2 = 0 := (hK 3 (by decide) (by decide) (by decide)).eq_of_src _ _
      rw [hz, comp_zero, add_zero, add_zero]
      simpa [threeTermContractingComponent] using hk.symm
    exact (hK i h₀ h₁ h₂).eq_of_src _ _

def formationInclusion {P Q : Karoubi D} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    projectiveDualObj d Q ⟶ (projectiveDualObj d P ⊞ P) :=
  biprod.lift (projectiveAdjoint d f) (pairingTranspose d b)

def formationProjection {P Q : Karoubi D} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (projectiveDualObj d P ⊞ P) ⟶ Q :=
  biprod.desc b f

theorem degreeOnePoincare_middleSplit (p : SymmetricPoincareComplex d 1)
    (hX : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (p.chain.X i)) :
    let K := homotopyCofiber (p.structureData.chainMap d)
    ∃ (s : K.X 0 ⟶ K.X 1) (k : K.X 1 ⟶ K.X 2),
      s ≫ K.d 1 0 = 𝟙 _ ∧ K.d 2 1 ≫ k = 𝟙 _ ∧
        K.d 1 0 ≫ s + k ≫ K.d 2 1 = 𝟙 (K.X 1) := by
  let f := p.structureData.chainMap d
  let K := homotopyCofiber f
  have hz (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₂ : i ≠ 2) : IsZero (K.X i) := by
    apply isZero_X f i (hX i h₀ h₁)
    intro j hij
    have hij' : j + 1 = i := hij
    exact projectiveDualObj_isZero d (hX (1-j) (by omega) (by omega))
  let e : HomotopyEquiv (projectiveDualChain d 1 p.chain) p.chain :=
    ⟨f, p.homotopyInverse, p.formInv, p.invForm⟩
  obtain ⟨h⟩ := (chainCone_contractible_iff f).mpr ⟨e, rfl⟩
  exact split_middle_of_contractible K h
    (hz (-1) (by decide) (by decide) (by decide)) (hz 3 (by decide) (by decide) (by decide))

structure FormationCofiberCoordinates {X : ProjectiveChain (C := D)}
    (p : SymmetricStructure d X 1) where
  lower : (homotopyCofiber (p.chainMap d)).X 0 ≅ X.X 0
  middle : (homotopyCofiber (p.chainMap d)).X 1 ≅ (projectiveDualObj d (X.X 1) ⊞ X.X 1)
  upper : (homotopyCofiber (p.chainMap d)).X 2 ≅ projectiveDualObj d (X.X 0)
  lowerMap : middle.inv ≫ (homotopyCofiber (p.chainMap d)).d 1 0 ≫ lower.hom =
    formationProjection d (X.d 1 0) ((p.chainMap d).f 0)
  upperMap : upper.inv ≫ (homotopyCofiber (p.chainMap d)).d 2 1 ≫ middle.hom =
    formationInclusion d (X.d 1 0) ((p.chainMap d).f 0)

set_option backward.isDefEq.respectTransparency false in
def formationCofiberCoordinates {X : ProjectiveChain (C := D)} (p : SymmetricStructure d X 1)
    (hX : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (X.X i))
    (hs : gradedTranspose d X 1 p.leading = p.leading) : FormationCofiberCoordinates d p := by
  let P := X.X 1
  let Q := X.X 0
  let E := projectiveDualObj d P ⊞ P
  let A := projectiveDualChain d 1 X
  let f : A ⟶ X := p.chainMap d
  let D₀ : P ⟶ Q := X.d 1 0
  let b : projectiveDualObj d P ⟶ Q := f.f 0
  let I := formationInclusion d D₀ b
  let F := formationProjection d D₀ b
  let K := homotopyCofiber f
  let e₀ : K.X 0 ≅ Q :=
    cofiberRightComponentIso f 0 (-1) (by decide)
      (projectiveDualObj_isZero d (show IsZero (X.X (1-(-1))) by
        have h : (1 : ℤ) - (-1) = 2 := by decide
        rw [h]
        exact hX 2 (by decide) (by decide)))
  let e₁ : K.X 1 ≅ E := XIsoBiprod f 1 0 (by decide)
  let e₂ : K.X 2 ≅ projectiveDualObj d Q :=
    cofiberLeftComponentIso f 2 1 (by decide) (hX 2 (by decide) (by decide))
  have hA : A.d 1 0 = -(projectiveAdjoint d D₀) := by
    change orientationSign 1 • projectiveAdjoint d D₀ = _
    have h : orientationSign 1 = -1 := by norm_num [orientationSign]
    rw [h, neg_one_zsmul]
  have hb : f.f 1 = pairingTranspose d b := by
    have h := congrFun hs (⟨(0,1), rfl⟩ : GradingIndex 1)
    change orientationSign 0 • pairingTranspose d b = f.f 1 at h
    have hz : orientationSign 0 = 1 := by norm_num [orientationSign]
    simpa only [hz, one_zsmul] using h.symm
  have hI : e₂.inv ≫ K.d 2 1 ≫ e₁.hom = I := by
    change inlX f 1 2 (by decide) ≫ homotopyCofiber.d f 2 1 ≫ e₁.hom = _
    rw [← Category.assoc, inlX_d f 2 1 0 (by decide) (by decide), hA, neg_comp, neg_neg, hb]
    have h₁ : inlX f 0 1 (by decide) ≫ e₁.hom = biprod.inl :=
      inlX_XIsoBiprod_hom f 0 1 (by decide)
    have h₂ : inrX f 1 ≫ e₁.hom = biprod.inr := inrX_XIsoBiprod_hom f 0 1 (by decide)
    simp only [add_comp, Category.assoc, h₁, h₂]
    exact (biprod.lift_eq (f := projectiveAdjoint d D₀) (g := pairingTranspose d b)).symm
  have hF : e₁.inv ≫ K.d 1 0 ≫ e₀.hom = F := by
    apply biprod.hom_ext'
    · change biprod.inl ≫ (XIsoBiprod f 1 0 (by decide)).inv ≫
        homotopyCofiber.d f 1 0 ≫ sndX f 0 = biprod.inl ≫ F
      simp only [inl_XIsoBiprod_inv_assoc, d_sndX f 1 0 (by decide), comp_add,
        inlX_fstX_assoc, inlX_sndX_assoc, zero_comp, add_zero,
        F, formationProjection, biprod.inl_desc, b]
    · change biprod.inr ≫ (XIsoBiprod f 1 0 (by decide)).inv ≫
        homotopyCofiber.d f 1 0 ≫ sndX f 0 = biprod.inr ≫ F
      simp only [inr_XIsoBiprod_inv_assoc, d_sndX f 1 0 (by decide), comp_add,
        inrX_fstX_assoc, inrX_sndX_assoc, zero_comp, zero_add,
        F, formationProjection, biprod.inr_desc, D₀]
  exact ⟨e₀,e₁,e₂,hF,hI⟩

set_option backward.isDefEq.respectTransparency false in
theorem degreeOnePoincare_splitFormation (p : SymmetricPoincareComplex d 1)
    (hX : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 1 p.structureData.leading = p.structureData.leading) :
    let P := p.chain.X 1
    let Q := p.chain.X 0
    let E := projectiveDualObj d P ⊞ P
    let f := p.chain.d 1 0
    let b : projectiveDualObj d P ⟶ Q := (p.structureData.chainMap d).f 0
    let I := formationInclusion d f b
    let F := formationProjection d f b
    ∃ (s : Q ⟶ E) (k : E ⟶ projectiveDualObj d Q),
      s ≫ F = 𝟙 Q ∧ I ≫ k = 𝟙 _ ∧ I ≫ F = 0 ∧ F ≫ s + k ≫ I = 𝟙 E := by
  dsimp only
  let K := homotopyCofiber (p.structureData.chainMap d)
  let c := formationCofiberCoordinates d p.structureData hX hs
  let e₀ := c.lower
  let e₁ := c.middle
  let e₂ := c.upper
  let F := formationProjection d (p.chain.d 1 0) ((p.structureData.chainMap d).f 0)
  let I := formationInclusion d (p.chain.d 1 0) ((p.structureData.chainMap d).f 0)
  have hI : e₂.inv ≫ K.d 2 1 ≫ e₁.hom = I := c.upperMap
  have hF : e₁.inv ≫ K.d 1 0 ≫ e₀.hom = F := c.lowerMap
  obtain ⟨s,k,hs₀,hk₂,hsk⟩ := degreeOnePoincare_middleSplit d p hX
  change s ≫ K.d 1 0 = 𝟙 _ at hs₀
  change K.d 2 1 ≫ k = 𝟙 _ at hk₂
  change K.d 1 0 ≫ s + k ≫ K.d 2 1 = 𝟙 _ at hsk
  refine ⟨e₀.inv ≫ s ≫ e₁.hom, e₁.inv ≫ k ≫ e₂.hom, ?_, ?_, ?_, ?_⟩
  · change (e₀.inv ≫ s ≫ e₁.hom) ≫ F = 𝟙 _
    rw [← hF]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc s (K.d 1 0), hs₀, Category.id_comp, Iso.inv_hom_id]
  · change I ≫ e₁.inv ≫ k ≫ e₂.hom = 𝟙 _
    rw [← hI]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (K.d 2 1) k, hk₂, Category.id_comp, Iso.inv_hom_id]
  · change I ≫ F = 0
    rw [← hI, ← hF]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (K.d 2 1) (K.d 1 0), K.d_comp_d, zero_comp, comp_zero]
  · change F ≫ (e₀.inv ≫ s ≫ e₁.hom) + (e₁.inv ≫ k ≫ e₂.hom) ≫ I = 𝟙 _
    rw [← hF, ← hI]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have h := congrArg (fun t : K.X 1 ⟶ K.X 1 => e₁.inv ≫ t ≫ e₁.hom) hsk
    have he : e₁.inv ≫ 𝟙 (K.X 1) ≫ e₁.hom = 𝟙 _ :=
      (congrArg (fun v => e₁.inv ≫ v) (Category.id_comp e₁.hom)).trans e₁.inv_hom_id
    simpa only [comp_add, add_comp, Category.assoc] using h.trans he

end Novikov.AdditiveAdjoint
