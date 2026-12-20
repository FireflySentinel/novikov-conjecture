module

public import Novikov.LFormationModel
public import Novikov.SurgeryLOne
public import Novikov.SemisimpleProjectiveComplex

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

structure LowerDegreeSplitting (X : ProjectiveChain (C := C)) (h : X.X (-1) ⟶ X.X 0) where
  middle : Karoubi C
  inclusion : middle ⟶ X.X 0
  projection : X.X 0 ⟶ middle
  inclusion_projection : inclusion ≫ projection = 𝟙 _
  projection_inclusion : projection ≫ inclusion = 𝟙 _ - X.d 0 (-1) ≫ h
  inclusion_d : inclusion ≫ X.d 0 (-1) = 0
  d_projection_inclusion : X.d 1 0 ≫ projection ≫ inclusion = X.d 1 0

set_option backward.isDefEq.respectTransparency false in
def degreeOneLowerSplitting (p : SymmetricPoincareComplex d 1)
    (hb : ∀ i > 1, IsZero (p.chain.X i)) :
    LowerDegreeSplitting p.chain (p.invForm.symm.hom (-1) 0) := by
  let X := p.chain
  let H := p.invForm.symm
  let a := X.d 0 (-1)
  let b := H.hom (-1) 0
  have hneg : IsZero ((projectiveDualChain d 1 X).X (-1)) := by
    have h : (1 : ℤ) - (-1) = 2 := by decide
    change IsZero (projectiveDualObj d (X.X (1-(-1))))
    exact projectiveDualObj_isZero d (h.symm ▸ hb 2 (by decide))
  have heq := H.comm (-1)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (-1) (-2) by decide),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide)] at heq
  change 𝟙 (X.X (-1)) = X.d (-1) (-2) ≫ H.hom (-2) (-1) +
    H.hom (-1) 0 ≫ a + p.homotopyInverse.f (-1) ≫ (p.structureData.chainMap d).f (-1) at heq
  have hz : p.homotopyInverse.f (-1) = 0 := hneg.eq_of_tgt _ _
  rw [hz, zero_comp, add_zero] at heq
  have hab : a ≫ b ≫ a = a := by
    have hleft : a ≫ X.d (-1) (-2) ≫ H.hom (-2) (-1) = 0 := by
      rw [← Category.assoc, X.d_comp_d, zero_comp]
    have h := congrArg (fun f => a ≫ f) heq
    rw [Category.comp_id, comp_add, hleft, zero_add] at h
    exact h.symm
  let e := a ≫ b
  have he : e ≫ e = e := by
    change (a ≫ b) ≫ (a ≫ b) = _
    rw [← Category.assoc (a ≫ b) a b, Category.assoc a b a, hab]
  have hc : (𝟙 _ - e) ≫ (𝟙 _ - e) = 𝟙 _ - e := by
    rw [sub_comp, Category.id_comp, comp_sub, Category.comp_id, he, sub_self, sub_zero]
  let ex := IsIdempotentComplete.idempotents_split (X.X 0) (𝟙 _ - e) hc
  let Q := ex.choose
  let j := ex.choose_spec.choose
  let q := ex.choose_spec.choose_spec.choose
  have hjq : j≫q=𝟙 Q := ex.choose_spec.choose_spec.choose_spec.1
  have hqj : q≫j=𝟙 _ - e := ex.choose_spec.choose_spec.choose_spec.2
  have hqa : (q ≫ j) ≫ a = 0 := by
    rw [hqj, sub_comp, Category.id_comp]
    change a - (a ≫ b) ≫ a = 0
    rw [Category.assoc, hab, sub_self]
  have hja : j ≫ a = 0 := by
    calc
      _ = (j ≫ q) ≫ j ≫ a := by rw [hjq, Category.id_comp]
      _ = j ≫ ((q ≫ j) ≫ a) := by simp only [Category.assoc]
      _ = 0 := by rw [hqa, comp_zero]
  have hda : X.d 1 0 ≫ e = 0 := by
    change X.d 1 0 ≫ a ≫ b = 0
    rw [← Category.assoc, X.d_comp_d, zero_comp]
  refine ⟨Q,j,q,hjq,hqj,hja,?_⟩
  rw [hqj, comp_sub, Category.comp_id, hda, sub_zero]

abbrev lowerCompressedChain {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) : ProjectiveChain (C := C) :=
  formationChain (X.d 1 0 ≫ S.projection)

def lowerCompressedInclusionComponent {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) (i : ℤ) : (lowerCompressedChain S).X i ⟶ X.X i :=
  if h₀ : i=0 then
    eqToHom (by rw [h₀]; rfl) ≫ S.inclusion ≫ eqToHom (congrArg X.X h₀.symm)
  else if h₁ : i=1 then eqToHom (by rw [h₁]; rfl)
  else 0

def lowerCompressedProjectionComponent {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) (i : ℤ) : X.X i ⟶ (lowerCompressedChain S).X i :=
  if h₀ : i=0 then
    eqToHom (congrArg X.X h₀) ≫ S.projection ≫ eqToHom (by rw [h₀]; rfl)
  else if h₁ : i=1 then eqToHom (by rw [h₁]; rfl)
  else 0

theorem lowerCompressedInclusion_zero {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) : lowerCompressedInclusionComponent S 0 = S.inclusion := by
  unfold lowerCompressedInclusionComponent
  rw [dite_eq_left (show (0 : ℤ)=0 from rfl)]
  change 𝟙 _ ≫ S.inclusion ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

theorem lowerCompressedProjection_zero {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) : lowerCompressedProjectionComponent S 0 = S.projection := by
  unfold lowerCompressedProjectionComponent
  rw [dite_eq_left (show (0 : ℤ)=0 from rfl)]
  change 𝟙 _ ≫ S.projection ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

theorem lowerCompressedInclusion_one {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) : lowerCompressedInclusionComponent S 1 = 𝟙 (X.X 1) := by
  unfold lowerCompressedInclusionComponent
  rw [dite_eq_right (show (1 : ℤ) ≠ 0 by decide), dite_eq_left (show (1 : ℤ)=1 from rfl)]
  rfl

theorem lowerCompressedProjection_one {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) : lowerCompressedProjectionComponent S 1 = 𝟙 (X.X 1) := by
  unfold lowerCompressedProjectionComponent
  rw [dite_eq_right (show (1 : ℤ) ≠ 0 by decide), dite_eq_left (show (1 : ℤ)=1 from rfl)]
  rfl

set_option backward.isDefEq.respectTransparency false in
def lowerCompressedInclusion {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) : lowerCompressedChain S ⟶ X where
  f := lowerCompressedInclusionComponent S
  comm' i j hij := by
    have hij' : j+1=i := hij
    by_cases hi₁ : i=1
    · subst i
      have hj : j=0 := by omega
      subst j
      change lowerCompressedInclusionComponent S 1 ≫ X.d 1 0 =
        (formationChain (X.d 1 0 ≫ S.projection)).d 1 0 ≫ lowerCompressedInclusionComponent S 0
      rw [lowerCompressedInclusion_one, lowerCompressedInclusion_zero, formationChain_d]
      change 𝟙 (X.X 1)≫X.d 1 0=(X.d 1 0≫S.projection)≫S.inclusion
      rw [Category.id_comp]
      exact (Category.assoc _ _ _).trans S.d_projection_inclusion |>.symm
    by_cases hi₀ : i=0
    · subst i
      have hj : j=(-1) := by omega
      subst j
      have hd : (lowerCompressedChain S).d 0 (-1)=0 :=
        (formationChain_isZero (X.d 1 0 ≫ S.projection) (by decide) (by decide)).eq_of_tgt _ _
      change lowerCompressedInclusionComponent S 0 ≫ X.d 0 (-1) =
        (lowerCompressedChain S).d 0 (-1) ≫ lowerCompressedInclusionComponent S (-1)
      rw [lowerCompressedInclusion_zero, hd, S.inclusion_d, zero_comp]
    exact (formationChain_isZero (X.d 1 0 ≫ S.projection) hi₀ hi₁).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def lowerCompressedProjection {X : ProjectiveChain (C := C)} {h : X.X (-1) ⟶ X.X 0}
    (S : LowerDegreeSplitting X h) (hb : ∀ i > 1, IsZero (X.X i)) : X ⟶ lowerCompressedChain S where
  f := lowerCompressedProjectionComponent S
  comm' i j hij := by
    have hij' : j+1=i := hij
    by_cases hj₀ : j=0
    · subst j
      have hi : i=1 := by omega
      subst i
      change lowerCompressedProjectionComponent S 1 ≫
        (formationChain (X.d 1 0 ≫ S.projection)).d 1 0 =
          X.d 1 0 ≫ lowerCompressedProjectionComponent S 0
      rw [lowerCompressedProjection_one, lowerCompressedProjection_zero, formationChain_d, Category.id_comp]
    by_cases hj₁ : j=1
    · exact (hb i (by omega)).eq_of_src _ _
    exact (formationChain_isZero (X.d 1 0 ≫ S.projection) hj₀ hj₁).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
def lowerCompressedHomotopy (p : SymmetricPoincareComplex d 1)
    (hb : ∀ i > 1, IsZero (p.chain.X i)) :
    Homotopy (𝟙 p.chain) (lowerCompressedProjection (degreeOneLowerSplitting d p hb) hb ≫
      lowerCompressedInclusion (degreeOneLowerSplitting d p hb)) := by
  let X := p.chain
  let S := degreeOneLowerSplitting d p hb
  let H := p.invForm.symm
  let f := lowerCompressedProjection S hb
  let g := lowerCompressedInclusion S
  let K := fun i j => if i<0 then H.hom i j else 0
  change Homotopy (𝟙 X) (f≫g)
  refine ⟨K,?_,?_⟩
  · intro i j hij
    unfold K
    split
    · exact H.zero i j hij
    · rfl
  · intro i
    let j := i-1
    let k := i+1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    have hki : (ComplexShape.down ℤ).Rel k i := rfl
    rw [dNext_eq _ hij, prevD_eq _ hki]
    change 𝟙 (X.X i) = X.d i j ≫ K j i + K i k ≫ X.d k i + (f≫g).f i
    by_cases hi : i<0
    · have hj : j<0 := by dsimp [j]; omega
      have hDX : IsZero ((projectiveDualChain d 1 X).X i) :=
        projectiveDualObj_isZero d (hb (1-i) (by omega))
      have hInv : p.homotopyInverse.f i = 0 := hDX.eq_of_tgt _ _
      have hfg : (f≫g).f i = 0 := by
        change lowerCompressedProjectionComponent S i ≫ lowerCompressedInclusionComponent S i = _
        rw [lowerCompressedProjectionComponent, dite_eq_right (show i≠0 by omega),
          dite_eq_right (show i≠1 by omega), zero_comp]
      have hH := H.comm i
      rw [dNext_eq _ hij, prevD_eq _ hki] at hH
      change 𝟙 (X.X i) = X.d i j ≫ H.hom j i + H.hom i k ≫ X.d k i +
        p.homotopyInverse.f i ≫ (p.structureData.chainMap d).f i at hH
      rw [hInv, zero_comp, add_zero] at hH
      simp only [K, ite_eq_left hi, ite_eq_left hj, hfg, add_zero]
      exact hH
    by_cases h₀ : i=0
    · clear hij hki
      subst j k
      subst i
      change 𝟙 (X.X 0) = X.d 0 (-1) ≫ K (-1) 0 + K 0 1 ≫ X.d 1 0 +
        lowerCompressedProjectionComponent S 0 ≫ lowerCompressedInclusionComponent S 0
      rw [lowerCompressedProjection_zero, lowerCompressedInclusion_zero, S.projection_inclusion]
      simp only [K, ite_eq_left (show (-1 : ℤ)<0 by decide), ite_eq_right (show ¬ (0 : ℤ)<0 by decide),
        zero_comp, add_zero]
      change 𝟙 (X.X 0) = X.d 0 (-1) ≫ H.hom (-1) 0 + (𝟙 _ - X.d 0 (-1) ≫ H.hom (-1) 0)
      abel
    by_cases h₁ : i=1
    · clear hij hki
      subst j k
      subst i
      change 𝟙 (X.X 1) = X.d 1 0 ≫ K 0 1 + K 1 2 ≫ X.d 2 1 +
        lowerCompressedProjectionComponent S 1 ≫ lowerCompressedInclusionComponent S 1
      simp only [K, ite_eq_right (show ¬ (0 : ℤ)<0 by decide), ite_eq_right (show ¬ (1 : ℤ)<0 by decide),
        zero_comp, comp_zero, zero_add, lowerCompressedProjection_one, lowerCompressedInclusion_one, Category.id_comp]
      rfl
    exact (hb i (by omega)).eq_of_src _ _

def lowerCompressedEquivalence (p : SymmetricPoincareComplex d 1)
    (hb : ∀ i > 1, IsZero (p.chain.X i)) :
    HomotopyEquiv p.chain (lowerCompressedChain (degreeOneLowerSplitting d p hb)) where
  hom := lowerCompressedProjection (degreeOneLowerSplitting d p hb) hb
  inv := lowerCompressedInclusion (degreeOneLowerSplitting d p hb)
  homotopyHomInvId := (lowerCompressedHomotopy d p hb).symm
  homotopyInvHomId := Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext i
    let S := degreeOneLowerSplitting d p hb
    change lowerCompressedInclusionComponent S i ≫ lowerCompressedProjectionComponent S i = 𝟙 _
    by_cases h₀ : i=0
    · subst i
      rw [lowerCompressedInclusion_zero, lowerCompressedProjection_zero]
      exact S.inclusion_projection
    by_cases h₁ : i=1
    · subst i
      rw [lowerCompressedInclusion_one, lowerCompressedProjection_one]
      exact Category.id_comp (𝟙 (p.chain.X 1))
    exact (formationChain_isZero (p.chain.d 1 0 ≫ S.projection) h₀ h₁).eq_of_src _ _)

end Novikov.AdditiveAdjoint

namespace Novikov.AdditiveAdjoint

universe u

variable {C : Type u} [Category C] [Preadditive C] [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]
  (d : AdditiveAdjoint C)

theorem degreeOneClass_formation (p : SymmetricPoincareComplex d 1)
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) :
    ∃ r : SymmetricPoincareComplex d 1, (∀ i, i≠0 → i≠1 → IsZero (r.chain.X i)) ∧
      gradedTranspose d r.chain 1 r.structureData.leading=r.structureData.leading ∧
      (∀ s, r.structureData.higher s=0) ∧ symmetricLClass d p=symmetricLClass d r := by
  obtain ⟨q,hq,hqs,hqz,he⟩ := projectiveSurgery_odd_nonpositiveAboveOne d p hs hz
  let e := lowerCompressedEquivalence d q hq
  let S := degreeOneLowerSplitting d q hq
  let Y := lowerCompressedChain S
  have hY : ∀ (i : ℤ), i≠0 → i≠1 → IsZero (Y.X i) :=
    fun _ h₀ h₁ => formationChain_isZero (q.chain.d 1 0 ≫ S.projection) h₀ h₁
  have hB : boundedProjectiveChain Y := ⟨0,1,fun i hi => hY i (by omega) (by omega)⟩
  let r := pushPoincareComplex d q e hB
  have hrs : gradedTranspose d r.chain 1 r.structureData.leading=r.structureData.leading := by
    change gradedTranspose d Y 1 (pushPairing d e.hom 1 q.structureData.leading) = _
    rw [pushPairing_transpose,hqs]
    rfl
  have hrz (s : ℕ) : r.structureData.higher s=0 := by
    change pushPairing d e.hom _ (q.structureData.higher s)=0
    rw [hqz,map_zero]
  exact ⟨r,hY,hrs,hrz,he.trans (symmetricLClass_equivalent d q r
    (pushPoincareComplex_equivalent d q e hB))⟩

end Novikov.AdditiveAdjoint

namespace Novikov

variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R]

local instance formationComplexSingleObjLinear : CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : R) (f : R)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : R) (f : R)

theorem ringProjectiveL_one_formation
    (p : (singleObjAdjointData R).matrixAdjointData.SymmetricPoincareComplex 1) :
    let d := (singleObjAdjointData R).matrixAdjointData
    ∃ r : d.SymmetricPoincareComplex 1, (∀ i, i≠0 → i≠1 → IsZero (r.chain.X i)) ∧
      d.gradedTranspose r.chain 1 r.structureData.leading=r.structureData.leading ∧
      (∀ s, r.structureData.higher s=0) ∧ d.symmetricLClass p=d.symmetricLClass r := by
  dsimp only
  let d := (singleObjAdjointData R).matrixAdjointData
  obtain ⟨q,hz,hs,he⟩ := (singleObjAdjointData R).complexProjectiveStrictification p
  obtain ⟨r,hr,hrs,hrz,hq⟩ := d.degreeOneClass_formation q hs hz
  exact ⟨r,hr,hrs,hrz,he.trans hq⟩

end Novikov
