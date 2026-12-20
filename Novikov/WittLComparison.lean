module

public import Novikov.SymmetricStrictification
public import Novikov.InducedSpectrum
public import Novikov.WittProjection

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C) [HasZeroObject (Karoubi C)]

abbrev zeroDegreeChain (P : Karoubi C) : ProjectiveChain (C := C) where
  X i := if i=0 then P else 0
  d _ _ := 0

theorem zeroDegreeChain_isZero (P : Karoubi C) {i : ℤ} (hi : i≠0) :
    IsZero ((zeroDegreeChain P).X i) := by
  change IsZero (if i=0 then P else 0)
  rw [ite_eq_right hi]
  exact isZero_zero _

theorem zeroDegreeChain_bounded (P : Karoubi C) : boundedProjectiveChain (zeroDegreeChain P) := by
  refine ⟨0,0,?_⟩
  intro i hi
  exact zeroDegreeChain_isZero P (by omega)

omit [HasZeroObject (Karoubi C)] in
theorem projectiveDualObj_isZero {P : Karoubi C} (hp : IsZero P) : IsZero (projectiveDualObj d P) := by
  rw [IsZero.iff_id_eq_zero] at hp ⊢
  rw [← d.projectiveAdjoint_id, hp, d.projectiveAdjoint_zero]

theorem zeroDegreeDual_isZero (P : Karoubi C) {i : ℤ} (hi : i≠0) :
    IsZero ((projectiveDualChain d 0 (zeroDegreeChain P)).X i) :=
  projectiveDualObj_isZero d (zeroDegreeChain_isZero P (show 0-i≠0 by omega))

def degreeZeroPairing (P : Karoubi C) (b : projectiveDualObj d P ⟶ P) :
    GradedPairing d (zeroDegreeChain P) 0 :=
  fun q =>
    if h : q.val.1=0 then
      eqToHom (congrArg (projectiveDualObj d) (show (zeroDegreeChain P).X q.val.1 = P by
        change (if q.val.1=0 then P else 0) = P
        rw [ite_eq_left h])) ≫ b ≫
      eqToHom (show P = (zeroDegreeChain P).X q.val.2 by
        have h₂ : q.val.2=0 := by have he := q.property; omega
        change P = (if q.val.2=0 then P else 0)
        rw [ite_eq_left h₂])
    else 0

theorem degreeZeroPairing_cycle (P : Karoubi C) (b : projectiveDualObj d P ⟶ P) :
    pairingBoundary d (zeroDegreeChain P) 0 (degreeZeroPairing d P b) = 0 := by
  funext q
  change projectiveAdjoint d (0 : (zeroDegreeChain P).X (q.val.1+1) ⟶ (zeroDegreeChain P).X q.val.1) ≫
    degreeZeroPairing d P b ⟨(q.val.1+1,q.val.2),by have _h:=q.property; dsimp; omega⟩ +
    orientationSign q.val.1 • (degreeZeroPairing d P b
      ⟨(q.val.1,q.val.2+1),by have _h:=q.property; dsimp; omega⟩ ≫
      (0 : (zeroDegreeChain P).X (q.val.2+1) ⟶ (zeroDegreeChain P).X q.val.2)) = 0
  rw [projectiveAdjoint_zero,zero_comp,comp_zero,smul_zero,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem degreeZeroPairing_transpose (P : Karoubi C) (b : projectiveDualObj d P ⟶ P)
    (hb : pairingTranspose d b = b) :
    gradedTranspose d (zeroDegreeChain P) 0 (degreeZeroPairing d P b) = degreeZeroPairing d P b := by
  funext q
  obtain ⟨⟨i,j⟩,h⟩ := q
  dsimp at h
  by_cases hi : i=0
  · subst i
    have hj : j=0 := by omega
    subst j
    change orientationSign 0 • pairingTranspose d
      (eqToHom (rfl : projectiveDualObj d P = _) ≫ b ≫ eqToHom (rfl : P=P)) =
        eqToHom (rfl : projectiveDualObj d P = _) ≫ b ≫ eqToHom (rfl : P=P)
    change orientationSign 0 • pairingTranspose d (𝟙 _ ≫ b ≫ 𝟙 _) = 𝟙 _ ≫ b ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [hb]
    have hs : orientationSign 0 = 1 := by norm_num [orientationSign]
    rw [hs,one_smul]
  · have hj : j≠0 := by omega
    change orientationSign (i*j) • pairingTranspose d (degreeZeroPairing d P b ⟨(j,i),by dsimp; omega⟩) =
      degreeZeroPairing d P b ⟨(i,j),h⟩
    unfold degreeZeroPairing
    rw [dite_eq_right hj,dite_eq_right hi,pairingTranspose_zero,smul_zero]

def degreeZeroSymmetricStructure (P : Karoubi C) (b : projectiveDualObj d P ⟶ P)
    (hb : pairingTranspose d b = b) : SymmetricStructure d (zeroDegreeChain P) 0 where
  leading := degreeZeroPairing d P b
  higher _ := 0
  leadingCycle := degreeZeroPairing_cycle d P b
  firstBoundary q := by
    rw [map_zero,degreeZeroPairing_transpose d P b hb]
    change (0 : projectiveDualObj d ((zeroDegreeChain P).X q.val.1) ⟶ (zeroDegreeChain P).X q.val.2) =
      degreeZeroPairing d P b q - degreeZeroPairing d P b q
    exact (sub_self _).symm
  higherBoundary s q := by
    rw [map_zero,map_zero]
    change (0 : projectiveDualObj d ((zeroDegreeChain P).X q.val.1) ⟶ (zeroDegreeChain P).X q.val.2) =
      0+orientationSign ((s+2 : ℕ) : ℤ) • 0
    rw [smul_zero,add_zero]

def degreeZeroFormComponentIso (P : Karoubi C) (b : projectiveDualObj d P ≅ P) (i : ℤ) :
    (projectiveDualChain d 0 (zeroDegreeChain P)).X i ≅ (zeroDegreeChain P).X i := by
  by_cases hi : i=0
  · subst i
    exact b
  · exact (zeroDegreeDual_isZero d P hi).iso (zeroDegreeChain_isZero P hi)

set_option backward.isDefEq.respectTransparency false in
def degreeZeroFormIso (P : Karoubi C) (b : projectiveDualObj d P ≅ P) :
    projectiveDualChain d 0 (zeroDegreeChain P) ≅ zeroDegreeChain P :=
  HomologicalComplex.Hom.isoOfComponents (degreeZeroFormComponentIso d P b) (by
    intro i j _
    change (degreeZeroFormComponentIso d P b i).hom ≫ (0 : _ ⟶ (zeroDegreeChain P).X j) =
      (orientationSign (0-i+1) • projectiveAdjoint d (0 : (zeroDegreeChain P).X (0-j) ⟶
        (zeroDegreeChain P).X (0-i))) ≫ (degreeZeroFormComponentIso d P b j).hom
    rw [comp_zero,projectiveAdjoint_zero,smul_zero,zero_comp])

set_option backward.isDefEq.respectTransparency false in
def degreeZeroPoincareComplex (P : Karoubi C) (b : projectiveDualObj d P ≅ P)
    (hb : pairingTranspose d b.hom = b.hom) : SymmetricPoincareComplex d 0 := by
  let φ := degreeZeroSymmetricStructure d P b.hom hb
  let e := degreeZeroFormIso d P b
  have he : φ.chainMap d = e.hom := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i=0
    · subst i
      change degreeZeroPairing d P b.hom ⟨(0,0),rfl⟩ = (degreeZeroFormComponentIso d P b 0).hom
      unfold degreeZeroPairing degreeZeroFormComponentIso
      simp
    · exact (zeroDegreeChain_isZero P hi).eq_of_tgt _ _
  exact {
    chain := zeroDegreeChain P
    bounded := zeroDegreeChain_bounded P
    structureData := φ
    homotopyInverse := e.inv
    formInv := Homotopy.ofEq (by rw [he,e.hom_inv_id])
    invForm := Homotopy.ofEq (by rw [he,e.inv_hom_id]) }

set_option backward.isDefEq.respectTransparency false in
def zeroDegreeChainMap {P Q : Karoubi C} (f : P ⟶ Q) :
    zeroDegreeChain P ⟶ zeroDegreeChain Q where
  f i := if hi : i=0 then
    eqToHom (show (zeroDegreeChain P).X i = P by subst i; rfl) ≫ f ≫
      eqToHom (show Q = (zeroDegreeChain Q).X i by subst i; rfl)
    else 0
  comm' i j _ := by
    change _ ≫ (0 : _ ⟶ _) = (0 : _ ⟶ _) ≫ _
    exact comp_zero.trans zero_comp.symm

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeChainMap_zero_component {P Q : Karoubi C} (f : P ⟶ Q) :
    (zeroDegreeChainMap f).f 0 = f := by
  change 𝟙 P ≫ f ≫ 𝟙 Q = f
  simp

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeChainMap_id (P : Karoubi C) : zeroDegreeChainMap (𝟙 P) = 𝟙 (zeroDegreeChain P) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0
  · subst i
    exact zeroDegreeChainMap_zero_component _
  · exact (zeroDegreeChain_isZero P hi).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeChainMap_comp {P Q S : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ S) :
    zeroDegreeChainMap (f ≫ g) = zeroDegreeChainMap f ≫ zeroDegreeChainMap g := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0
  · subst i
    change (zeroDegreeChainMap (f≫g)).f 0 = (zeroDegreeChainMap f).f 0 ≫ (zeroDegreeChainMap g).f 0
    rw [zeroDegreeChainMap_zero_component,zeroDegreeChainMap_zero_component,zeroDegreeChainMap_zero_component]
  · exact (zeroDegreeChain_isZero S hi).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeChainMap_add {P Q : Karoubi C} (f g : P ⟶ Q) :
    zeroDegreeChainMap (f + g) = zeroDegreeChainMap f + zeroDegreeChainMap g := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0
  · subst i
    change (zeroDegreeChainMap (f+g)).f 0 = (zeroDegreeChainMap f).f 0 + (zeroDegreeChainMap g).f 0
    rw [zeroDegreeChainMap_zero_component,zeroDegreeChainMap_zero_component,zeroDegreeChainMap_zero_component]
  · exact (zeroDegreeChain_isZero Q hi).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeChainMap_zero (P Q : Karoubi C) :
    zeroDegreeChainMap (0 : P ⟶ Q) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0
  · subst i
    exact zeroDegreeChainMap_zero_component _
  · exact (zeroDegreeChain_isZero Q hi).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
def zeroDegreeChainIso {P Q : Karoubi C} (e : P ≅ Q) :
    zeroDegreeChain P ≅ zeroDegreeChain Q where
  hom := zeroDegreeChainMap e.hom
  inv := zeroDegreeChainMap e.inv
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i=0
    · subst i
      change (zeroDegreeChainMap e.hom).f 0 ≫ (zeroDegreeChainMap e.inv).f 0 = _
      rw [zeroDegreeChainMap_zero_component,zeroDegreeChainMap_zero_component]
      exact e.hom_inv_id
    · exact (zeroDegreeChain_isZero P hi).eq_of_tgt _ _
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i=0
    · subst i
      change (zeroDegreeChainMap e.inv).f 0 ≫ (zeroDegreeChainMap e.hom).f 0 = _
      rw [zeroDegreeChainMap_zero_component,zeroDegreeChainMap_zero_component]
      exact e.inv_hom_id
    · exact (zeroDegreeChain_isZero Q hi).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
theorem degreeZeroPairing_push {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ P) (b' : projectiveDualObj d Q ⟶ Q)
    (hf : projectiveAdjoint d f ≫ b ≫ f = b') :
    pushPairing d (zeroDegreeChainMap f) 0 (degreeZeroPairing d P b) =
      degreeZeroPairing d Q b' := by
  funext q
  obtain ⟨⟨i,j⟩,h⟩ := q
  dsimp at h
  by_cases hi : i=0
  · subst i
    have hj : j=0 := by omega
    subst j
    change projectiveAdjoint d ((zeroDegreeChainMap f).f 0) ≫
      degreeZeroPairing d P b ⟨(0,0),rfl⟩ ≫ (zeroDegreeChainMap f).f 0 =
        degreeZeroPairing d Q b' ⟨(0,0),rfl⟩
    rw [zeroDegreeChainMap_zero_component]
    change projectiveAdjoint d f ≫ (𝟙 _ ≫ b ≫ 𝟙 _) ≫ f = 𝟙 _ ≫ b' ≫ 𝟙 _
    simpa only [Category.id_comp, Category.comp_id] using hf
  · exact (zeroDegreeChain_isZero Q (show j≠0 by omega)).eq_of_tgt _ _

omit [HasZeroObject (Karoubi C)] in
theorem symmetricStructure_eq {X : ProjectiveChain (C := C)} {n : ℤ}
    {p q : SymmetricStructure d X n} (hlead : p.leading = q.leading)
    (hhigher : p.higher = q.higher) : p = q := by
  cases p
  cases q
  cases hlead
  cases hhigher
  rfl

theorem degreeZeroSymmetricStructure_push {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ P) (b' : projectiveDualObj d Q ⟶ Q)
    (hb : pairingTranspose d b = b) (hb' : pairingTranspose d b' = b')
    (hf : projectiveAdjoint d f ≫ b ≫ f = b') :
    pushSymmetricStructure d (zeroDegreeChainMap f) (degreeZeroSymmetricStructure d P b hb) =
      degreeZeroSymmetricStructure d Q b' hb' := by
  let p := pushSymmetricStructure d (zeroDegreeChainMap f) (degreeZeroSymmetricStructure d P b hb)
  let q := degreeZeroSymmetricStructure d Q b' hb'
  have hlead : p.leading = q.leading := degreeZeroPairing_push d f b b' hf
  have hhigher : p.higher = q.higher := by
    funext s
    exact map_zero _
  exact symmetricStructure_eq d hlead hhigher


theorem degreeZeroPoincareComplex_equivalent {P Q : Karoubi C} (e : P ≅ Q)
    (b : projectiveDualObj d P ≅ P) (b' : projectiveDualObj d Q ≅ Q)
    (hb : pairingTranspose d b.hom = b.hom) (hb' : pairingTranspose d b'.hom = b'.hom)
    (he : projectiveAdjoint d e.hom ≫ b.hom ≫ e.hom = b'.hom) :
    (degreeZeroPoincareComplex d P b hb).equivalent d
      (degreeZeroPoincareComplex d Q b' hb') := by
  refine ⟨HomotopyEquiv.ofIso (zeroDegreeChainIso e), ?_⟩
  change structureHomotopic d
    (pushSymmetricStructure d (zeroDegreeChainMap e.hom) (degreeZeroSymmetricStructure d P b.hom hb))
    (degreeZeroSymmetricStructure d Q b'.hom hb')
  rw [degreeZeroSymmetricStructure_push d e.hom b.hom b'.hom hb hb' he]
  exact structureHomotopic_refl d _

set_option backward.isDefEq.respectTransparency false in
theorem degreeZeroPairing_push_sum {P Q S : Karoubi C}
    (i : P ⟶ S) (j : Q ⟶ S)
    (a : projectiveDualObj d P ⟶ P) (b : projectiveDualObj d Q ⟶ Q)
    (c : projectiveDualObj d S ⟶ S)
    (hf : projectiveAdjoint d i ≫ a ≫ i + projectiveAdjoint d j ≫ b ≫ j = c) :
    pushPairing d (zeroDegreeChainMap i) 0 (degreeZeroPairing d P a) +
      pushPairing d (zeroDegreeChainMap j) 0 (degreeZeroPairing d Q b) =
        degreeZeroPairing d S c := by
  rw [degreeZeroPairing_push d i a _ rfl, degreeZeroPairing_push d j b _ rfl]
  funext t
  obtain ⟨⟨k,l⟩,h⟩ := t
  dsimp at h
  by_cases hk : k=0
  · subst k
    have hl : l=0 := by omega
    subst l
    change (𝟙 _ ≫ (projectiveAdjoint d i ≫ a ≫ i) ≫ 𝟙 _) +
      (𝟙 _ ≫ (projectiveAdjoint d j ≫ b ≫ j) ≫ 𝟙 _) = 𝟙 _ ≫ c ≫ 𝟙 _
    simpa only [Category.id_comp,Category.comp_id] using hf
  · exact (zeroDegreeChain_isZero S (show l≠0 by omega)).eq_of_tgt _ _

theorem degreeZeroPoincareComplex_sum {P Q S : Karoubi C}
    (a : projectiveDualObj d P ≅ P) (b : projectiveDualObj d Q ≅ Q)
    (c : projectiveDualObj d S ≅ S)
    (ha : pairingTranspose d a.hom = a.hom) (hb : pairingTranspose d b.hom = b.hom)
    (hc : pairingTranspose d c.hom = c.hom)
    (i : P ⟶ S) (j : Q ⟶ S) (π : S ⟶ P) (ρ : S ⟶ Q)
    (hi : i≫π=𝟙 P) (hj : j≫ρ=𝟙 Q) (hij : i≫ρ=0) (hji : j≫π=0)
    (hs : π≫i + ρ≫j = 𝟙 S)
    (hf : projectiveAdjoint d i ≫ a.hom ≫ i + projectiveAdjoint d j ≫ b.hom ≫ j = c.hom) :
    (degreeZeroPoincareComplex d P a ha).orthogonalSum d
      (degreeZeroPoincareComplex d Q b hb) (degreeZeroPoincareComplex d S c hc) := by
  refine ⟨zeroDegreeChainMap i,zeroDegreeChainMap j,zeroDegreeChainMap π,zeroDegreeChainMap ρ,
    ?_,?_,?_,?_,?_,?_⟩
  · change zeroDegreeChainMap i ≫ zeroDegreeChainMap π = 𝟙 (zeroDegreeChain P)
    rw [← zeroDegreeChainMap_comp,hi,zeroDegreeChainMap_id]
  · change zeroDegreeChainMap j ≫ zeroDegreeChainMap ρ = 𝟙 (zeroDegreeChain Q)
    rw [← zeroDegreeChainMap_comp,hj,zeroDegreeChainMap_id]
  · change zeroDegreeChainMap i ≫ zeroDegreeChainMap ρ = (0 : zeroDegreeChain P ⟶ zeroDegreeChain Q)
    rw [← zeroDegreeChainMap_comp,hij,zeroDegreeChainMap_zero]
  · change zeroDegreeChainMap j ≫ zeroDegreeChainMap π = (0 : zeroDegreeChain Q ⟶ zeroDegreeChain P)
    rw [← zeroDegreeChainMap_comp,hji,zeroDegreeChainMap_zero]
  · change zeroDegreeChainMap π ≫ zeroDegreeChainMap i + zeroDegreeChainMap ρ ≫ zeroDegreeChainMap j =
      𝟙 (zeroDegreeChain S)
    rw [← zeroDegreeChainMap_comp,← zeroDegreeChainMap_comp,← zeroDegreeChainMap_add,hs,zeroDegreeChainMap_id]
  · change structureHomotopic d (addSymmetricStructures d
      (pushSymmetricStructure d (zeroDegreeChainMap i) (degreeZeroSymmetricStructure d P a.hom ha))
      (pushSymmetricStructure d (zeroDegreeChainMap j) (degreeZeroSymmetricStructure d Q b.hom hb)))
        (degreeZeroSymmetricStructure d S c.hom hc)
    have hh : addSymmetricStructures d
        (pushSymmetricStructure d (zeroDegreeChainMap i) (degreeZeroSymmetricStructure d P a.hom ha))
        (pushSymmetricStructure d (zeroDegreeChainMap j) (degreeZeroSymmetricStructure d Q b.hom hb)) =
          degreeZeroSymmetricStructure d S c.hom hc := by
      apply symmetricStructure_eq d
      · exact degreeZeroPairing_push_sum d i j a.hom b.hom c.hom hf
      · funext s
        change pushPairing d (zeroDegreeChainMap i) _ 0 +
          pushPairing d (zeroDegreeChainMap j) _ 0 = 0
        rw [map_zero,map_zero,add_zero]
    rw [hh]
    exact structureHomotopic_refl d _

section HyperbolicBoundary

variable [HasFiniteBiproducts C]

open HomologicalComplex.homotopyCofiber

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasFiniteBiproducts C] in
theorem zeroDegreeDualOne_isZero (Q : Karoubi C) {i : ℤ} (hi : i≠1) :
    IsZero ((projectiveDualChain d 1 (zeroDegreeChain Q)).X i) :=
  projectiveDualObj_isZero d (zeroDegreeChain_isZero Q (show 1-i≠0 by omega))

theorem zeroDegreeCofiber_isZero {P Q : Karoubi C} (f : P ⟶ Q)
    {i : ℤ} (hi₀ : i≠0) (hi₁ : i≠1) :
    IsZero ((HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X i) := by
  apply isZero_X (zeroDegreeChainMap f) i
  · exact zeroDegreeChain_isZero Q hi₀
  · intro j h
    have h' : j+1=i := h
    exact zeroDegreeChain_isZero P (by omega)

theorem zeroDegreeCofiber_d {P Q : Karoubi C} (f : P ⟶ Q) :
    (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).d 1 0 =
      fstX (zeroDegreeChainMap f) 1 0 (by decide) ≫ f ≫ inrX (zeroDegreeChainMap f) 0 := by
  apply ext_to_X (zeroDegreeChainMap f) 0 (-1) (by decide)
  · exact (zeroDegreeChain_isZero P (show (-1 : ℤ) ≠ 0 by decide)).eq_of_tgt _ _
  · calc
      _ = fstX (zeroDegreeChainMap f) 1 0 (by decide) ≫ (zeroDegreeChainMap f).f 0 +
          sndX (zeroDegreeChainMap f) 1 ≫ (zeroDegreeChain Q).d 1 0 := d_sndX _ _ _ (by decide)
      _ = _ := by
        change _ ≫ (zeroDegreeChainMap f).f 0 + _ ≫ (0 : _ ⟶ _) = _
        rw [zeroDegreeChainMap_zero_component,comp_zero,add_zero]
        simp only [Category.assoc,inrX_sndX]
        exact congrArg (fun m : P ⟶ Q => fstX (zeroDegreeChainMap f) 1 0 (by decide) ≫ m)
          (Category.comp_id f).symm

def zeroDegreeRelativeStructure {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ P) (hb : pairingTranspose d b = b)
    (hf : projectiveAdjoint d f ≫ b ≫ f = 0) :
    RelativeSymmetricStructure d (zeroDegreeChainMap f) 1 where
  boundaryStructure := degreeZeroSymmetricStructure d P b hb
  leading := 0
  higher _ := 0
  leadingBoundary := by
    change pairingBoundary d (zeroDegreeChain Q) 1 0 = pushPairing d (zeroDegreeChainMap f) 0 (degreeZeroPairing d P b)
    rw [map_zero, degreeZeroPairing_push d f b 0 hf]
    funext t
    obtain ⟨⟨i,j⟩,h⟩ := t
    dsimp at h
    by_cases hi : i=0
    · subst i
      have hj : j=0 := by omega
      subst j
      change 0 = 𝟙 _ ≫ (0 : projectiveDualObj d Q ⟶ Q) ≫ 𝟙 _
      simp
    · exact (zeroDegreeChain_isZero Q (show j≠0 by omega)).eq_of_tgt _ _
  firstBoundary t := by
    change pairingBoundary d (zeroDegreeChain Q) 2 0 _ =
      pushPairing d (zeroDegreeChainMap f) 1 0 _ + -((0 : GradedPairing d (zeroDegreeChain Q) 1) t - gradedTranspose d (zeroDegreeChain Q) 1 0 t)
    rw [map_zero,map_zero,map_zero]
    simp
  higherBoundary s t := by
    change pairingBoundary d (zeroDegreeChain Q) (1+(s+2 : ℕ)) 0 _ =
      pushPairing d (zeroDegreeChainMap f) (0+(s+2 : ℕ)) 0 _ +
      -((0 : GradedPairing d (zeroDegreeChain Q) (1+(s+1 : ℕ))) t + orientationSign ((s+2 : ℕ) : ℤ) • gradedTranspose d (zeroDegreeChain Q) (1+(s+1 : ℕ)) 0 t)
    rw [map_zero,map_zero,map_zero]
    simp

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeRelativeComponent_one {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ P) (hb : pairingTranspose d b = b)
    (hf : projectiveAdjoint d f ≫ b ≫ f = 0) :
    (zeroDegreeRelativeStructure d f b hb hf).relativeComponent d 1 =
      (-(projectiveAdjoint d f ≫ b)) ≫ inlX (zeroDegreeChainMap f) 0 1 (by decide) := by
  unfold RelativeSymmetricStructure.relativeComponent
  change (orientationSign 1 • (projectiveAdjoint d ((zeroDegreeChainMap f).f 0) ≫
    degreeZeroPairing d P b ⟨(0,0),rfl⟩)) ≫ inlX (zeroDegreeChainMap f) 0 1 (by decide) +
      (0 : projectiveDualObj d ((zeroDegreeChain Q).X 0) ⟶ (zeroDegreeChain Q).X 1) ≫ inrX (zeroDegreeChainMap f) 1 = _
  rw [zeroDegreeChainMap_zero_component,zero_comp,add_zero]
  change (orientationSign 1 • (projectiveAdjoint d f ≫ (𝟙 _ ≫ b ≫ 𝟙 _))) ≫ _ = _
  have hs : orientationSign 1 = -1 := by norm_num [orientationSign]
  rw [hs,neg_one_zsmul,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
def zeroDegreeRelativeForm {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ P) (hb : pairingTranspose d b = b)
    (hf : projectiveAdjoint d f ≫ b ≫ f = 0) :
    projectiveDualChain d 1 (zeroDegreeChain Q) ⟶
      HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f) where
  f i := (zeroDegreeRelativeStructure d f b hb hf).relativeComponent d i
  comm' i j h := by
    by_cases hi : i=1
    · subst i
      have hj : j=0 := by omega
      subst j
      change (zeroDegreeRelativeStructure d f b hb hf).relativeComponent d 1 ≫
        (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).d 1 0 =
          (projectiveDualChain d 1 (zeroDegreeChain Q)).d 1 0 ≫ _
      rw [zeroDegreeRelativeComponent_one,zeroDegreeCofiber_d]
      change _ = (orientationSign _ • projectiveAdjoint d (0 : _ ⟶ _)) ≫ _
      rw [projectiveAdjoint_zero,smul_zero,zero_comp]
      change ((-(projectiveAdjoint d f ≫ b)) ≫ inlX (zeroDegreeChainMap f) 0 1 (by decide)) ≫
        (fstX (zeroDegreeChainMap f) 1 0 (by decide) ≫ f ≫ inrX (zeroDegreeChainMap f) 0) =
          (0 : projectiveDualObj d Q ⟶ (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 0)
      let l : P ⟶ (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 1 :=
        inlX (zeroDegreeChainMap f) 0 1 (by decide)
      let r : (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 1 ⟶ P :=
        fstX (zeroDegreeChainMap f) 1 0 (by decide)
      let v : Q ⟶ (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 0 :=
        inrX (zeroDegreeChainMap f) 0
      have hpair : l ≫ r = 𝟙 P := inlX_fstX _ _ _ (by decide)
      let a : projectiveDualObj d Q ⟶ P := projectiveAdjoint d f ≫ b
      have ha : a ≫ f = 0 := (Category.assoc _ _ _).trans hf
      change ((-a) ≫ l) ≫ (r ≫ f ≫ v) = 0
      calc
        _ = (-a) ≫ (l ≫ r) ≫ (f ≫ v) := by simp only [Category.assoc]
        _ = (-a) ≫ (f ≫ v) := by rw [hpair,Category.id_comp]
        _ = (-(a ≫ f)) ≫ v := by rw [← Category.assoc,neg_comp]
        _ = _ := by rw [ha,neg_zero,zero_comp]
    · exact (zeroDegreeDualOne_isZero d Q hi).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def zeroDegreeRelativeInverse {P Q : Karoubi C} (f : P ⟶ Q)
    (k : P ⟶ projectiveDualObj d Q) :
    HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f) ⟶
      projectiveDualChain d 1 (zeroDegreeChain Q) where
  f i := if hi : i=1 then
    eqToHom (by subst i; rfl) ≫ fstX (zeroDegreeChainMap f) 1 0 (by decide) ≫
      (-k) ≫ eqToHom (by subst i; rfl)
    else 0
  comm' i j h := by
    by_cases hj : j=1
    · have hi : i=2 := by change j+1=i at h; omega
      exact (zeroDegreeCofiber_isZero f (show i≠0 by omega) (show i≠1 by omega)).eq_of_src _ _
    · exact (zeroDegreeDualOne_isZero d Q hj).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeRelativeInverse_one {P Q : Karoubi C} (f : P ⟶ Q)
    (k : P ⟶ projectiveDualObj d Q) :
    (zeroDegreeRelativeInverse d f k).f 1 =
      fstX (zeroDegreeChainMap f) 1 0 (by decide) ≫ (-k) := by
  change 𝟙 _ ≫ fstX (zeroDegreeChainMap f) 1 0 (by decide) ≫ (-k) ≫ 𝟙 _ = _
  simp

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeRelativeForm_inv {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ P) (hb : pairingTranspose d b = b)
    (hf : projectiveAdjoint d f ≫ b ≫ f = 0)
    (k : P ⟶ projectiveDualObj d Q) (hk : (projectiveAdjoint d f ≫ b) ≫ k = 𝟙 _) :
    zeroDegreeRelativeForm d f b hb hf ≫ zeroDegreeRelativeInverse d f k =
      𝟙 (projectiveDualChain d 1 (zeroDegreeChain Q)) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=1
  · subst i
    change (zeroDegreeRelativeStructure d f b hb hf).relativeComponent d 1 ≫
      (zeroDegreeRelativeInverse d f k).f 1 = _
    rw [zeroDegreeRelativeComponent_one,zeroDegreeRelativeInverse_one]
    change ((-(projectiveAdjoint d f ≫ b)) ≫ inlX (zeroDegreeChainMap f) 0 1 (by decide)) ≫
      (fstX (zeroDegreeChainMap f) 1 0 (by decide) ≫ (-k)) = 𝟙 (projectiveDualObj d Q)
    let l : P ⟶ (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 1 :=
      inlX (zeroDegreeChainMap f) 0 1 (by decide)
    let r : (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 1 ⟶ P :=
      fstX (zeroDegreeChainMap f) 1 0 (by decide)
    have hpair : l ≫ r = 𝟙 P := inlX_fstX _ _ _ (by decide)
    let a : projectiveDualObj d Q ⟶ P := projectiveAdjoint d f ≫ b
    have ha : a ≫ k = 𝟙 _ := hk
    change ((-a) ≫ l) ≫ (r ≫ (-k)) = 𝟙 (projectiveDualObj d Q)
    calc
      _ = (-a) ≫ (l≫r) ≫ (-k) := by simp only [Category.assoc]
      _ = (-a) ≫ (-k) := by rw [hpair,Category.id_comp]
      _ = a ≫ k := by rw [neg_comp,comp_neg,neg_neg]
      _ = _ := ha
  · exact (zeroDegreeDualOne_isZero d Q hi).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def zeroDegreeConeContractionComponent {P Q : Karoubi C} (f : P ⟶ Q) (s : Q ⟶ P)
    (i j : ℤ) : (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X i ⟶
      (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X j :=
  if h : i=0 ∧ j=1 then
    eqToHom (by rw [h.1]; rfl) ≫ sndX (zeroDegreeChainMap f) 0 ≫ s ≫
      inlX (zeroDegreeChainMap f) 0 1 (by decide) ≫ eqToHom (by rw [h.2]; rfl)
  else 0

set_option backward.isDefEq.respectTransparency false in
theorem zeroDegreeConeContractionComponent_zero_one {P Q : Karoubi C} (f : P ⟶ Q) (s : Q ⟶ P) :
    zeroDegreeConeContractionComponent f s 0 1 =
      sndX (zeroDegreeChainMap f) 0 ≫ s ≫ inlX (zeroDegreeChainMap f) 0 1 (by decide) := by
  change 𝟙 _ ≫ sndX (zeroDegreeChainMap f) 0 ≫ s ≫
    inlX (zeroDegreeChainMap f) 0 1 (by decide) ≫ 𝟙 _ = _
  simp

set_option backward.isDefEq.respectTransparency false in
def zeroDegreeRelativeInvForm {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ⟶ P) (hb : pairingTranspose d b = b)
    (hf : projectiveAdjoint d f ≫ b ≫ f = 0)
    (s : Q ⟶ P) (k : P ⟶ projectiveDualObj d Q)
    (hs : s ≫ f = 𝟙 Q)
    (hsplit : f ≫ s + k ≫ (projectiveAdjoint d f ≫ b) = 𝟙 P) :
    Homotopy (𝟙 (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)))
      (zeroDegreeRelativeInverse d f k ≫ zeroDegreeRelativeForm d f b hb hf) where
  hom := zeroDegreeConeContractionComponent f s
  zero i j hj := by
    unfold zeroDegreeConeContractionComponent
    rw [dite_eq_right]
    rintro ⟨rfl,rfl⟩
    exact hj (by decide)
  comm i := by
    by_cases hi₀ : i=0
    · subst i
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide)]
      change 𝟙 _ = _ ≫ zeroDegreeConeContractionComponent f s (-1) 0 +
        zeroDegreeConeContractionComponent f s 0 1 ≫ _ +
          (zeroDegreeRelativeInverse d f k).f 0 ≫ _
      have hz : zeroDegreeConeContractionComponent f s (-1) 0 = 0 :=
        (zeroDegreeCofiber_isZero f (by decide) (by decide)).eq_of_src _ _
      have hzero : (zeroDegreeRelativeInverse d f k).f 0 = 0 :=
        (zeroDegreeDualOne_isZero d Q (by decide : (0:ℤ)≠1)).eq_of_tgt _ _
      rw [hz,hzero,comp_zero,zero_comp,zero_add,add_zero,
        zeroDegreeConeContractionComponent_zero_one,zeroDegreeCofiber_d]
      simp only [Category.assoc]
      apply ext_from_X (zeroDegreeChainMap f) (-1) 0 (by decide)
      · exact (zeroDegreeChain_isZero P (show (-1:ℤ)≠0 by decide)).eq_of_src _ _
      · let l : P ⟶ (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 1 :=
          inlX (zeroDegreeChainMap f) 0 1 (by decide)
        let r : (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 1 ⟶ P :=
          fstX (zeroDegreeChainMap f) 1 0 (by decide)
        let u : (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 0 ⟶ Q :=
          sndX (zeroDegreeChainMap f) 0
        let v : Q ⟶ (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 0 :=
          inrX (zeroDegreeChainMap f) 0
        have hlr : l ≫ r = 𝟙 P := inlX_fstX _ _ _ (by decide)
        have hvu : v ≫ u = 𝟙 Q := inrX_sndX _ _
        change v ≫ 𝟙 _ = v ≫ u ≫ s ≫ l ≫ r ≫ f ≫ v
        rw [Category.comp_id,← Category.assoc l r (f≫v),hlr,Category.id_comp,
          ← Category.assoc v u,hvu,Category.id_comp,← Category.assoc s f,hs,Category.id_comp]
    · by_cases hi₁ : i=1
      · subst i
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide),
          prevD_eq _ (show (ComplexShape.down ℤ).Rel 2 1 by decide)]
        change 𝟙 _ = _ ≫ zeroDegreeConeContractionComponent f s 0 1 +
          zeroDegreeConeContractionComponent f s 1 2 ≫ _ +
            (zeroDegreeRelativeInverse d f k).f 1 ≫
              (zeroDegreeRelativeStructure d f b hb hf).relativeComponent d 1
        have hz : zeroDegreeConeContractionComponent f s 1 2 = 0 :=
          (zeroDegreeCofiber_isZero f (by decide) (by decide)).eq_of_tgt _ _
        rw [hz,zero_comp,add_zero,zeroDegreeConeContractionComponent_zero_one,zeroDegreeCofiber_d,
          zeroDegreeRelativeInverse_one,zeroDegreeRelativeComponent_one]
        simp only [Category.assoc,inrX_sndX_assoc,neg_comp,comp_neg,neg_neg]
        apply ext_from_X (zeroDegreeChainMap f) 0 1 (by decide)
        · simp only [comp_add,inlX_fstX_assoc]
          let l : P ⟶ (HomologicalComplex.homotopyCofiber (zeroDegreeChainMap f)).X 1 :=
            inlX (zeroDegreeChainMap f) 0 1 (by decide)
          change l ≫ 𝟙 _ = f ≫ s ≫ l + k ≫ projectiveAdjoint d f ≫ b ≫ l
          rw [Category.comp_id]
          have hh := congrArg (fun t : P ⟶ P => t ≫ l) hsplit
          simpa only [add_comp,Category.assoc,Category.id_comp] using hh.symm
        · exact (zeroDegreeChain_isZero Q (show (1:ℤ)≠0 by decide)).eq_of_src _ _
      · exact (zeroDegreeCofiber_isZero f hi₀ hi₁).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def degreeZeroPoincareBoundary {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ≅ P) (hb : pairingTranspose d b.hom = b.hom)
    (hf : projectiveAdjoint d f ≫ b.hom ≫ f = 0)
    (s : Q ⟶ P) (k : P ⟶ projectiveDualObj d Q)
    (hs : s ≫ f = 𝟙 Q) (hk : (projectiveAdjoint d f ≫ b.hom) ≫ k = 𝟙 _)
    (hsplit : f ≫ s + k ≫ (projectiveAdjoint d f ≫ b.hom) = 𝟙 P) :
    SymmetricPoincarePair d 1 where
  boundaryChain := zeroDegreeChain P
  chain := zeroDegreeChain Q
  boundaryBounded := zeroDegreeChain_bounded P
  bounded := zeroDegreeChain_bounded Q
  inclusion := zeroDegreeChainMap f
  relativeStructure := zeroDegreeRelativeStructure d f b.hom hb hf
  boundaryInverse := (degreeZeroPoincareComplex d P b hb).homotopyInverse
  boundaryFormInv := (degreeZeroPoincareComplex d P b hb).formInv
  boundaryInvForm := (degreeZeroPoincareComplex d P b hb).invForm
  relativeForm := zeroDegreeRelativeForm d f b.hom hb hf
  relativeFormula _ := rfl
  relativeInverse := zeroDegreeRelativeInverse d f k
  relativeFormInv := Homotopy.ofEq (zeroDegreeRelativeForm_inv d f b.hom hb hf k hk)
  relativeInvForm := (zeroDegreeRelativeInvForm d f b.hom hb hf s k hs hsplit).symm

theorem degreeZeroPoincareComplex_nullCobordant {P Q : Karoubi C} (f : P ⟶ Q)
    (b : projectiveDualObj d P ≅ P) (hb : pairingTranspose d b.hom = b.hom)
    (hf : projectiveAdjoint d f ≫ b.hom ≫ f = 0)
    (s : Q ⟶ P) (k : P ⟶ projectiveDualObj d Q)
    (hs : s ≫ f = 𝟙 Q) (hk : (projectiveAdjoint d f ≫ b.hom) ≫ k = 𝟙 _)
    (hsplit : f ≫ s + k ≫ (projectiveAdjoint d f ≫ b.hom) = 𝟙 P) :
    nullCobordant d (n := 1) (degreeZeroPoincareComplex d P b hb) :=
  ⟨degreeZeroPoincareBoundary d f b hb hf s k hs hk hsplit,rfl⟩

end HyperbolicBoundary

end Novikov.AdditiveAdjoint

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R]

def freeMatrixObject (ι : Type) [Fintype ι] : Mat_ (SingleObj R) :=
  ⟨ι, fun _ => SingleObj.star R⟩

def matrixAsMorphism {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix κ ι R) :
    freeMatrixObject (R := R) ι ⟶ freeMatrixObject κ :=
  fun i j => M j i

omit [StarRing R] in
theorem matrixAsMorphism_comp {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (M : Matrix κ ι R) (N : Matrix ν κ R) :
    matrixAsMorphism M ≫ matrixAsMorphism N = matrixAsMorphism (N*M) := by
  apply Mat_.hom_ext
  intro i j
  rfl

theorem matrixAsMorphism_adjoint {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι R) :
    (singleObjAdjointData R).matrixAdjoint (matrixAsMorphism M) = matrixAsMorphism Mᴴ := rfl

def hermitianProjective {ι : Type} [Fintype ι] (b : HermitianFormData R ι) : Karoubi (Mat_ (SingleObj R)) where
  X := freeMatrixObject ι
  p := matrixAsMorphism b.projection
  idem := by rw [matrixAsMorphism_comp,b.projection_sq]

def hermitianDegreeZeroIso {ι : Type} [Fintype ι] (b : HermitianFormData R ι) :
    (singleObjAdjointData R).matrixAdjointData.projectiveDualObj (hermitianProjective b) ≅ hermitianProjective b where
  hom := ⟨matrixAsMorphism b.inverse, by
    change matrixAsMorphism b.projectionᴴ ≫ matrixAsMorphism b.inverse ≫ matrixAsMorphism b.projection =
      matrixAsMorphism b.inverse
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,b.inverse_corner]⟩
  inv := ⟨matrixAsMorphism b.gram, by
    change matrixAsMorphism b.projection ≫ matrixAsMorphism b.gram ≫ matrixAsMorphism b.projectionᴴ =
      matrixAsMorphism b.gram
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,b.gram_corner]⟩
  hom_inv_id := by
    apply Karoubi.hom_ext
    change matrixAsMorphism b.inverse ≫ matrixAsMorphism b.gram = matrixAsMorphism b.projectionᴴ
    rw [matrixAsMorphism_comp,b.gram_inverse]
  inv_hom_id := by
    apply Karoubi.hom_ext
    change matrixAsMorphism b.gram ≫ matrixAsMorphism b.inverse = matrixAsMorphism b.projection
    rw [matrixAsMorphism_comp,b.inverse_gram]

def hermitianPoincareComplex {ι : Type} [Fintype ι] (b : HermitianFormData R ι) :
    (singleObjAdjointData R).matrixAdjointData.SymmetricPoincareComplex 0 :=
  (singleObjAdjointData R).matrixAdjointData.degreeZeroPoincareComplex (hermitianProjective b)
    (hermitianDegreeZeroIso b) (by
      apply Karoubi.hom_ext
      change matrixAsMorphism b.inverseᴴ = matrixAsMorphism b.inverse
      rw [b.inverse_selfAdjoint])

namespace HermitianFormData.Isometry

theorem preserves_inverse {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : HermitianFormData R ι} {b : HermitianFormData R κ} (h : a.Isometry b) :
    h.forward * a.inverse * h.forwardᴴ = b.inverse := by
  have hf : b.projection * h.forward = h.forward := by
    conv_lhs => rw [← h.forward_corner]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc b.projection b.projection h.forward,b.projection_sq,h.forward_corner]
  have hfa : h.forward * a.projection = h.forward := by
    conv_lhs => rw [← h.forward_corner]
    rw [Matrix.mul_assoc (b.projection*h.forward) a.projection a.projection,a.projection_sq,h.forward_corner]
  have hg : h.backwardᴴ * a.gram * h.backward = b.gram := by
    calc
      _ = (h.forward*h.backward)ᴴ * b.gram * (h.forward*h.backward) := by
        rw [← h.preserves_gram, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.forward_backward,b.gram_corner]
  have hk : (h.forward * a.inverse * h.forwardᴴ) * b.gram = b.projection := by
    rw [← hg]
    calc
      _ = h.forward * a.inverse * (h.backward*h.forward)ᴴ * a.gram * h.backward := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = h.forward * a.inverse * a.gram * h.backward := by
        rw [h.backward_forward, Matrix.mul_assoc (h.forward*a.inverse) a.projectionᴴ a.gram]
        have ha : a.projectionᴴ * a.gram = a.gram := by
          conv_lhs => rw [← a.gram_corner]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc a.projectionᴴ a.projectionᴴ a.gram,
            ← conjTranspose_mul,a.projection_sq,a.gram_corner]
        rw [ha]
      _ = _ := by rw [Matrix.mul_assoc h.forward a.inverse a.gram,a.inverse_gram,hfa,h.forward_backward]
  have hb : b.projection * b.inverse = b.inverse := by
    conv_lhs => rw [← b.inverse_corner]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc b.projection b.projection b.inverse,b.projection_sq,b.inverse_corner]
  calc
    _ = (h.forward * a.inverse * h.forwardᴴ) * b.projectionᴴ := by
      rw [Matrix.mul_assoc (h.forward*a.inverse) h.forwardᴴ b.projectionᴴ, ← conjTranspose_mul,hf]
    _ = (h.forward * a.inverse * h.forwardᴴ) * (b.gram*b.inverse) := by rw [b.gram_inverse]
    _ = _ := by rw [← Matrix.mul_assoc,hk,hb]

end HermitianFormData.Isometry

def hermitianProjectiveIso {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : HermitianFormData R ι} {b : HermitianFormData R κ} (h : a.Isometry b) :
    hermitianProjective a ≅ hermitianProjective b where
  hom := ⟨matrixAsMorphism h.forward, by
    change matrixAsMorphism a.projection ≫ matrixAsMorphism h.forward ≫
      matrixAsMorphism b.projection = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,h.forward_corner]⟩
  inv := ⟨matrixAsMorphism h.backward, by
    change matrixAsMorphism b.projection ≫ matrixAsMorphism h.backward ≫
      matrixAsMorphism a.projection = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,h.backward_corner]⟩
  hom_inv_id := by
    apply Karoubi.hom_ext
    change matrixAsMorphism h.forward ≫ matrixAsMorphism h.backward = matrixAsMorphism a.projection
    rw [matrixAsMorphism_comp,h.backward_forward]
  inv_hom_id := by
    apply Karoubi.hom_ext
    change matrixAsMorphism h.backward ≫ matrixAsMorphism h.forward = matrixAsMorphism b.projection
    rw [matrixAsMorphism_comp,h.forward_backward]

set_option backward.isDefEq.respectTransparency false in
theorem hermitianPoincareComplex_isometry {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : HermitianFormData R ι} {b : HermitianFormData R κ} (h : a.Isometry b) :
    (hermitianPoincareComplex a).equivalent (singleObjAdjointData R).matrixAdjointData
      (hermitianPoincareComplex b) := by
  apply AdditiveAdjoint.degreeZeroPoincareComplex_equivalent _ (hermitianProjectiveIso h)
  apply Karoubi.hom_ext
  change matrixAsMorphism h.forwardᴴ ≫ matrixAsMorphism a.inverse ≫ matrixAsMorphism h.forward =
    matrixAsMorphism b.inverse
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp,h.preserves_inverse]

def hermitianSumInl {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    hermitianProjective a ⟶ hermitianProjective (a.orthogonalSum b) :=
  ⟨matrixAsMorphism (fromRows a.projection 0), by
    change matrixAsMorphism a.projection ≫ matrixAsMorphism (fromRows a.projection 0) ≫
      matrixAsMorphism (fromBlocks a.projection 0 0 b.projection) = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [fromRows_mul,fromBlocks_mul_fromRows,a.projection_sq]⟩

def hermitianSumInr {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    hermitianProjective b ⟶ hermitianProjective (a.orthogonalSum b) :=
  ⟨matrixAsMorphism (fromRows 0 b.projection), by
    change matrixAsMorphism b.projection ≫ matrixAsMorphism (fromRows 0 b.projection) ≫
      matrixAsMorphism (fromBlocks a.projection 0 0 b.projection) = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [fromRows_mul,fromBlocks_mul_fromRows,b.projection_sq]⟩

def hermitianSumFst {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    hermitianProjective (a.orthogonalSum b) ⟶ hermitianProjective a :=
  ⟨matrixAsMorphism (fromCols a.projection 0), by
    change matrixAsMorphism (fromBlocks a.projection 0 0 b.projection) ≫
      matrixAsMorphism (fromCols a.projection 0) ≫ matrixAsMorphism a.projection = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [mul_fromCols,fromCols_mul_fromBlocks,a.projection_sq]⟩

def hermitianSumSnd {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    hermitianProjective (a.orthogonalSum b) ⟶ hermitianProjective b :=
  ⟨matrixAsMorphism (fromCols 0 b.projection), by
    change matrixAsMorphism (fromBlocks a.projection 0 0 b.projection) ≫
      matrixAsMorphism (fromCols 0 b.projection) ≫ matrixAsMorphism b.projection = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [mul_fromCols,fromCols_mul_fromBlocks,b.projection_sq]⟩

set_option backward.isDefEq.respectTransparency false in
theorem hermitianPoincareComplex_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    (hermitianPoincareComplex a).orthogonalSum (singleObjAdjointData R).matrixAdjointData
      (hermitianPoincareComplex b) (hermitianPoincareComplex (a.orthogonalSum b)) := by
  apply AdditiveAdjoint.degreeZeroPoincareComplex_sum _ _ _ _ _ _ _
    (hermitianSumInl a b) (hermitianSumInr a b) (hermitianSumFst a b) (hermitianSumSnd a b)
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows a.projection 0) ≫ matrixAsMorphism (fromCols a.projection 0) =
      matrixAsMorphism a.projection
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,a.projection_sq,Matrix.zero_mul,add_zero]
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows 0 b.projection) ≫ matrixAsMorphism (fromCols 0 b.projection) =
      matrixAsMorphism b.projection
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,b.projection_sq,Matrix.zero_mul,zero_add]
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows a.projection 0) ≫ matrixAsMorphism (fromCols 0 b.projection) =
      matrixAsMorphism (0 : Matrix κ ι R)
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,add_zero]
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows 0 b.projection) ≫ matrixAsMorphism (fromCols a.projection 0) =
      matrixAsMorphism (0 : Matrix ι κ R)
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromCols a.projection 0) ≫ matrixAsMorphism (fromRows a.projection 0) +
      matrixAsMorphism (fromCols 0 b.projection) ≫ matrixAsMorphism (fromRows 0 b.projection) =
      matrixAsMorphism (fromBlocks a.projection 0 0 b.projection)
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    change matrixAsMorphism ((fromRows a.projection 0)*(fromCols a.projection 0) +
      (fromRows 0 b.projection)*(fromCols 0 b.projection)) = _
    simp only [fromRows_mul_fromCols,a.projection_sq,b.projection_sq,Matrix.mul_zero,Matrix.zero_mul]
    congr 1
    ext i j
    cases i <;> cases j <;> simp [fromBlocks]
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows a.projection 0)ᴴ ≫ matrixAsMorphism a.inverse ≫
      matrixAsMorphism (fromRows a.projection 0) +
      matrixAsMorphism (fromRows 0 b.projection)ᴴ ≫ matrixAsMorphism b.inverse ≫
        matrixAsMorphism (fromRows 0 b.projection) =
      matrixAsMorphism (fromBlocks a.inverse 0 0 b.inverse)
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,matrixAsMorphism_comp,matrixAsMorphism_comp]
    change matrixAsMorphism ((fromRows a.projection 0)*a.inverse*(fromRows a.projection 0)ᴴ +
      (fromRows 0 b.projection)*b.inverse*(fromRows 0 b.projection)ᴴ) = _
    simp [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,
      a.projection_inverse,a.inverse_projection_star,b.projection_inverse,b.inverse_projection_star]
    congr 1
    ext i j
    cases i <;> cases j <;> simp [fromBlocks,fromCols,fromRows]

def idempotentProjective {ι : Type} [Fintype ι] (p : Matrix ι ι R) (hp : p*p=p) :
    Karoubi (Mat_ (SingleObj R)) where
  X := freeMatrixObject ι
  p := matrixAsMorphism p
  idem := by rw [matrixAsMorphism_comp,hp]

def hyperbolicProjection {ι : Type} [Fintype ι] (p : Matrix ι ι R) (hp : p*p=p) :
    hermitianProjective (HermitianFormData.hyperbolic p hp) ⟶ idempotentProjective p hp :=
  ⟨matrixAsMorphism (fromCols p 0), by
    change matrixAsMorphism (fromBlocks p 0 0 pᴴ) ≫ matrixAsMorphism (fromCols p 0) ≫
      matrixAsMorphism p = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [fromCols_mul_fromBlocks,mul_fromCols,hp]⟩

def hyperbolicSection {ι : Type} [Fintype ι] (p : Matrix ι ι R) (hp : p*p=p) :
    idempotentProjective p hp ⟶ hermitianProjective (HermitianFormData.hyperbolic p hp) :=
  ⟨matrixAsMorphism (fromRows p 0), by
    change matrixAsMorphism p ≫ matrixAsMorphism (fromRows p 0) ≫
      matrixAsMorphism (fromBlocks p 0 0 pᴴ) = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [fromRows_mul,fromBlocks_mul_fromRows,hp]⟩

def hyperbolicDualProjection {ι : Type} [Fintype ι] (p : Matrix ι ι R) (hp : p*p=p) :
    hermitianProjective (HermitianFormData.hyperbolic p hp) ⟶
      (singleObjAdjointData R).matrixAdjointData.projectiveDualObj (idempotentProjective p hp) :=
  ⟨matrixAsMorphism (fromCols 0 pᴴ), by
    change matrixAsMorphism (fromBlocks p 0 0 pᴴ) ≫ matrixAsMorphism (fromCols 0 pᴴ) ≫
      matrixAsMorphism pᴴ = _
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    have hstar : pᴴ*pᴴ=pᴴ := by rw [← conjTranspose_mul,hp]
    simp [fromCols_mul_fromBlocks,mul_fromCols,hstar]⟩

set_option backward.isDefEq.respectTransparency false in
theorem hermitianPoincareComplex_hyperbolic {ι : Type} [Fintype ι]
    (p : Matrix ι ι R) (hp : p*p=p) :
    (singleObjAdjointData R).matrixAdjointData.nullCobordant (n := 1)
      (hermitianPoincareComplex (HermitianFormData.hyperbolic p hp)) := by
  have hstar : pᴴ*pᴴ=pᴴ := by rw [← conjTranspose_mul,hp]
  have hrow : (fromBlocks 0 p pᴴ 0 : Matrix (ι⊕ι) (ι⊕ι) R) *
      (fromRows pᴴ 0 : Matrix (ι⊕ι) ι R) = fromRows 0 pᴴ := by
    rw [fromBlocks_mul_fromRows]
    simp [hstar]
  apply AdditiveAdjoint.degreeZeroPoincareComplex_nullCobordant _
    (hyperbolicProjection p hp) _ _ _ (hyperbolicSection p hp) (hyperbolicDualProjection p hp)
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows p 0) ≫ matrixAsMorphism (fromCols p 0) = matrixAsMorphism p
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,hp,Matrix.zero_mul,add_zero]
  · apply Karoubi.hom_ext
    change (matrixAsMorphism (fromCols p 0)ᴴ ≫ matrixAsMorphism (fromBlocks 0 p pᴴ 0)) ≫
      matrixAsMorphism (fromCols 0 pᴴ) = matrixAsMorphism pᴴ
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,conjTranspose_zero,hrow,fromCols_mul_fromRows]
    simp [hstar]
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromCols p 0) ≫ matrixAsMorphism (fromRows p 0) +
      matrixAsMorphism (fromCols 0 pᴴ) ≫ (matrixAsMorphism (fromCols p 0)ᴴ ≫
        matrixAsMorphism (fromBlocks 0 p pᴴ 0)) = matrixAsMorphism (fromBlocks p 0 0 pᴴ)
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,matrixAsMorphism_comp]
    change matrixAsMorphism (((fromRows p 0 : Matrix (ι⊕ι) ι R)*(fromCols p 0 : Matrix ι (ι⊕ι) R)) +
      ((fromBlocks 0 p pᴴ 0 : Matrix (ι⊕ι) (ι⊕ι) R)*(fromCols p 0 : Matrix ι (ι⊕ι) R)ᴴ)*
        (fromCols 0 pᴴ : Matrix ι (ι⊕ι) R)) = _
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,conjTranspose_zero,hrow]
    simp only [fromRows_mul_fromCols,hp,hstar,Matrix.zero_mul,Matrix.mul_zero]
    congr 1
    ext i j
    cases i <;> cases j <;> simp [fromBlocks]
  · apply Karoubi.hom_ext
    change matrixAsMorphism (fromCols p 0)ᴴ ≫ matrixAsMorphism (fromBlocks 0 p pᴴ 0) ≫
      matrixAsMorphism (fromCols p 0) = matrixAsMorphism (0 : Matrix ι ι R)
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromBlocks,fromCols_mul_fromRows]

def hermitianLClass (b : HermitianForm R) :
    (singleObjAdjointData R).matrixAdjointData.ProjectiveSymmetricL 0 :=
  AdditiveAdjoint.symmetricLClass _ (hermitianPoincareComplex b.data)

theorem hermitianLClass_isometry (a b : HermitianForm R) (h : a.data.Isometry b.data) :
    hermitianLClass a = hermitianLClass b :=
  AdditiveAdjoint.symmetricLClass_equivalent _ _ _ (hermitianPoincareComplex_isometry h)

theorem hermitianLClass_sum (a b c : HermitianForm R)
    (h : (a.data.orthogonalSum b.data).Isometry c.data) :
    hermitianLClass c = hermitianLClass a + hermitianLClass b := by
  unfold hermitianLClass
  rw [← AdditiveAdjoint.symmetricLClass_equivalent _ _ _ (hermitianPoincareComplex_isometry h)]
  exact AdditiveAdjoint.symmetricLClass_sum _ _ _ _ (hermitianPoincareComplex_sum a.data b.data)

theorem hermitianLClass_hyperbolic (b : HermitianForm R) (n : ℕ) (p : Matrix (Fin n) (Fin n) R)
    (hp : p*p=p) (h : (HermitianFormData.hyperbolic p hp).Isometry b.data) :
    hermitianLClass b = 0 := by
  unfold hermitianLClass
  rw [← AdditiveAdjoint.symmetricLClass_equivalent _ _ _ (hermitianPoincareComplex_isometry h)]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure
    (.boundary _ (hermitianPoincareComplex_hyperbolic p hp)))

def wittToSymmetricL : Witt R →+
    (singleObjAdjointData R).matrixAdjointData.ProjectiveSymmetricL 0 :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift hermitianLClass) (by
    intro x hx
    have hker : HermitianForm.relations R ≤ (FreeAbelianGroup.lift (hermitianLClass (R := R))).ker := by
      apply (AddSubgroup.closure_le _).mpr
      intro y hy
      change HermitianForm.WittRelation R y at hy
      cases hy with
      | isometry a b h =>
        change FreeAbelianGroup.lift hermitianLClass (HermitianForm.generator a - HermitianForm.generator b) = 0
        rw [map_sub,HermitianForm.generator,HermitianForm.generator,FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of,
          hermitianLClass_isometry a b h,sub_self]
      | sum a b c h =>
        change FreeAbelianGroup.lift hermitianLClass (HermitianForm.generator c - HermitianForm.generator a -
          HermitianForm.generator b) = 0
        simp only [map_sub,HermitianForm.generator,FreeAbelianGroup.lift_apply_of]
        rw [hermitianLClass_sum a b c h,add_sub_cancel_left,sub_self]
      | hyperbolic b n p hp h =>
        change FreeAbelianGroup.lift hermitianLClass (HermitianForm.generator b) = 0
        rw [HermitianForm.generator,FreeAbelianGroup.lift_apply_of,hermitianLClass_hyperbolic b n p hp h]
    exact hker hx)

@[simp] theorem wittToSymmetricL_of (b : HermitianForm R) :
    wittToSymmetricL (Witt.of b) = hermitianLClass b :=
  FreeAbelianGroup.lift_apply_of _ _

section DegreeZeroNaturality

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]

open AdditiveAdjoint

set_option backward.isDefEq.respectTransparency false in
def mapZeroDegreeChainComponentIso {P : Karoubi (Mat_ C)} {Q : Karoubi (Mat_ D)}
    (e : (completedProjectiveFunctor F).obj P ≅ Q) (i : ℤ) :
    ((projectiveChainMapFunctor F).obj (zeroDegreeChain P)).X i ≅ (zeroDegreeChain Q).X i := by
  by_cases hi : i=0
  · subst i
    exact e
  · have hz : IsZero ((completedProjectiveFunctor F).obj ((zeroDegreeChain P).X i)) := by
      rw [IsZero.iff_id_eq_zero,← (completedProjectiveFunctor F).map_id,
        (IsZero.iff_id_eq_zero _).mp (zeroDegreeChain_isZero P hi), (completedProjectiveFunctor F).map_zero]
    exact hz.iso (zeroDegreeChain_isZero Q hi)

set_option backward.isDefEq.respectTransparency false in
def mapZeroDegreeChainIso {P : Karoubi (Mat_ C)} {Q : Karoubi (Mat_ D)}
    (e : (completedProjectiveFunctor F).obj P ≅ Q) :
    (projectiveChainMapFunctor F).obj (zeroDegreeChain P) ≅ zeroDegreeChain Q :=
  HomologicalComplex.Hom.isoOfComponents (mapZeroDegreeChainComponentIso F e) (by
    intro i j _
    change (mapZeroDegreeChainComponentIso F e i).hom ≫ (0 : _ ⟶ _) =
      (completedProjectiveFunctor F).map (0 : (zeroDegreeChain P).X i ⟶ (zeroDegreeChain P).X j) ≫
        (mapZeroDegreeChainComponentIso F e j).hom
    rw [(completedProjectiveFunctor F).map_zero,zero_comp,comp_zero])

variable (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
  (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))

set_option backward.isDefEq.respectTransparency false in
theorem mapDegreeZeroPairing_push {P : Karoubi (Mat_ C)} {Q : Karoubi (Mat_ D)}
    (e : (completedProjectiveFunctor F).obj P ≅ Q)
    (b : d.matrixAdjointData.projectiveDualObj P ⟶ P)
    (b' : d'.matrixAdjointData.projectiveDualObj Q ⟶ Q)
    (he : d'.matrixAdjointData.projectiveAdjoint e.hom ≫ mapProjectivePairing F d d' h b ≫ e.hom = b') :
    d'.matrixAdjointData.pushPairing (mapZeroDegreeChainIso F e).hom 0
      (mapGradedPairing F d d' h (zeroDegreeChain P) 0 (degreeZeroPairing d.matrixAdjointData P b)) =
      degreeZeroPairing d'.matrixAdjointData Q b' := by
  funext t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  dsimp at hij
  by_cases hi : i=0
  · subst i
    have hj : j=0 := by omega
    subst j
    change d'.matrixAdjointData.projectiveAdjoint e.hom ≫
      mapProjectivePairing F d d' h (𝟙 _ ≫ b ≫ 𝟙 _) ≫ e.hom = 𝟙 _ ≫ b' ≫ 𝟙 _
    simpa only [Category.id_comp,Category.comp_id] using he
  · exact (zeroDegreeChain_isZero Q (show j≠0 by omega)).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
theorem mapDegreeZeroPoincareComplex_equivalent {P : Karoubi (Mat_ C)} {Q : Karoubi (Mat_ D)}
    (e : (completedProjectiveFunctor F).obj P ≅ Q)
    (b : d.matrixAdjointData.projectiveDualObj P ≅ P)
    (b' : d'.matrixAdjointData.projectiveDualObj Q ≅ Q)
    (hb : d.matrixAdjointData.pairingTranspose b.hom = b.hom)
    (hb' : d'.matrixAdjointData.pairingTranspose b'.hom = b'.hom)
    (he : d'.matrixAdjointData.projectiveAdjoint e.hom ≫ mapProjectivePairing F d d' h b.hom ≫ e.hom = b'.hom) :
    (mapSymmetricPoincareComplex F d d' h (degreeZeroPoincareComplex d.matrixAdjointData P b hb)).equivalent
      d'.matrixAdjointData (degreeZeroPoincareComplex d'.matrixAdjointData Q b' hb') := by
  refine ⟨HomotopyEquiv.ofIso (mapZeroDegreeChainIso F e),?_⟩
  change structureHomotopic d'.matrixAdjointData
    (pushSymmetricStructure d'.matrixAdjointData (mapZeroDegreeChainIso F e).hom
      (mapSymmetricStructure F d d' h (degreeZeroSymmetricStructure d.matrixAdjointData P b.hom hb)))
    (degreeZeroSymmetricStructure d'.matrixAdjointData Q b'.hom hb')
  have hh : pushSymmetricStructure d'.matrixAdjointData (mapZeroDegreeChainIso F e).hom
      (mapSymmetricStructure F d d' h (degreeZeroSymmetricStructure d.matrixAdjointData P b.hom hb)) =
        degreeZeroSymmetricStructure d'.matrixAdjointData Q b'.hom hb' := by
    refine Novikov.AdditiveAdjoint.symmetricStructure_eq (d := d'.matrixAdjointData) ?_ ?_
    · exact mapDegreeZeroPairing_push F d d' h e b.hom b'.hom he
    · funext s
      change pushPairing d'.matrixAdjointData (mapZeroDegreeChainIso F e).hom _
        (mapGradedPairing F d d' h (zeroDegreeChain P) _ 0) = 0
      rw [map_zero,map_zero]
  rw [hh]
  exact structureHomotopic_refl d'.matrixAdjointData _

end DegreeZeroNaturality

end Novikov
