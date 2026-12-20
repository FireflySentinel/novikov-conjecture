module

public import Novikov.SurgeryCylinder
public import Novikov.WittLComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
theorem pushSymmetricStructure_comp {X Y Z : ProjectiveChain (C := C)} {n : ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (s : SymmetricStructure d X n) :
    pushSymmetricStructure d (f≫g) s = pushSymmetricStructure d g (pushSymmetricStructure d f s) := by
  apply symmetricStructure_eq_of_components d
  · exact pushPairing_comp d f g n s.leading
  · intro j
    exact pushPairing_comp d f g _ (s.higher j)

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
theorem pushSymmetricStructure_add {X Y : ProjectiveChain (C := C)} {n : ℤ}
    (f : X ⟶ Y) (p q : SymmetricStructure d X n) :
    pushSymmetricStructure d f (addSymmetricStructures d p q) =
      addSymmetricStructures d (pushSymmetricStructure d f p) (pushSymmetricStructure d f q) := by
  apply symmetricStructure_eq_of_components d
  · exact map_add (pushPairing d f n) p.leading q.leading
  · intro j
    exact map_add (pushPairing d f _) (p.higher j) (q.higher j)

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
theorem addSymmetricStructures_comm {X : ProjectiveChain (C := C)} {n : ℤ} (p q : SymmetricStructure d X n) :
    addSymmetricStructures d p q = addSymmetricStructures d q p := by
  apply symmetricStructure_eq_of_components d
  · exact add_comm _ _
  · intro j
    exact add_comm _ _

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
theorem addSymmetricStructures_assoc {X : ProjectiveChain (C := C)} {n : ℤ} (p q r : SymmetricStructure d X n) :
    addSymmetricStructures d (addSymmetricStructures d p q) r =
      addSymmetricStructures d p (addSymmetricStructures d q r) := by
  apply symmetricStructure_eq_of_components d
  · exact add_assoc _ _ _
  · intro j
    exact add_assoc _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem binaryChain_hom_ext {X Y Z : ProjectiveChain (C := C)} {f g : binaryChain X Y ⟶ Z}
    (hl : binaryChainInl X Y ≫ f=binaryChainInl X Y ≫ g)
    (hr : binaryChainInr X Y ≫ f=binaryChainInr X Y ≫ g) : f=g := by
  calc
    f = (binaryChainFst X Y ≫ binaryChainInl X Y + binaryChainSnd X Y ≫ binaryChainInr X Y) ≫ f := by
      rw [binaryChain_total,Category.id_comp]
    _ = (binaryChainFst X Y ≫ binaryChainInl X Y + binaryChainSnd X Y ≫ binaryChainInr X Y) ≫ g := by
      simp only [add_comp,Category.assoc,hl,hr]
    _ = g := by rw [binaryChain_total,Category.id_comp]

omit [HasZeroObject (Karoubi C)] in
def binaryChainSwap (X Y : ProjectiveChain (C := C)) : binaryChain X Y ≅ binaryChain Y X where
  hom := binaryChainDesc (binaryChainInr Y X) (binaryChainInl Y X)
  inv := binaryChainDesc (binaryChainInr X Y) (binaryChainInl X Y)
  hom_inv_id := by
    apply binaryChain_hom_ext <;>
      simp only [← Category.assoc,binaryChainInl_desc,binaryChainInr_desc,Category.comp_id]
  inv_hom_id := by
    apply binaryChain_hom_ext <;>
      simp only [← Category.assoc,binaryChainInl_desc,binaryChainInr_desc,Category.comp_id]

section Triple

variable (X Y Z : ProjectiveChain (C := C))

omit [HasZeroObject (Karoubi C)] in
def binaryChainAssocHom : binaryChain (binaryChain X Y) Z ⟶ binaryChain X (binaryChain Y Z) :=
  binaryChainDesc (binaryChainDesc (binaryChainInl X (binaryChain Y Z))
      (binaryChainInl Y Z ≫ binaryChainInr X (binaryChain Y Z)))
    (binaryChainInr Y Z ≫ binaryChainInr X (binaryChain Y Z))

omit [HasZeroObject (Karoubi C)] in
def binaryChainAssocInv : binaryChain X (binaryChain Y Z) ⟶ binaryChain (binaryChain X Y) Z :=
  binaryChainDesc (binaryChainInl X Y ≫ binaryChainInl (binaryChain X Y) Z)
    (binaryChainDesc (binaryChainInr X Y ≫ binaryChainInl (binaryChain X Y) Z)
      (binaryChainInr (binaryChain X Y) Z))

omit [HasZeroObject (Karoubi C)] in
theorem binaryChainInl_desc_reassoc {X Y Z W : ProjectiveChain (C := C)} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    binaryChainInl X Y ≫ binaryChainDesc f g ≫ h=f≫h := by
  rw [← Category.assoc,binaryChainInl_desc]

omit [HasZeroObject (Karoubi C)] in
theorem binaryChainInr_desc_reassoc {X Y Z W : ProjectiveChain (C := C)} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    binaryChainInr X Y ≫ binaryChainDesc f g ≫ h=g≫h := by
  rw [← Category.assoc,binaryChainInr_desc]

omit [HasZeroObject (Karoubi C)] in
def binaryChainAssoc : binaryChain (binaryChain X Y) Z ≅ binaryChain X (binaryChain Y Z) where
  hom := binaryChainAssocHom X Y Z
  inv := binaryChainAssocInv X Y Z
  hom_inv_id := by
    apply binaryChain_hom_ext
    · apply binaryChain_hom_ext <;>
        simp only [binaryChainAssocHom,binaryChainAssocInv,Category.assoc,binaryChainInl_desc,
          binaryChainInr_desc,binaryChainInl_desc_reassoc,binaryChainInr_desc_reassoc,Category.comp_id]
    · simp only [binaryChainAssocHom,binaryChainAssocInv,Category.assoc,
        binaryChainInr_desc,binaryChainInr_desc_reassoc,Category.comp_id]
  inv_hom_id := by
    apply binaryChain_hom_ext
    · simp only [binaryChainAssocHom,binaryChainAssocInv,Category.assoc,
        binaryChainInl_desc,binaryChainInl_desc_reassoc,Category.comp_id]
    · apply binaryChain_hom_ext <;>
        simp only [binaryChainAssocHom,binaryChainAssocInv,Category.assoc,binaryChainInl_desc,
          binaryChainInr_desc,binaryChainInl_desc_reassoc,binaryChainInr_desc_reassoc,Category.comp_id]

end Triple

structure StrictZeroComplex where
  complex : SymmetricPoincareComplex d 0
  transpose : gradedTranspose d complex.chain 0 complex.structureData.leading=complex.structureData.leading
  higher_zero : ∀ j, complex.structureData.higher j=0

namespace StrictZeroComplex

def dual (p : StrictZeroComplex d) : StrictZeroComplex d where
  complex := strictNegativeComplex d p.complex p.transpose
  transpose := by
    change gradedTranspose d p.complex.chain 0 (-p.complex.structureData.leading) = -p.complex.structureData.leading
    rw [map_neg,p.transpose]
  higher_zero _ := rfl

def zero : StrictZeroComplex d := by
  let P : Karoubi C := 0
  have hP := isZero_zero (Karoubi C)
  let b := (projectiveDualObj_isZero d hP).iso hP
  have hb : pairingTranspose d b.hom=b.hom := hP.eq_of_tgt _ _
  let p := degreeZeroPoincareComplex d P b hb
  exact ⟨p,degreeZeroPairing_transpose d P b.hom hb,fun _ => rfl⟩

omit [HasFiniteBiproducts C] in
theorem zero_chain_isZero (i : ℤ) : IsZero ((zero d).complex.chain.X i) := by
  change IsZero ((zeroDegreeChain (0 : Karoubi C)).X i)
  by_cases h : i=0
  · subst i
    exact isZero_zero _
  · exact zeroDegreeChain_isZero _ h

set_option backward.isDefEq.respectTransparency false in
def sum (p q : StrictZeroComplex d) : StrictZeroComplex d := by
  let s := p.complex
  let t := q.complex
  let e : HomotopyEquiv (projectiveDualChain d 0 s.chain) s.chain :=
    ⟨s.structureData.chainMap d,s.homotopyInverse,s.formInv,s.invForm⟩
  let f : HomotopyEquiv (projectiveDualChain d 0 t.chain) t.chain :=
    ⟨t.structureData.chainMap d,t.homotopyInverse,t.formInv,t.invForm⟩
  let u := zeroOrthogonalStructure_equiv d s.structureData t.structureData e f rfl rfl
  let r : SymmetricPoincareComplex d 0 := {
    chain := binaryChain s.chain t.chain
    bounded := binaryProjectiveChain_bounded s.bounded t.bounded
    structureData := zeroOrthogonalStructure d s.structureData t.structureData
    homotopyInverse := u.inv
    formInv := u.homotopyHomInvId
    invForm := u.homotopyInvHomId }
  refine ⟨r,?_,zeroOrthogonalStructure_higher d _ _ p.higher_zero q.higher_zero⟩
  change gradedTranspose d _ 0 (pushPairing d (binaryChainInl _ _) 0 s.structureData.leading +
    pushPairing d (binaryChainInr _ _) 0 t.structureData.leading) = _
  rw [map_add,pushPairing_transpose,pushPairing_transpose,p.transpose,q.transpose]
  rfl

omit [HasZeroObject (Karoubi C)] in
theorem sum_orthogonal (p q : StrictZeroComplex d) :
    p.complex.orthogonalSum d q.complex (sum d p q).complex :=
  zeroOrthogonalStructure_orthogonalSum d p.complex q.complex (sum d p q).complex ⟨rfl,rfl⟩

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem sum_comm_equivalent (p q : StrictZeroComplex d) :
    (sum d p q).complex.equivalent d (sum d q p).complex := by
  let X := p.complex.chain
  let Y := q.complex.chain
  let e := binaryChainSwap X Y
  refine ⟨HomotopyEquiv.ofIso e,?_⟩
  change structureHomotopic d (pushSymmetricStructure d e.hom
    (zeroOrthogonalStructure d p.complex.structureData q.complex.structureData))
      (zeroOrthogonalStructure d q.complex.structureData p.complex.structureData)
  have h₁ : binaryChainInl X Y≫e.hom=binaryChainInr Y X := binaryChainInl_desc _ _
  have h₂ : binaryChainInr X Y≫e.hom=binaryChainInl Y X := binaryChainInr_desc _ _
  unfold zeroOrthogonalStructure
  rw [pushSymmetricStructure_add,← pushSymmetricStructure_comp,← pushSymmetricStructure_comp,h₁,h₂,
    addSymmetricStructures_comm]
  exact structureHomotopic_refl d _

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem sum_assoc_equivalent (p q r : StrictZeroComplex d) :
    (sum d (sum d p q) r).complex.equivalent d (sum d p (sum d q r)).complex := by
  let X := p.complex.chain
  let Y := q.complex.chain
  let Z := r.complex.chain
  let e := binaryChainAssoc X Y Z
  refine ⟨HomotopyEquiv.ofIso e,?_⟩
  change structureHomotopic d (pushSymmetricStructure d e.hom
    (zeroOrthogonalStructure d (zeroOrthogonalStructure d p.complex.structureData q.complex.structureData)
      r.complex.structureData))
    (zeroOrthogonalStructure d p.complex.structureData
      (zeroOrthogonalStructure d q.complex.structureData r.complex.structureData))
  have h₁ : binaryChainInl X Y ≫ binaryChainInl (binaryChain X Y) Z ≫ e.hom =
      binaryChainInl X (binaryChain Y Z) := by
    change _ ≫ _ ≫ binaryChainAssocHom X Y Z = _
    rw [binaryChainAssocHom,binaryChainInl_desc,binaryChainInl_desc]
  have h₂ : binaryChainInr X Y ≫ binaryChainInl (binaryChain X Y) Z ≫ e.hom =
      binaryChainInl Y Z ≫ binaryChainInr X (binaryChain Y Z) := by
    change _ ≫ _ ≫ binaryChainAssocHom X Y Z = _
    rw [binaryChainAssocHom,binaryChainInl_desc,binaryChainInr_desc]
  have h₃ : binaryChainInr (binaryChain X Y) Z ≫ e.hom =
      binaryChainInr Y Z ≫ binaryChainInr X (binaryChain Y Z) := binaryChainInr_desc _ _
  unfold zeroOrthogonalStructure
  simp only [pushSymmetricStructure_add,← pushSymmetricStructure_comp,Category.assoc,h₁,h₂,h₃,
    addSymmetricStructures_assoc]
  exact structureHomotopic_refl d _

set_option backward.isDefEq.respectTransparency false in
theorem sum_zero_equivalent (p : StrictZeroComplex d) : (sum d p (zero d)).complex.equivalent d p.complex := by
  let X := p.complex.chain
  let Z := (zero d).complex.chain
  have hz : binaryChainSnd X Z=0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (zero_chain_isZero d i).eq_of_tgt _ _
  let e : binaryChain X Z ≅ X := {
    hom := binaryChainFst X Z
    inv := binaryChainInl X Z
    hom_inv_id := by
      have h := binaryChain_total X Z
      rw [hz,zero_comp,add_zero] at h
      exact h
    inv_hom_id := binaryChainInl_fst X Z }
  refine ⟨HomotopyEquiv.ofIso e,?_⟩
  change structureHomotopic d (pushSymmetricStructure d (binaryChainFst X Z)
    (zeroOrthogonalStructure d p.complex.structureData (zero d).complex.structureData)) p.complex.structureData
  have hS : pushSymmetricStructure d (binaryChainFst X Z)
      (zeroOrthogonalStructure d p.complex.structureData (zero d).complex.structureData) = p.complex.structureData := by
    unfold zeroOrthogonalStructure
    rw [pushSymmetricStructure_add,← pushSymmetricStructure_comp,← pushSymmetricStructure_comp,
      binaryChainInl_fst,binaryChainInr_fst,pushSymmetricStructure_id]
    apply symmetricStructure_eq_of_components d
    · change p.complex.structureData.leading + pushPairing d (0 : Z ⟶ X) 0 (zero d).complex.structureData.leading = _
      have h : pushPairing d (0 : Z ⟶ X) 0 (zero d).complex.structureData.leading=0 := by
        funext j
        change projectiveAdjoint d (0 : Z.X j.val.1 ⟶ X.X j.val.1) ≫ _ ≫ (0 : Z.X j.val.2 ⟶ X.X j.val.2) = 0
        rw [projectiveAdjoint_zero,zero_comp]
      rw [h,add_zero]
    · intro j
      change p.complex.structureData.higher j +
        pushPairing d (0 : Z ⟶ X) _ ((zero d).complex.structureData.higher j) = p.complex.structureData.higher j
      rw [(zero d).higher_zero,map_zero,add_zero]
  rw [hS]
  exact structureHomotopic_refl d _

omit [HasZeroObject (Karoubi C)] in
def strictify (H : ProjectiveHomUniqueHalf (C := C)) (p : SymmetricPoincareComplex d 0) : StrictZeroComplex d :=
    ⟨strictifyPoincareComplex d H p,strictifyPoincareComplex_transpose d H p,strictifyPoincareComplex_higher d H p⟩

omit [HasZeroObject (Karoubi C)] in
theorem strictify_class (H : ProjectiveHomUniqueHalf (C := C)) (p : SymmetricPoincareComplex d 0) :
    symmetricLClass d (strictify d H p).complex = symmetricLClass d p := (strictifyPoincareComplex_class d H p).symm

end StrictZeroComplex

end Novikov.AdditiveAdjoint
