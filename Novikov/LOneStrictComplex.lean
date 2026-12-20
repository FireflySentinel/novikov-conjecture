module

public import Novikov.LZeroStrictComplex
public import Novikov.SurgeryOddCylinder
public import Novikov.WittLComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

structure StrictOddComplex where
  complex : SymmetricPoincareComplex d 1
  transpose : gradedTranspose d complex.chain 1 complex.structureData.leading=complex.structureData.leading
  higher_zero : ∀ j, complex.structureData.higher j=0

namespace StrictOddComplex

def dual (p : StrictOddComplex d) : StrictOddComplex d where
  complex := strictNegativeComplex d p.complex p.transpose
  transpose := by
    change gradedTranspose d p.complex.chain 1 (-p.complex.structureData.leading) = -p.complex.structureData.leading
    rw [map_neg,p.transpose]
  higher_zero _ := rfl

def zero : StrictOddComplex d := by
  let P : Karoubi C := 0
  let X := zeroDegreeChain P
  have hX (i : ℤ) : IsZero (X.X i) := by
    by_cases h : i=0
    · subst i
      exact isZero_zero _
    · exact zeroDegreeChain_isZero _ h
  have hD : 𝟙 (projectiveDualChain d 1 X)=0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (projectiveDualObj_isZero d (hX (1-i))).eq_of_tgt _ _
  have hI : 𝟙 X=0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (hX i).eq_of_tgt _ _
  let s := symmetricPairingStructure d (0 : GradedPairing d X 1) (map_zero _) (map_zero _)
  let p : SymmetricPoincareComplex d 1 := {
    chain := X
    bounded := ⟨0,0,fun i hi => hX i⟩
    structureData := s
    homotopyInverse := 0
    formInv := Homotopy.ofEq (by rw [comp_zero,hD])
    invForm := Homotopy.ofEq (by rw [zero_comp,hI]) }
  refine ⟨p,?_,fun _ => rfl⟩
  exact map_zero _

omit [HasFiniteBiproducts C] in
theorem zero_chain_isZero (i : ℤ) : IsZero ((zero d).complex.chain.X i) := by
  change IsZero ((zeroDegreeChain (0 : Karoubi C)).X i)
  by_cases h : i=0
  · subst i
    exact isZero_zero _
  · exact zeroDegreeChain_isZero _ h

set_option backward.isDefEq.respectTransparency false in
def sum (p q : StrictOddComplex d) : StrictOddComplex d := by
  let s := p.complex
  let t := q.complex
  let e : HomotopyEquiv (projectiveDualChain d 1 s.chain) s.chain :=
    ⟨s.structureData.chainMap d,s.homotopyInverse,s.formInv,s.invForm⟩
  let f : HomotopyEquiv (projectiveDualChain d 1 t.chain) t.chain :=
    ⟨t.structureData.chainMap d,t.homotopyInverse,t.formInv,t.invForm⟩
  let u := orthogonalSymmetricStructure_equiv d s.structureData t.structureData e f rfl rfl
  let r : SymmetricPoincareComplex d 1 := {
    chain := binaryChain s.chain t.chain
    bounded := binaryProjectiveChain_bounded s.bounded t.bounded
    structureData := orthogonalSymmetricStructure d s.structureData t.structureData
    homotopyInverse := u.inv
    formInv := u.homotopyHomInvId
    invForm := u.homotopyInvHomId }
  refine ⟨r,?_,orthogonalSymmetricStructure_higher d _ _ p.higher_zero q.higher_zero⟩
  change gradedTranspose d _ 1 (pushPairing d (binaryChainInl _ _) 1 s.structureData.leading +
    pushPairing d (binaryChainInr _ _) 1 t.structureData.leading) = _
  rw [map_add,pushPairing_transpose,pushPairing_transpose,p.transpose,q.transpose]
  rfl

omit [HasZeroObject (Karoubi C)] in
theorem sum_orthogonal (p q : StrictOddComplex d) :
    p.complex.orthogonalSum d q.complex (sum d p q).complex :=
  orthogonalSymmetricStructure_orthogonalSum d p.complex q.complex (sum d p q).complex ⟨rfl,rfl⟩

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem sum_comm_equivalent (p q : StrictOddComplex d) :
    (sum d p q).complex.equivalent d (sum d q p).complex := by
  let X := p.complex.chain
  let Y := q.complex.chain
  let e := binaryChainSwap X Y
  refine ⟨HomotopyEquiv.ofIso e,?_⟩
  change structureHomotopic d (pushSymmetricStructure d e.hom
    (orthogonalSymmetricStructure d p.complex.structureData q.complex.structureData))
      (orthogonalSymmetricStructure d q.complex.structureData p.complex.structureData)
  have h₁ : binaryChainInl X Y≫e.hom=binaryChainInr Y X := binaryChainInl_desc _ _
  have h₂ : binaryChainInr X Y≫e.hom=binaryChainInl Y X := binaryChainInr_desc _ _
  unfold orthogonalSymmetricStructure
  rw [pushSymmetricStructure_add,← pushSymmetricStructure_comp,← pushSymmetricStructure_comp,h₁,h₂,
    addSymmetricStructures_comm]
  exact structureHomotopic_refl d _

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem sum_assoc_equivalent (p q r : StrictOddComplex d) :
    (sum d (sum d p q) r).complex.equivalent d (sum d p (sum d q r)).complex := by
  let X := p.complex.chain
  let Y := q.complex.chain
  let Z := r.complex.chain
  let e := binaryChainAssoc X Y Z
  refine ⟨HomotopyEquiv.ofIso e,?_⟩
  change structureHomotopic d (pushSymmetricStructure d e.hom
    (orthogonalSymmetricStructure d (orthogonalSymmetricStructure d p.complex.structureData q.complex.structureData)
      r.complex.structureData))
    (orthogonalSymmetricStructure d p.complex.structureData
      (orthogonalSymmetricStructure d q.complex.structureData r.complex.structureData))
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
  unfold orthogonalSymmetricStructure
  simp only [pushSymmetricStructure_add,← pushSymmetricStructure_comp,Category.assoc,h₁,h₂,h₃,
    addSymmetricStructures_assoc]
  exact structureHomotopic_refl d _

set_option backward.isDefEq.respectTransparency false in
theorem sum_zero_equivalent (p : StrictOddComplex d) : (sum d p (zero d)).complex.equivalent d p.complex := by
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
    (orthogonalSymmetricStructure d p.complex.structureData (zero d).complex.structureData)) p.complex.structureData
  have hS : pushSymmetricStructure d (binaryChainFst X Z)
      (orthogonalSymmetricStructure d p.complex.structureData (zero d).complex.structureData) = p.complex.structureData := by
    unfold orthogonalSymmetricStructure
    rw [pushSymmetricStructure_add,← pushSymmetricStructure_comp,← pushSymmetricStructure_comp,
      binaryChainInl_fst,binaryChainInr_fst,pushSymmetricStructure_id]
    apply symmetricStructure_eq_of_components d
    · change p.complex.structureData.leading + pushPairing d (0 : Z ⟶ X) 1 (zero d).complex.structureData.leading = _
      have h : pushPairing d (0 : Z ⟶ X) 1 (zero d).complex.structureData.leading=0 := by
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
def strictify (H : ProjectiveHomUniqueHalf (C := C)) (p : SymmetricPoincareComplex d 1) : StrictOddComplex d :=
    ⟨strictifyPoincareComplex d H p,strictifyPoincareComplex_transpose d H p,strictifyPoincareComplex_higher d H p⟩

omit [HasZeroObject (Karoubi C)] in
theorem strictify_class (H : ProjectiveHomUniqueHalf (C := C)) (p : SymmetricPoincareComplex d 1) :
    symmetricLClass d (strictify d H p).complex = symmetricLClass d p := (strictifyPoincareComplex_class d H p).symm

end StrictOddComplex

end Novikov.AdditiveAdjoint
