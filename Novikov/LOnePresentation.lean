module

public import Novikov.LOneStable

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.StrictOddComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)
variable (H : ProjectiveHomUniqueHalf (C := C))

omit [HasZeroObject (Karoubi C)] in
def orthogonalSumComplex (p q : SymmetricPoincareComplex d 1) : SymmetricPoincareComplex d 1 := by
  let e : HomotopyEquiv (projectiveDualChain d 1 p.chain) p.chain :=
    ⟨p.structureData.chainMap d,p.homotopyInverse,p.formInv,p.invForm⟩
  let f : HomotopyEquiv (projectiveDualChain d 1 q.chain) q.chain :=
    ⟨q.structureData.chainMap d,q.homotopyInverse,q.formInv,q.invForm⟩
  let u := orthogonalSymmetricStructure_equiv d p.structureData q.structureData e f rfl rfl
  exact ⟨binaryChain p.chain q.chain,binaryProjectiveChain_bounded p.bounded q.bounded,
    orthogonalSymmetricStructure d p.structureData q.structureData,u.inv,u.homotopyHomInvId,u.homotopyInvHomId⟩

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem orthogonalSumComplex_equivalent {p q r : SymmetricPoincareComplex d 1} (h : p.orthogonalSum d q r) :
    (orthogonalSumComplex d p q).equivalent d r := by
  obtain ⟨i,j,π,ρ,hi,hj,hij,hji,ht,hs⟩ := h
  let X := p.chain
  let Y := q.chain
  let e : binaryChain X Y ≅ r.chain := {
    hom := binaryChainDesc i j
    inv := π≫binaryChainInl X Y + ρ≫binaryChainInr X Y
    hom_inv_id := by
      apply binaryChain_hom_ext
      · rw [binaryChainInl_desc_reassoc,comp_add,← Category.assoc i π,← Category.assoc i ρ,
          hi,hij,Category.id_comp,zero_comp,add_zero,Category.comp_id]
      · rw [binaryChainInr_desc_reassoc,comp_add,← Category.assoc j π,← Category.assoc j ρ,
          hji,hj,zero_comp,Category.id_comp,zero_add,Category.comp_id]
    inv_hom_id := by
      rw [add_comp,Category.assoc,Category.assoc,binaryChainInl_desc,binaryChainInr_desc,ht] }
  refine ⟨HomotopyEquiv.ofIso e,?_⟩
  change structureHomotopic d (pushSymmetricStructure d (binaryChainDesc i j)
    (orthogonalSymmetricStructure d p.structureData q.structureData)) r.structureData
  unfold orthogonalSymmetricStructure
  rw [pushSymmetricStructure_add,← pushSymmetricStructure_comp,← pushSymmetricStructure_comp,
    binaryChainInl_desc,binaryChainInr_desc]
  exact hs

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem strictify_orthogonalSum (p q : SymmetricPoincareComplex d 1) :
    LeadingEquivalent d (sum d (strictify d H p) (strictify d H q)) (strictify d H (orthogonalSumComplex d p q)) := by
  let X := p.chain
  let Y := q.chain
  let Z := binaryChain X Y
  let i := binaryChainInl X Y
  let j := binaryChainInr X Y
  let a := p.structureData.leading
  let b := q.structureData.leading
  refine ⟨HomotopyEquiv.refl Z,0,?_⟩
  change pairingBoundary d Z 2 0 = halfPairing d H Z 1
    (pushPairing d i 1 a+pushPairing d j 1 b+gradedTranspose d Z 1 (pushPairing d i 1 a+pushPairing d j 1 b)) -
      pushPairing d (𝟙 Z) 1 (pushPairing d i 1 (halfPairing d H X 1 (a+gradedTranspose d X 1 a)) +
        pushPairing d j 1 (halfPairing d H Y 1 (b+gradedTranspose d Y 1 b)))
  rw [map_zero,pushPairing_id,StrictZeroComplex.pushPairing_half,StrictZeroComplex.pushPairing_half,← map_add,map_add (gradedTranspose d Z 1),
    pushPairing_transpose,pushPairing_transpose,map_add (pushPairing d i 1),map_add (pushPairing d j 1)]
  change (0 : GradedPairing d Z 1)=_
  apply (sub_eq_zero.mpr _).symm
  apply congrArg (halfPairing d H Z 1)
  abel

omit [HasZeroObject (Karoubi C)] in
theorem strictify_orthogonalSum_equivalent {p q r : SymmetricPoincareComplex d 1} (h : p.orthogonalSum d q r) :
    LeadingEquivalent d (sum d (strictify d H p) (strictify d H q)) (strictify d H r) :=
  LeadingEquivalent.trans d (strictify_orthogonalSum d H p q)
    (strictify_leadingEquivalent_of_equivalent d H (orthogonalSumComplex_equivalent d h))

omit [HasZeroObject (Karoubi C)] in
theorem strictify_geometricallyZero {p : SymmetricPoincareComplex d 1} (h : nullCobordant d (n := 2) p) :
    GeometricallyZero d (strictify d H p) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ,_,_⟩ := strictBoundary_pair d H P
  exact ⟨Q,hQ.trans (congrArg (strictifyPoincareComplex d H) hP)⟩

def geometricPresentationAux : FreeAbelianGroup (SymmetricPoincareComplex d 1) →+ StableLOne d H :=
  FreeAbelianGroup.lift (fun p => geometricClass d H (strictify d H p))

theorem geometricPresentationAux_relations : symmetricLRelations d 1 ≤ (geometricPresentationAux d H).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change SymmetricLRelation d 1 x at hx
  change geometricPresentationAux d H x=0
  cases hx with
  | equivalence p q he =>
    simp only [map_sub,geometricPresentationAux,FreeAbelianGroup.lift_apply_of]
    exact sub_eq_zero.mpr (geometricClass_eq_ofLeading d H (strictify_leadingEquivalent_of_equivalent d H he))
  | sum p q r hr =>
    simp only [map_sub,geometricPresentationAux,FreeAbelianGroup.lift_apply_of]
    change geometricClass d H (strictify d H r)-geometricClass d H (strictify d H p)-
      geometricClass d H (strictify d H q)=0
    rw [sub_sub,← geometricClass_sum]
    exact sub_eq_zero.mpr (geometricClass_eq_ofLeading d H (LeadingEquivalent.symm d (strictify_orthogonalSum_equivalent d H hr)))
  | boundary p hp =>
    simp only [geometricPresentationAux,FreeAbelianGroup.lift_apply_of]
    have h : nullCobordant d (n:=2) p := hp
    exact geometricClass_zero d H _ (strictify_geometricallyZero d H h)

def geometricPresentation : ProjectiveSymmetricL d 1 →+ StableLOne d H :=
  QuotientAddGroup.lift _ (geometricPresentationAux d H) (geometricPresentationAux_relations d H)

theorem geometricPresentation_class (p : SymmetricPoincareComplex d 1) :
    geometricPresentation d H (symmetricLClass d p)=geometricClass d H (strictify d H p) :=
  FreeAbelianGroup.lift_apply_of _ _

theorem exists_stableNullCobordism {p : SymmetricPoincareComplex d 1} (h : symmetricLClass d p=0) :
    ∃ a : StrictOddComplex d, GeometricallyZero d a ∧ GeometricallyZero d (sum d (strictify d H p) a) := by
  have hc := congrArg (geometricPresentation d H) h
  rw [geometricPresentation_class,map_zero] at hc
  have hs : StableEquivalent d (strictify d H p) (zero d) := Quotient.exact hc
  obtain ⟨a,b,ha,hb,he⟩ := hs
  refine ⟨a,ha,GeometricallyZero.leadingEquivalent d H ?_ (LeadingEquivalent.symm d he)⟩
  exact GeometricallyZero.leadingEquivalent d H hb (LeadingEquivalent.symm d
    (LeadingEquivalent.trans d (leadingSumComm d (zero d) b) (leadingSumZero d b)))

end Novikov.AdditiveAdjoint.StrictOddComplex
