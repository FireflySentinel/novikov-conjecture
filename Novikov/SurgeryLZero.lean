module

public import Novikov.SurgeryCylinder
public import Novikov.SurgeryLefschetzEquivalence
public import Novikov.SurgeryNondegenerate
public import Novikov.LZeroMatrix
public import Novikov.SymmetricStrictification

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem projectiveSurgeryPairChain_bounded (p : SymmetricPoincareComplex d 0) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (p.chain.X i)) :
    boundedProjectiveChain (projectiveSurgeryPairChain d p.chain ht hb (p.structureData.chainMap d)) := by
  obtain ⟨a,b,h⟩ := p.bounded
  refine ⟨min a (1-t),t,?_⟩
  intro i hi
  rcases hi with hi | hi
  · apply HomologicalComplex.homotopyCofiber.isZero_X
      (projectiveDualChainMap d 0 (chainTopProjection p.chain t hb) ≫ p.structureData.chainMap d) i
    · exact h i (.inl (lt_of_lt_of_le hi (min_le_left _ _)))
    · intro j hij
      have hh : j+1=i := hij
      have h' := lt_of_lt_of_le hi (min_le_right a (1-t))
      exact projectiveTopDual_isZero d p.chain t (show j ≠ -t by omega)
  · exact projectiveSurgeryPairMap_isZeroAbove d p.chain ht hb (p.structureData.chainMap d) hi

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryPoincarePair (p : SymmetricPoincareComplex d 0) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading) :
    SymmetricPoincarePair d 1 := by
  let X := p.chain
  let ψ := p.structureData
  let Y := projectiveSurgeryChain d X ht hb (ψ.chainMap d)
  let s := projectiveSurgeryRelativeStructure d X ht hb ψ hs
  let α := projectiveSurgeryRelativeEquiv d p ht hb hs
  have hs' : gradedTranspose d (binaryChain X Y) 0 s.boundaryStructure.leading = s.boundaryStructure.leading :=
    projectiveSurgeryBoundaryPairing_symm d X ht hb ψ hs
  have ht' : gradedTranspose d _ 1 s.leading=s.leading := symmetrizePairing_symmetric d _
  let e := relativeLefschetzBoundaryEquiv d s hs' ht' α rfl
  exact {
    boundaryChain := binaryChain X Y
    chain := projectiveSurgeryPairChain d X ht hb (ψ.chainMap d)
    boundaryBounded := binaryProjectiveChain_bounded p.bounded
      (projectiveSurgeryChain_bounded d X ht hb (ψ.chainMap d) p.bounded)
    bounded := projectiveSurgeryPairChain_bounded d p ht hb
    inclusion := projectiveSurgeryBoundaryMap d X ht hb ψ
    relativeStructure := s
    boundaryInverse := e.inv
    boundaryFormInv := e.homotopyHomInvId
    boundaryInvForm := e.homotopyInvHomId
    relativeForm := α.hom
    relativeFormula _ := rfl
    relativeInverse := α.inv
    relativeFormInv := α.homotopyHomInvId
    relativeInvForm := α.homotopyInvHomId }

theorem projectiveSurgeryStructure_transpose (p : SymmetricPoincareComplex d 0) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading) :
    gradedTranspose d _ 0 (projectiveSurgeryStructure d p.chain ht hb p.structureData hs).leading =
      (projectiveSurgeryStructure d p.chain ht hb p.structureData hs).leading :=
  projectiveSurgeryPairing_symmetric d p.chain ht hb p.structureData hs

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryPoincarePair_boundary_structure (p : SymmetricPoincareComplex d 0) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) :
    (projectiveSurgeryPoincarePair d p ht hb hs).relativeStructure.boundaryStructure =
      zeroOrthogonalStructure d p.structureData
        (strictNegativeStructure d (projectiveSurgeryStructure d p.chain ht hb p.structureData hs)
          (projectiveSurgeryStructure_transpose d p ht hb hs)) := by
  apply symmetricStructure_eq_of_components d
  · change projectiveSurgeryBoundaryPairing d p.chain ht hb p.structureData = _
    unfold projectiveSurgeryBoundaryPairing zeroOrthogonalStructure
    change _ = pushPairing d (binaryChainInl _ _) 0 p.structureData.leading +
      pushPairing d (binaryChainInr _ _) 0 (-projectiveSurgeryPairing d p.chain ht hb p.structureData)
    rw [map_neg,sub_eq_add_neg]
  · intro j
    exact (zeroOrthogonalStructure_higher d _ _ hz (fun _ => rfl) j).symm

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryPoincareComplex (p : SymmetricPoincareComplex d 0) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) : SymmetricPoincareComplex d 0 := by
  let ψ := p.structureData
  let Y := projectiveSurgeryChain d p.chain ht hb (ψ.chainMap d)
  let q := projectiveSurgeryStructure d p.chain ht hb ψ hs
  let r := strictNegativeStructure d q (projectiveSurgeryStructure_transpose d p ht hb hs)
  let b := (projectiveSurgeryPoincarePair d p ht hb hs).boundary d
  let e : HomotopyEquiv (projectiveDualChain d 0 (binaryChain p.chain Y)) (binaryChain p.chain Y) :=
    ⟨b.structureData.chainMap d,b.homotopyInverse,b.formInv,b.invForm⟩
  have he : e.hom = (zeroOrthogonalStructure d ψ r).chainMap d :=
    congrArg (fun z : SymmetricStructure d (binaryChain p.chain Y) 0 => z.chainMap d)
      (projectiveSurgeryPoincarePair_boundary_structure d p ht hb hs hz)
  let e' := zeroOrthogonalStructure_rightEquiv d ψ r e he
  let f := negChainHomotopyEquiv e'
  have hf : f.hom = q.chainMap d := by
    change -r.chainMap d = _
    rw [strictNegativeStructure_chainMap,neg_neg]
  let g := f.copy (Homotopy.ofEq hf)
  exact {
    chain := Y
    bounded := projectiveSurgeryChain_bounded d p.chain ht hb (ψ.chainMap d) p.bounded
    structureData := q
    homotopyInverse := g.inv
    formInv := g.homotopyHomInvId
    invForm := g.homotopyInvHomId }

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryPoincareComplex_class (p : SymmetricPoincareComplex d 0) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) :
    symmetricLClass d p = symmetricLClass d (projectiveSurgeryPoincareComplex d p ht hb hs hz) := by
  let q := projectiveSurgeryPoincareComplex d p ht hb hs hz
  let ht' := projectiveSurgeryStructure_transpose d p ht hb hs
  let r := strictNegativeComplex d q ht'
  let b := projectiveSurgeryPoincarePair d p ht hb hs
  have hsum := zeroOrthogonalStructure_orthogonalSum d p r (b.boundary d)
    ⟨rfl,projectiveSurgeryPoincarePair_boundary_structure d p ht hb hs hz⟩
  have hc := symmetricLClass_poincarePair_zero d b
  rw [symmetricLClass_sum d _ _ _ hsum,strictNegativeComplex_class d q ht' (fun _ => rfl),
    ← sub_eq_add_neg] at hc
  exact sub_eq_zero.mp hc

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgery_nonpositive (p : SymmetricPoincareComplex d 0)
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) :
    ∃ q : SymmetricPoincareComplex d 0, (∀ i > 0, IsZero (q.chain.X i)) ∧
      symmetricLClass d p = symmetricLClass d q := by
  suffices h : ∀ (N : ℕ) (p : SymmetricPoincareComplex d 0),
      (∀ i, (N : ℤ) < i → IsZero (p.chain.X i)) →
      gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading →
      (∀ s, p.structureData.higher s=0) →
      ∃ q : SymmetricPoincareComplex d 0, (∀ i > 0, IsZero (q.chain.X i)) ∧
        symmetricLClass d p = symmetricLClass d q by
    obtain ⟨a,b,hb⟩ := p.bounded
    exact h b.toNat p (fun i hi => hb i (.inr (by omega))) hs hz
  intro N
  induction N with
  | zero =>
    intro p hb hs hz
    exact ⟨p,hb,rfl⟩
  | succ N ih =>
    intro p hb hs hz
    have ht : (0 : ℤ) < ((N+1 : ℕ) : ℤ) := by omega
    let q := projectiveSurgeryPoincareComplex d p ht hb hs hz
    have hq : ∀ i, (N : ℤ) < i → IsZero (q.chain.X i) := by
      intro i hi
      exact projectiveSurgeryChain_top_isZero d p.chain ht hb (p.structureData.chainMap d) (by omega)
    obtain ⟨r,hr,he⟩ := ih q hq (projectiveSurgeryStructure_transpose d p ht hb hs) (fun _ => rfl)
    exact ⟨r,hr,(projectiveSurgeryPoincareComplex_class d p ht hb hs hz).trans he⟩

end Novikov.AdditiveAdjoint

namespace Novikov

variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R]

local instance complexSingleObjLinear : CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : R) (f : R)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : R) (f : R)

theorem wittToSymmetricL_surjective : Function.Surjective (wittToSymmetricL (R := R)) := by
  let d := (singleObjAdjointData R).matrixAdjointData
  apply wittToSymmetricL_surjective_of_generators
  intro p
  obtain ⟨r,hz,hs,hpr⟩ := (singleObjAdjointData R).complexProjectiveStrictification p
  obtain ⟨q,hq,hrq⟩ := d.projectiveSurgery_nonpositive r hs hz
  obtain ⟨x,hx⟩ := wittToSymmetricL_represents_nonpositive q hq
  exact ⟨x,hx.trans (hpr.trans hrq).symm⟩

end Novikov
