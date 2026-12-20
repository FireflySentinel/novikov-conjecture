module

public import Novikov.SurgeryOddCylinder
public import Novikov.SurgeryOddLefschetzEquivalence
public import Novikov.SurgeryOddNondegenerate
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

theorem surgeryOddFullCone_bounded (p : SymmetricPoincareComplex d 1) {t : ℤ}
    (ht : 2 < 2*t) (hb : ∀ i, t < i → IsZero (p.chain.X i)) :
    boundedProjectiveChain (surgeryFullCone d p.chain hb (p.structureData.chainMap d)) := by
  obtain ⟨a,b,h⟩ := p.bounded
  refine ⟨min a (2-t),t,?_⟩
  intro i hi
  rcases hi with hi | hi
  · apply HomologicalComplex.homotopyCofiber.isZero_X
      (projectiveDualChainMap d 1 (chainTopProjection p.chain t hb) ≫ p.structureData.chainMap d) i
    · exact h i (.inl (lt_of_lt_of_le hi (min_le_left _ _)))
    · intro j hij
      have hh : j+1=i := hij
      have h' := lt_of_lt_of_le hi (min_le_right a (2-t))
      exact projectiveTopDualDegree_isZero d p.chain 1 t (show j ≠ 1-t by omega)
  · exact surgeryFullCone_isZeroAbove d p.chain ht hb (p.structureData.chainMap d) hi

set_option backward.isDefEq.respectTransparency false in
def surgeryOddPoincarePair (p : SymmetricPoincareComplex d 1) {t : ℤ}
    (ht : 2 < 2*t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading) :
    SymmetricPoincarePair d 2 := by
  let X := p.chain
  let ψ := p.structureData
  let Y := surgeryTruncatedCone d X ht hb (ψ.chainMap d)
  let s := surgeryOddRelativeStructure d X ht hb ψ hs
  let α := surgeryOddRelativeEquiv d p ht hb hs
  have hs' : gradedTranspose d (binaryChain X Y) 1 s.boundaryStructure.leading = s.boundaryStructure.leading :=
    surgeryOddBoundaryPairing_symm d X ht hb ψ hs
  have ht' : gradedTranspose d _ 2 s.leading=s.leading := symmetrizePairing_symmetric d _
  let e := oddRelativeLefschetzBoundaryEquiv d s hs' ht' α rfl
  exact {
    boundaryChain := binaryChain X Y
    chain := surgeryFullCone d X hb (ψ.chainMap d)
    boundaryBounded := binaryProjectiveChain_bounded p.bounded
      (surgeryTruncatedCone_bounded d X ht hb (ψ.chainMap d) p.bounded)
    bounded := surgeryOddFullCone_bounded d p ht hb
    inclusion := surgeryOddBoundaryMap d X ht hb ψ
    relativeStructure := s
    boundaryInverse := e.inv
    boundaryFormInv := e.homotopyHomInvId
    boundaryInvForm := e.homotopyInvHomId
    relativeForm := α.hom
    relativeFormula _ := rfl
    relativeInverse := α.inv
    relativeFormInv := α.homotopyHomInvId
    relativeInvForm := α.homotopyInvHomId }

theorem surgeryOddStructure_transpose (p : SymmetricPoincareComplex d 1) {t : ℤ}
    (ht : 2 < 2*t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading) :
    gradedTranspose d _ 1 (surgeryOddStructure d p.chain ht hb p.structureData hs).leading =
      (surgeryOddStructure d p.chain ht hb p.structureData hs).leading :=
  surgeryOddPairing_symmetric d p.chain ht hb p.structureData hs

set_option backward.isDefEq.respectTransparency false in
theorem surgeryOddPoincarePair_boundary_structure (p : SymmetricPoincareComplex d 1) {t : ℤ}
    (ht : 2 < 2*t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) :
    (surgeryOddPoincarePair d p ht hb hs).relativeStructure.boundaryStructure =
      orthogonalSymmetricStructure d p.structureData
        (strictNegativeStructure d (surgeryOddStructure d p.chain ht hb p.structureData hs)
          (surgeryOddStructure_transpose d p ht hb hs)) := by
  apply symmetricStructure_eq_of_components d
  · change surgeryOddBoundaryPairing d p.chain ht hb p.structureData = _
    unfold surgeryOddBoundaryPairing orthogonalSymmetricStructure
    change _ = pushPairing d (binaryChainInl _ _) 1 p.structureData.leading +
      pushPairing d (binaryChainInr _ _) 1 (-surgeryOddPairing d p.chain ht hb p.structureData)
    rw [map_neg,sub_eq_add_neg]
  · intro j
    exact (orthogonalSymmetricStructure_higher d _ _ hz (fun _ => rfl) j).symm

set_option backward.isDefEq.respectTransparency false in
def surgeryOddPoincareComplex (p : SymmetricPoincareComplex d 1) {t : ℤ}
    (ht : 2 < 2*t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) : SymmetricPoincareComplex d 1 := by
  let ψ := p.structureData
  let Y := surgeryTruncatedCone d p.chain ht hb (ψ.chainMap d)
  let q := surgeryOddStructure d p.chain ht hb ψ hs
  let r := strictNegativeStructure d q (surgeryOddStructure_transpose d p ht hb hs)
  let b := (surgeryOddPoincarePair d p ht hb hs).boundary d
  let e : HomotopyEquiv (projectiveDualChain d 1 (binaryChain p.chain Y)) (binaryChain p.chain Y) :=
    ⟨b.structureData.chainMap d,b.homotopyInverse,b.formInv,b.invForm⟩
  have he : e.hom = (orthogonalSymmetricStructure d ψ r).chainMap d :=
    congrArg (fun z : SymmetricStructure d (binaryChain p.chain Y) 1 => z.chainMap d)
      (surgeryOddPoincarePair_boundary_structure d p ht hb hs hz)
  let e' := orthogonalSymmetricStructure_rightEquiv d ψ r e he
  let f := negChainHomotopyEquiv e'
  have hf : f.hom = q.chainMap d := by
    change -r.chainMap d = _
    rw [strictNegativeStructure_chainMap,neg_neg]
  let g := f.copy (Homotopy.ofEq hf)
  exact {
    chain := Y
    bounded := surgeryTruncatedCone_bounded d p.chain ht hb (ψ.chainMap d) p.bounded
    structureData := q
    homotopyInverse := g.inv
    formInv := g.homotopyHomInvId
    invForm := g.homotopyInvHomId }

set_option backward.isDefEq.respectTransparency false in
theorem surgeryOddPoincareComplex_class (p : SymmetricPoincareComplex d 1) {t : ℤ}
    (ht : 2 < 2*t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) :
    symmetricLClass d p = symmetricLClass d (surgeryOddPoincareComplex d p ht hb hs hz) := by
  let q := surgeryOddPoincareComplex d p ht hb hs hz
  let ht' := surgeryOddStructure_transpose d p ht hb hs
  let r := strictNegativeComplex d q ht'
  let b := surgeryOddPoincarePair d p ht hb hs
  have hsum := orthogonalSymmetricStructure_orthogonalSum d p r (b.boundary d)
    ⟨rfl,surgeryOddPoincarePair_boundary_structure d p ht hb hs hz⟩
  have hc := symmetricLClass_oddPoincarePair_zero d b
  rw [symmetricLClass_sum d _ _ _ hsum,strictOddNegativeComplex_class d q ht' (fun _ => rfl),
    ← sub_eq_add_neg] at hc
  exact sub_eq_zero.mp hc

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgery_odd_nonpositiveAboveOne (p : SymmetricPoincareComplex d 1)
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ s, p.structureData.higher s=0) :
    ∃ q : SymmetricPoincareComplex d 1, (∀ i > 1, IsZero (q.chain.X i)) ∧
      gradedTranspose d q.chain 1 q.structureData.leading=q.structureData.leading ∧
      (∀ s, q.structureData.higher s=0) ∧ symmetricLClass d p = symmetricLClass d q := by
  suffices h : ∀ (N : ℕ) (p : SymmetricPoincareComplex d 1),
      (∀ i, ((N : ℤ)+1) < i → IsZero (p.chain.X i)) →
      gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading →
      (∀ s, p.structureData.higher s=0) →
      ∃ q : SymmetricPoincareComplex d 1, (∀ i > 1, IsZero (q.chain.X i)) ∧
        gradedTranspose d q.chain 1 q.structureData.leading=q.structureData.leading ∧
        (∀ s, q.structureData.higher s=0) ∧ symmetricLClass d p = symmetricLClass d q by
    obtain ⟨a,b,hb⟩ := p.bounded
    exact h b.toNat p (fun i hi => hb i (.inr (by omega))) hs hz
  intro N
  induction N with
  | zero =>
    intro p hb hs hz
    exact ⟨p,hb,hs,hz,rfl⟩
  | succ N ih =>
    intro p hb hs hz
    let t := ((N+1 : ℕ) : ℤ)+1
    have ht : (2 : ℤ) < 2*t := by dsimp [t]; omega
    let q := surgeryOddPoincareComplex d p ht hb hs hz
    have hq : ∀ i, ((N : ℤ)+1) < i → IsZero (q.chain.X i) := by
      intro i hi
      exact surgeryTruncatedCone_isZero d p.chain (n := 1) (t := t) ht hb
        (p.structureData.chainMap d) (by dsimp [t]; omega)
    obtain ⟨r,hr,hrsym,hrhigher,he⟩ := ih q hq (surgeryOddStructure_transpose d p ht hb hs) (fun _ => rfl)
    exact ⟨r,hr,hrsym,hrhigher,(surgeryOddPoincareComplex_class d p ht hb hs hz).trans he⟩

end Novikov.AdditiveAdjoint
