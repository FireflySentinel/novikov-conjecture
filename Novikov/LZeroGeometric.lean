module

public import Novikov.LZeroStrictPair
public import Novikov.LZeroStrictEquivalence
public import Novikov.LBoundarySum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint.StrictZeroComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

def GeometricallyZero (p : StrictZeroComplex d) : Prop := nullCobordant d (n := 1) p.complex

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem eq_of_complex_eq {p q : StrictZeroComplex d} (h : p.complex=q.complex) : p=q := by
  cases p
  cases q
  cases h
  rfl

theorem geometricallyZero_zero : GeometricallyZero d (zero d) := by
  let P : Karoubi C := 0
  have hP : IsZero P := isZero_zero _
  let b := (projectiveDualObj_isZero d hP).iso hP
  have hb : pairingTranspose d b.hom=b.hom := hP.eq_of_tgt _ _
  change nullCobordant d (n := 1) (degreeZeroPoincareComplex d P b hb)
  apply degreeZeroPoincareComplex_nullCobordant d (0 : P ⟶ P) b hb
    (hP.eq_of_tgt _ _) (0 : P ⟶ P) (0 : P ⟶ projectiveDualObj d P)
  · exact hP.eq_of_tgt _ _
  · exact (projectiveDualObj_isZero d hP).eq_of_tgt _ _
  · exact hP.eq_of_tgt _ _

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
theorem leadingEquivalent_of_sameStructure {p q : StrictZeroComplex d}
    (h : ∃ e : p.complex.chain=q.complex.chain, (e ▸ p.complex.structureData)=q.complex.structureData) :
    LeadingEquivalent d p q := by
  obtain ⟨e,he⟩ := h
  refine ⟨HomotopyEquiv.ofIso (eqToIso e),0,?_⟩
  cases p with | mk p hp hp₀ =>
  cases q with | mk q hq hq₀ =>
  obtain ⟨X,hX,s,ξ,h₁,h₂⟩ := p
  obtain ⟨Y,hY,t,ζ,h₃,h₄⟩ := q
  change X=Y at e
  subst Y
  change s=t at he
  subst t
  change pairingBoundary d X 1 0 = s.leading-pushPairing d (𝟙 X) 0 s.leading
  rw [map_zero,pushPairing_id]
  exact (sub_self s.leading).symm

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem GeometricallyZero.leadingEquivalent (H : ProjectiveHomUniqueHalf (C := C)) {p q : StrictZeroComplex d}
    (h : GeometricallyZero d p) (he : LeadingEquivalent d p q) : GeometricallyZero d q := by
  obtain ⟨r,hr⟩ := h
  let p' : StrictZeroComplex d := ⟨r.boundary d,hr.symm ▸ p.transpose,hr.symm ▸ p.higher_zero⟩
  have hp' : p'=p := eq_of_complex_eq d hr
  have he' : LeadingEquivalent d p' q := hp'.symm ▸ he
  obtain ⟨e,η,hη⟩ := LeadingEquivalent.symm d he'
  change HomotopyEquiv q.complex.chain r.boundaryChain at e
  change GradedPairing d r.boundaryChain 1 at η
  let b : GradedPairing d r.boundaryChain 0 := r.relativeStructure.boundaryStructure.leading
  change pairingBoundary d r.boundaryChain 1 η = b-pushPairing d e.hom 0 q.complex.structureData.leading at hη
  have hη' : pairingBoundary d r.boundaryChain 1 (-η) =
      pushPairing d e.hom 0 q.complex.structureData.leading-b := by
    rw [map_neg,hη]
    exact neg_sub _ _
  let S := relativeBoundaryTransport d H r q.complex e p'.transpose p'.higher_zero q.transpose q.higher_zero (-η) hη'
  exact ⟨S,relativeBoundaryTransport_boundary d H r q.complex e p'.transpose p'.higher_zero q.transpose q.higher_zero (-η) hη'⟩

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem GeometricallyZero.add (H : ProjectiveHomUniqueHalf (C := C)) {p q : StrictZeroComplex d}
    (hp : GeometricallyZero d p) (hq : GeometricallyZero d q) : GeometricallyZero d (sum d p q) := by
  obtain ⟨P,hP⟩ := hp
  obtain ⟨Q,hQ⟩ := hq
  let p' : StrictZeroComplex d := ⟨P.boundary d,hP.symm ▸ p.transpose,hP.symm ▸ p.higher_zero⟩
  let q' : StrictZeroComplex d := ⟨Q.boundary d,hQ.symm ▸ q.transpose,hQ.symm ▸ q.higher_zero⟩
  let P' := strictRelativePoincarePair d H P p'.transpose p'.higher_zero
  let Q' := strictRelativePoincarePair d H Q q'.transpose q'.higher_zero
  have hP' := averagedRelativeLeading_transpose d H P.relativeStructure
  have hQ' := averagedRelativeLeading_transpose d H Q.relativeStructure
  let R := strictRelativePairBinarySum d P' Q' p'.transpose q'.transpose p'.higher_zero q'.higher_zero hP' hQ'
  have hR := strictRelativePairBinarySum_boundary_structure d P' Q' p'.transpose q'.transpose
    p'.higher_zero q'.higher_zero hP' hQ'
  let r : StrictZeroComplex d := {
    complex := R.boundary d
    transpose := by
      change gradedTranspose d _ 0 R.relativeStructure.boundaryStructure.leading = _
      rw [hR]
      exact (sum d p' q').transpose
    higher_zero j := by
      change R.relativeStructure.boundaryStructure.higher j=0
      rw [hR]
      exact (sum d p' q').higher_zero j }
  have hr : GeometricallyZero d r := ⟨R,rfl⟩
  have he : LeadingEquivalent d r (sum d p' q') := leadingEquivalent_of_sameStructure d ⟨rfl,hR⟩
  have hp' : p'=p := eq_of_complex_eq d hP
  have hq' : q'=q := eq_of_complex_eq d hQ
  exact hp' ▸ hq' ▸ GeometricallyZero.leadingEquivalent d H hr he

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem GeometricallyZero.neg (H : ProjectiveHomUniqueHalf (C := C)) {p : StrictZeroComplex d}
    (hp : GeometricallyZero d p) : GeometricallyZero d (dual d p) := by
  obtain ⟨P,hP⟩ := hp
  let p' : StrictZeroComplex d := ⟨P.boundary d,hP.symm ▸ p.transpose,hP.symm ▸ p.higher_zero⟩
  let P' := strictRelativePoincarePair d H P p'.transpose p'.higher_zero
  have hP' := averagedRelativeLeading_transpose d H P.relativeStructure
  let Q := strictRelativeNegativePair d P' p'.transpose hP'
  have hQ : Q.boundary d = (dual d p').complex := strictRelativeNegativePair_boundary d _ _ _
  have hp' : p'=p := eq_of_complex_eq d hP
  exact hp' ▸ ⟨Q,hQ⟩

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem geometricallyZero_sum_dual (H : ProjectiveHomUniqueHalf (C := C)) (p : StrictZeroComplex d) :
    GeometricallyZero d (sum d p (dual d p)) := by
  let B := strictCylinderPair d p.complex p.transpose p.higher_zero
  have hB : B.relativeStructure.boundaryStructure=(sum d p (dual d p)).complex.structureData :=
    cylinderBoundaryStructure_eq d p.complex p.transpose p.higher_zero
  let r : StrictZeroComplex d := ⟨B.boundary d,
    by change gradedTranspose d _ 0 B.relativeStructure.boundaryStructure.leading=B.relativeStructure.boundaryStructure.leading; rw [hB]; exact (sum d p (dual d p)).transpose,
    by intro j; change B.relativeStructure.boundaryStructure.higher j=0; rw [hB]; exact (sum d p (dual d p)).higher_zero j⟩
  have hr : GeometricallyZero d r := ⟨B,rfl⟩
  have he : LeadingEquivalent d r (sum d p (dual d p)) := leadingEquivalent_of_sameStructure d ⟨rfl,hB⟩
  exact GeometricallyZero.leadingEquivalent d H hr he

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem LeadingEquivalent.add {p q r s : StrictZeroComplex d} (h₁ : LeadingEquivalent d p q)
    (h₂ : LeadingEquivalent d r s) : LeadingEquivalent d (sum d p r) (sum d q s) := by
  obtain ⟨f,η,hη⟩ := h₁
  obtain ⟨g,ξ,hξ⟩ := h₂
  let a := binaryChainInl q.complex.chain s.complex.chain
  let b := binaryChainInr q.complex.chain s.complex.chain
  let x := binaryChainInl p.complex.chain r.complex.chain
  let y := binaryChainInr p.complex.chain r.complex.chain
  refine ⟨binaryChainMapHomotopyEquiv f g,pushPairing d a 1 η+pushPairing d b 1 ξ,?_⟩
  change pairingBoundary d _ 1 _ = (pushPairing d a 0 q.complex.structureData.leading +
    pushPairing d b 0 s.complex.structureData.leading) -
      pushPairing d (binaryChainMap f.hom g.hom) 0 (pushPairing d x 0 p.complex.structureData.leading +
        pushPairing d y 0 r.complex.structureData.leading)
  rw [map_add,pushPairing_boundary,pushPairing_boundary]
  change pushPairing d a 0 (pairingBoundary d q.complex.chain 1 η) +
    pushPairing d b 0 (pairingBoundary d s.complex.chain 1 ξ) = _
  rw [hη,hξ,map_sub,map_sub,map_add,← pushPairing_comp,← pushPairing_comp,← pushPairing_comp,← pushPairing_comp,
    binaryChainMap_inl,binaryChainMap_inr]
  abel

end Novikov.AdditiveAdjoint.StrictZeroComplex
