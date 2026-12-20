module

public import Novikov.RelativeCapNaturality
public import Novikov.CompactSupportDirected

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

abbrev relativeCycle (A : Set X) (n : ℕ) := LinearMap.ker (relativeCapSourceComplex A n).g.hom

def relativeHomologyClass (A : Set X) (n : ℕ) : relativeCycle A n →ₗ[ℚ] (relativeSingularComplex A).homology n :=
  (ShortComplex.homologyMapIso ((relativeSingularComplex A).isoSc' (c := ComplexShape.down ℕ)
    (n+1) n (n-1) (by simp) (by cases n <;> simp))).inv.hom.comp (shortComplexHomologyClass (relativeCapSourceComplex A n))

theorem relativeHomologyClass_surjective (A : Set X) (n : ℕ) : Function.Surjective (relativeHomologyClass A n) :=
  (ShortComplex.homologyMapIso ((relativeSingularComplex A).isoSc' (c := ComplexShape.down ℕ)
    (n+1) n (n-1) (by simp) (by cases n <;> simp))).symm.toLinearEquiv.surjective.comp (shortComplexHomologyClass_surjective _)

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapCohomologyClass_on_class (A : Set X) (p q r : ℕ) (h : p+q=r)
    (z : relativeCycle A r) (φ : relativeCocycle A q) :
    relativeCapCohomologyClass A p q r h z (cochainClass (relativeCochainComplex A) q φ) = relativeCapOnAbsoluteClass A p q r h z φ := by
  let S := relativeCohomologyShortComplex A q
  let e := cochainDegreeHomologyIso (relativeCochainComplex A) q
  change (LinearMap.range S.moduleCatToCycles).liftQ (relativeCapOnAbsoluteClassLinear A p q r h z)
    (relativeCapOnAbsoluteClass_boundary A p q r h z) (S.moduleCatHomologyIso.toLinearEquiv (e.hom (e.inv (shortComplexHomologyClass S φ)))) = _
  rw [show e.hom (e.inv (shortComplexHomologyClass S φ)) = shortComplexHomologyClass S φ from ConcreteCategory.congr_hom e.inv_hom_id _]
  rw [show S.moduleCatHomologyIso.toLinearEquiv (shortComplexHomologyClass S φ) = Submodule.Quotient.mk φ from
    ConcreteCategory.congr_hom S.moduleCatHomologyIso.inv_hom_id _]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeCohomologyDualEquiv_on_class (A : Set X) (n : ℕ) (φ : relativeCocycle A n) (z : relativeCycle A n) :
    relativeCohomologyDualEquiv A n (cochainClass (relativeCochainComplex A) n φ) (relativeHomologyClass A n z) = φ.1 z.1 := by
  let H := relativeCapSourceComplex A n
  let K := (relativeSingularComplex A).sc n
  let eC := (relativeCochainComplex A).isoSc' (c := ComplexShape.up ℕ) (n-1) n (n+1) (by cases n <;> simp) (by simp)
  let eH := (relativeSingularComplex A).isoSc' (c := ComplexShape.down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp)
  let eD := (relativeCochainComplex A).isoSc' (c := ComplexShape.up ℕ) ((ComplexShape.down ℕ).next n) n ((ComplexShape.down ℕ).prev n)
    (by cases n <;> simp) (by simp)
  change dualHomologyEquiv K
    (ShortComplex.homologyMap eD.hom (ShortComplex.homologyMap eC.inv (shortComplexHomologyClass (relativeCohomologyShortComplex A n) φ)))
      (ShortComplex.homologyMap eH.inv (shortComplexHomologyClass H z)) = _
  rw [shortComplexHomologyClass_natural,shortComplexHomologyClass_natural,shortComplexHomologyClass_natural]
  let a : LinearMap.ker (dualShortComplex K).g.hom := shortComplexCycleMap eD.hom (shortComplexCycleMap eC.inv φ)
  let b : LinearMap.ker K.g.hom := shortComplexCycleMap eH.inv z
  change dualHomologyEquiv K (shortComplexHomologyClass (dualShortComplex K) a) (shortComplexHomologyClass K b) = _
  exact dualHomologyEquiv_on_class K a b

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCochainsAt_unit_left (X : TopCat.{u}) (q : ℕ) (φ : (rationalCochainComplex X).X q) :
    rationalCupCochainsAt X 0 q q (Nat.zero_add q) (rationalCohomologyUnitCocycle X).1 φ = φ := by
  let S := TopCat.toSSet.obj X
  apply simplicialCochainValues_injective S q
  change simplicialCochainValues S q (simplicialCochainOfValues S q
    (fun x => simplicialCochainValues S 0 (simplicialCochainOfValues S 0 (fun _ => 1)) (simplexRestriction S 0 0 q (by omega) x) *
      simplicialCochainValues S q φ (simplexRestriction S 0 q q (by omega) x))) = simplicialCochainValues S q φ
  rw [simplicialCochainValues_ofValues,simplicialCochainValues_ofValues]
  funext x
  simp [simplexRestriction,simplexInterval_id]

set_option backward.isDefEq.respectTransparency false in
theorem relativeCapCohomologyClass_degreeZero_pairing (A : Set X) (q : ℕ) (z : relativeCycle A q) (a : relativeCohomology A q) :
    rationalCohomologyUnit X (relativeCapCohomologyClass A 0 q q (Nat.zero_add q) z a) =
      relativeCohomologyDualEquiv A q a (relativeHomologyClass A q z) := by
  obtain ⟨φ,rfl⟩ := cochainClass_surjective (relativeCochainComplex A) q a
  rw [relativeCapCohomologyClass_on_class,relativeCohomologyDualEquiv_on_class]
  unfold rationalCohomologyUnit
  rw [relativeCapOnAbsoluteClass_pairing,rationalCupCochainsAt_unit_left,relativeCochainInclusionDegree_apply]
  have he : simpChainToFree (TopCat.toSSet.obj X) q (freeToSimpChain (TopCat.toSSet.obj X) q z.1.1) = z.1.1 :=
    ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) q).inv_hom_id z.1.1
  rw [he,basisProjection_retract]

end Novikov
