module

public import Novikov.RelativeDegreeZeroCap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapOnAbsoluteClass_eq_of_homologyClass_eq (A : Set X) (p q r : ℕ) (h : p+q=r)
    (z z' : relativeCycle A r) (φ : relativeCocycle A q)
    (hz : relativeHomologyClass A r z = relativeHomologyClass A r z') :
    relativeCapOnAbsoluteClass A p q r h z φ = relativeCapOnAbsoluteClass A p q r h z' φ := by
  let e := ShortComplex.homologyMapIso ((relativeSingularComplex A).isoSc' (c := ComplexShape.down ℕ)
    (r+1) r (r-1) (by simp) (by cases r <;> simp))
  let e' := ShortComplex.homologyMapIso ((rationalSingularChains X).isoSc' (c := ComplexShape.down ℕ)
    (p+1) p (p-1) (by simp) (by cases p <;> simp))
  let f := relativeCapToAbsoluteShortMap A p q r h (relativeCocycleInclusion A q φ) (relativeCochainInclusionDegree_relative A q φ.1)
  have he : shortComplexHomologyClass (relativeCapSourceComplex A r) z = shortComplexHomologyClass (relativeCapSourceComplex A r) z' := by
    apply e.symm.toLinearEquiv.injective
    exact hz
  change e'.inv (shortComplexHomologyClass (rationalChainDegreeShortComplex X p) (shortComplexCycleMap f z)) =
    e'.inv (shortComplexHomologyClass (rationalChainDegreeShortComplex X p) (shortComplexCycleMap f z'))
  rw [←shortComplexHomologyClass_natural,←shortComplexHomologyClass_natural,he]

def relativeHomologyRepresentative (A : Set X) (n : ℕ) (z : (relativeSingularComplex A).homology n) : relativeCycle A n :=
  (relativeHomologyClass_surjective A n z).choose

@[simp] lemma relativeHomologyClass_representative (A : Set X) (n : ℕ) (z : (relativeSingularComplex A).homology n) :
    relativeHomologyClass A n (relativeHomologyRepresentative A n z) = z :=
  (relativeHomologyClass_surjective A n z).choose_spec

def relativeCapProduct (A : Set X) (p q r : ℕ) (h : p+q=r) (z : (relativeSingularComplex A).homology r) :
    relativeCohomology A q →ₗ[ℚ] rationalHomology X p :=
  relativeCapCohomologyClass A p q r h (relativeHomologyRepresentative A r z)

lemma relativeCapProduct_on_classes (A : Set X) (p q r : ℕ) (h : p+q=r) (z : relativeCycle A r) (φ : relativeCocycle A q) :
    relativeCapProduct A p q r h (relativeHomologyClass A r z) (cochainClass (relativeCochainComplex A) q φ) =
      relativeCapOnAbsoluteClass A p q r h z φ := by
  rw [relativeCapProduct,relativeCapCohomologyClass_on_class]
  exact relativeCapOnAbsoluteClass_eq_of_homologyClass_eq A p q r h _ _ φ (relativeHomologyClass_representative A r _)

set_option backward.isDefEq.respectTransparency false in
theorem relativeCapProduct_degreeZero_pairing (A : Set X) (q : ℕ) (z : (relativeSingularComplex A).homology q) (a : relativeCohomology A q) :
    rationalCohomologyUnit X (relativeCapProduct A 0 q q (Nat.zero_add q) z a) = relativeCohomologyDualEquiv A q a z := by
  rw [relativeCapProduct,relativeCapCohomologyClass_degreeZero_pairing,relativeHomologyClass_representative]

end Novikov
