module

public import Novikov.RelativeCohomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
def relativeCapToAbsoluteShortMap (A : Set X) (p q r : ℕ) (h : p+q=r) (φ : rationalCocycle X q)
    (hφ : IsRelativeCochain A q φ.1) : relativeCapSourceComplex A r ⟶ rationalChainDegreeShortComplex X p :=
  relativeCapShortComplexMap A p q r h φ hφ ≫
    (shortComplexFunctor' (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (p+1) p (p-1)).map (simpChainFreeComplexIso (TopCat.toSSet.obj X)).inv

set_option backward.isDefEq.respectTransparency false in
theorem relativeCapToAbsolute_pairing (A : Set X) (p q r : ℕ) (h : p+q=r) (φ : rationalCocycle X q)
    (hφ : IsRelativeCochain A q φ.1) (ψ : rationalCocycle X p) (z : LinearMap.ker (relativeCapSourceComplex A r).g.hom) :
    rationalCohomologyClass X p ψ
      (rationalHomologyClass X p (shortComplexCycleMap (relativeCapToAbsoluteShortMap A p q r h φ hφ) z)) =
    rationalCupCochainsAt X p q r h ψ.1 φ.1 (freeToSimpChain (TopCat.toSSet.obj X) r z.1.1) := by
  rw [rationalCohomologyClass_eval_homologyClass]
  change (show Module.Dual ℚ ((rationalSingularChains X).X p) from ψ.1) (freeToSimpChain (TopCat.toSSet.obj X) p (relativeSingularCapAt A p q r h φ.1 z.1)) = _
  exact freeSingularCapAt_pairing X p q r h φ.1 ψ.1 z.1.1

lemma relativeCupCochains_zero_inside (A : Set X) (p q r : ℕ) (h : p+q=r)
    (ψ : (rationalCochainComplex X).X p) (η : (rationalCochainComplex X).X q) (hη : IsRelativeCochain A q η) :
    IsRelativeCochain A r (rationalCupCochainsAt X p q r h ψ η) := by
  intro s hs
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) s = 0
  rw [simplicialCochainValues_ofValues]
  have hzero := hη (simplexRestriction (TopCat.toSSet.obj X) p q r (by omega) s)
    ((singularSimplexRestriction_range_subset X p q r (by omega) s).trans hs)
  exact mul_eq_zero.mpr (Or.inr hzero)

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochain_zero_inside (A : Set X) (r : ℕ) (η : (rationalCochainComplex X).X r)
    (hη : IsRelativeCochain A r η) (c : freeSimplicialChain (TopCat.toSSet.obj X) r)
    (hc : c ∈ Finsupp.supported ℚ ℚ (singularInside A r)) : η (freeToSimpChain (TopCat.toSSet.obj X) r c) = 0 := by
  rw [←Finsupp.sum_single c]
  unfold Finsupp.sum
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hh := hη s ((Finsupp.mem_supported ℚ c).mp hc hs)
  have he : Finsupp.single s (c s) = c s • Finsupp.single s 1 := by rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul,freeToSimpChain_single]
  change c s • simplicialCochainValues (TopCat.toSSet.obj X) r η s = 0
  rw [hh,smul_zero]

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapCoboundary_zero_on_relative_cycle (A : Set X) (p q : ℕ)
    (η : (rationalCochainComplex X).X q) (hη : IsRelativeCochain A q η)
    (φ : rationalCocycle X (q+1)) (hφ : IsRelativeCochain A (q+1) φ.1)
    (he : φ.1 = (rationalCochainComplex X).d q (q+1) η)
    (z : LinearMap.ker (relativeCapSourceComplex A (p+q+1)).g.hom) :
    rationalHomologyClass X p (shortComplexCycleMap (relativeCapToAbsoluteShortMap A p (q+1) (p+q+1) (by omega) φ hφ) z) = 0 := by
  apply rationalHomology_eq_of_pairings_eq
  intro ψ
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X p ψ
  rw [map_zero,relativeCapToAbsolute_pairing,he]
  have hb : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1.1 ∈ Finsupp.supported ℚ ℚ (singularInside A (p+q)) := by
    apply (basisProjection_eq_zero_iff _ _).mp
    rw [←relativeSingularBoundary_project, basisProjection_retract]
    have hz := LinearMap.mem_ker.mp z.2
    change (relativeSingularComplex A).d (p+q+1) ((p+q+1)-1) z.1 = 0 at hz
    rw [Nat.add_sub_cancel,relativeSingularComplex_d] at hz
    exact hz
  have hzero := relativeCochain_zero_inside A (p+q) (rationalCupCochainsAt X p q (p+q) rfl ψ.1 η)
    (relativeCupCochains_zero_inside A p q (p+q) rfl ψ.1 η hη) _ hb
  have hc := rationalCupCochainsAt_right_boundary X p q ψ.1 η (LinearMap.mem_ker.mp ψ.2)
  have hc' := congrArg (fun f : (rationalCochainComplex X).X (p+q+1) => f (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) z.1.1)) hc
  change (-1 : ℚ)^p * rationalCupCochainsAt X p (q+1) (p+q+1) (by omega) ψ.1 ((rationalCochainComplex X).d q (q+1) η)
    (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) z.1.1) =
      rationalCupCochains X p q ψ.1 η ((rationalSingularChains X).d (p+q+1) (p+q) (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) z.1.1)) at hc'
  let c : freeSimplicialChain (TopCat.toSSet.obj X) (p+q+1) := z.1.1
  have hbnd := freeToSimpChain_boundary (TopCat.toSSet.obj X) (p+q) c
  change freeToSimpChain (TopCat.toSSet.obj X) (p+q) (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) c) =
    (rationalSingularChains X).d (p+q+1) (p+q) (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) c) at hbnd
  change _ = rationalCupCochains X p q ψ.1 η ((rationalSingularChains X).d (p+q+1) (p+q) (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) c)) at hc'
  rw [←hbnd] at hc'
  change _ = rationalCupCochainsAt X p q (p+q) rfl ψ.1 η _ at hc'
  change rationalCupCochainsAt X p q (p+q) rfl ψ.1 η (freeToSimpChain (TopCat.toSSet.obj X) (p+q) (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) c)) = 0 at hzero
  rw [hzero] at hc'
  exact (mul_eq_zero.mp hc').resolve_left (pow_ne_zero _ (by norm_num))

end Novikov
