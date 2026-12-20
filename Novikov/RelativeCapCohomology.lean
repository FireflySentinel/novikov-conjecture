module

public import Novikov.CompactRelativeCohomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCochainsAt_add_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (ψ : (rationalCochainComplex X).X p) (φ η : (rationalCochainComplex X).X q) :
    rationalCupCochainsAt X p q r h ψ (φ+η) = rationalCupCochainsAt X p q r h ψ φ + rationalCupCochainsAt X p q r h ψ η := by
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) =
    simplicialCochainValues _ r (simplicialCochainOfValues _ r _ + simplicialCochainOfValues _ r _)
  rw [simplicialCochainValues_ofValues]
  funext s
  change simplicialCochainValues _ p ψ _ * (simplicialCochainValues _ q φ _ + simplicialCochainValues _ q η _) =
    simplicialCochainValues _ r (simplicialCochainOfValues _ r _) s + simplicialCochainValues _ r (simplicialCochainOfValues _ r _) s
  rw [simplicialCochainValues_ofValues,simplicialCochainValues_ofValues,mul_add]

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCochainsAt_smul_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (ψ : (rationalCochainComplex X).X p) (a : ℚ) (φ : (rationalCochainComplex X).X q) :
    rationalCupCochainsAt X p q r h ψ (a • φ) = a • rationalCupCochainsAt X p q r h ψ φ := by
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) =
    simplicialCochainValues _ r (a • simplicialCochainOfValues _ r _)
  rw [simplicialCochainValues_ofValues]
  funext s
  change simplicialCochainValues _ p ψ _ * (a * simplicialCochainValues _ q φ _) = a * simplicialCochainValues _ r (simplicialCochainOfValues _ r _) s
  rw [simplicialCochainValues_ofValues]
  ring

def relativeCapOnAbsoluteClass (A : Set X) (p q r : ℕ) (h : p+q=r)
    (z : LinearMap.ker (relativeCapSourceComplex A r).g.hom) (φ : relativeCocycle A q) : rationalHomology X p :=
  rationalHomologyClass X p (shortComplexCycleMap (relativeCapToAbsoluteShortMap A p q r h
    (relativeCocycleInclusion A q φ) (relativeCochainInclusionDegree_relative A q φ.1)) z)

lemma relativeCapOnAbsoluteClass_pairing (A : Set X) (p q r : ℕ) (h : p+q=r)
    (z : LinearMap.ker (relativeCapSourceComplex A r).g.hom) (φ : relativeCocycle A q) (ψ : rationalCocycle X p) :
    rationalCohomologyClass X p ψ (relativeCapOnAbsoluteClass A p q r h z φ) =
      rationalCupCochainsAt X p q r h ψ.1 (relativeCochainInclusionDegree A q φ.1)
        (freeToSimpChain (TopCat.toSSet.obj X) r z.1.1) :=
  relativeCapToAbsolute_pairing A p q r h (relativeCocycleInclusion A q φ) (relativeCochainInclusionDegree_relative A q φ.1) ψ z

def relativeCapOnAbsoluteClassLinear (A : Set X) (p q r : ℕ) (h : p+q=r)
    (z : LinearMap.ker (relativeCapSourceComplex A r).g.hom) : relativeCocycle A q →ₗ[ℚ] rationalHomology X p where
  toFun := relativeCapOnAbsoluteClass A p q r h z
  map_add' φ η := by
    apply rationalHomology_eq_of_pairings_eq
    intro ψ
    obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X p ψ
    rw [map_add,relativeCapOnAbsoluteClass_pairing,relativeCapOnAbsoluteClass_pairing,relativeCapOnAbsoluteClass_pairing]
    change rationalCupCochainsAt X p q r h ψ.1 (relativeCochainInclusionDegree A q (φ.1+η.1)) _ = _
    rw [map_add,rationalCupCochainsAt_add_right]
    rfl
  map_smul' a φ := by
    apply rationalHomology_eq_of_pairings_eq
    intro ψ
    obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X p ψ
    rw [map_smul,relativeCapOnAbsoluteClass_pairing,relativeCapOnAbsoluteClass_pairing]
    change rationalCupCochainsAt X p q r h ψ.1 (relativeCochainInclusionDegree A q (a • φ.1)) _ = _
    rw [map_smul,rationalCupCochainsAt_smul_right]
    rfl

abbrev relativeCohomologyShortComplex (A : Set X) (n : ℕ) := (relativeCochainComplex A).sc' (n-1) n (n+1)

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapOnAbsoluteClass_boundary (A : Set X) (p q r : ℕ) (h : p+q=r)
    (z : LinearMap.ker (relativeCapSourceComplex A r).g.hom) :
    LinearMap.range (relativeCohomologyShortComplex A q).moduleCatToCycles ≤ LinearMap.ker (relativeCapOnAbsoluteClassLinear A p q r h z) := by
  intro φ hφ
  obtain ⟨η,hη⟩ := hφ
  cases q with
  | zero =>
    have hφ0 : φ = 0 := by
      apply Subtype.ext
      rw [←hη]
      change (relativeCochainComplex A).d 0 0 η = 0
      rw [(relativeCochainComplex A).shape _ _ (by simp)]
      rfl
    rw [hφ0]
    exact LinearMap.mem_ker.mpr (map_zero _)
  | succ q =>
    subst r
    have hη' : (relativeCochainComplex A).d q (q+1) η = φ.1 := congrArg Subtype.val hη
    have he := ConcreteCategory.congr_hom ((relativeCochainInclusion A).comm q (q+1)) η
    change (rationalCochainComplex X).d q (q+1) (relativeCochainInclusionDegree A q η) = relativeCochainInclusionDegree A (q+1) ((relativeCochainComplex A).d q (q+1) η) at he
    rw [hη'] at he
    apply LinearMap.mem_ker.mpr
    change relativeCapOnAbsoluteClass A p (q+1) (p+(q+1)) rfl z φ = 0
    exact relativeCapCoboundary_zero_on_relative_cycle A p q _ (relativeCochainInclusionDegree_relative A q η)
      (relativeCocycleInclusion A (q+1) φ) (relativeCochainInclusionDegree_relative A (q+1) φ.1) he.symm z

def relativeCohomologyQuotientEquiv (A : Set X) (n : ℕ) : relativeCohomology A n ≃ₗ[ℚ]
    (relativeCocycle A n ⧸ LinearMap.range (relativeCohomologyShortComplex A n).moduleCatToCycles) :=
  (ShortComplex.homologyMapIso ((relativeCochainComplex A).isoSc' (c := ComplexShape.up ℕ)
    (n-1) n (n+1) (by cases n <;> simp) (by simp))).toLinearEquiv.trans (relativeCohomologyShortComplex A n).moduleCatHomologyIso.toLinearEquiv

def relativeCapCohomologyClass (A : Set X) (p q r : ℕ) (h : p+q=r)
    (z : LinearMap.ker (relativeCapSourceComplex A r).g.hom) : relativeCohomology A q →ₗ[ℚ] rationalHomology X p :=
  ((LinearMap.range (relativeCohomologyShortComplex A q).moduleCatToCycles).liftQ (relativeCapOnAbsoluteClassLinear A p q r h z)
    (relativeCapOnAbsoluteClass_boundary A p q r h z)).comp (relativeCohomologyQuotientEquiv A q).toLinearMap

end Novikov
