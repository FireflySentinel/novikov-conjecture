module

public import Novikov.ComplexProjectiveIntegralChern
public import Novikov.FundamentalCycle
public import Novikov.SymmetricSignatureAssemblyPreimage

@[expose] public section

namespace Novikov

noncomputable section

open _root_.CategoryTheory _root_.Set
open OAI.Topology.SingularHomology

lemma integralAbsoluteHomologyEquiv_symm_cycleClass (X : TopCat.{0}) (n : ℕ) (m : Chains ℤ X n)
    (hm : m ∈ (singularComplex ℤ X).cycles n) :
    ∃ hx : ((integralSingularChainFunctor.obj X).sc n).g (oaiToIntegralSingular X n m) = 0,
      (integralAbsoluteHomologyEquiv X n).symm ((singularComplex ℤ X).cycleClass m hm) =
        (integralSingularChainFunctor.obj X).homologyπ n
          (shortComplexCycleElement ((integralSingularChainFunctor.obj X).sc n)
            (oaiToIntegralSingular X n m) hx) := by
  let A := singularComplex ℤ X
  have hg : (integralChainDegreeShortComplex (oaiIntegralChain A) n).g.hom m = 0 := by
    cases n with
    | zero =>
      change (oaiIntegralChain A).d 0 0 m = 0
      rw [(oaiIntegralChain A).shape 0 0 (by simp)]
      rfl
    | succ k =>
      change (oaiIntegralChain A).d (k+1) k m = 0
      rw [oaiIntegralChain_d]
      exact hm
  let zi : LinearMap.ker (integralChainDegreeShortComplex (oaiIntegralChain A) n).g.hom := ⟨m, hg⟩
  let w := integralShortComplexCycleMap
    ((HomologicalComplex.shortComplexFunctor' _ _ (n+1) n (n-1)).map (integralSingularOAI_iso X).inv) zi
  have hw : w.val = oaiToIntegralSingular X n m := rfl
  have hx : ((integralSingularChainFunctor.obj X).sc n).g (oaiToIntegralSingular X n m) = 0 :=
    hw ▸ integralChainClass_cycle_condition (integralSingularChainFunctor.obj X) n w
  refine ⟨hx, ?_⟩
  have he := oaiIntegralHomologyEquiv_class A n zi
  have hv : (oaiIntegralCyclesEquiv A n zi).val = m := rfl
  have ht : A.cycleClass (oaiIntegralCyclesEquiv A n zi).val
      (oaiIntegralCyclesEquiv A n zi).property = A.cycleClass m hm :=
    congrArg (A.quotientMap n) (Subtype.ext hv)
  rw [ht] at he
  change HomologicalComplex.homologyMap (integralSingularOAI_iso X).inv n
    ((oaiIntegralHomologyEquiv A n).symm (A.cycleClass m hm)) = _
  rw [← he, LinearEquiv.symm_apply_apply]
  exact (integralChainClass_natural (integralSingularOAI_iso X).inv n zi).trans
    (integralChainClass_eq_homologyπ (integralSingularChainFunctor.obj X) n w)

lemma integralToRationalHomology_oaiCycle (X : TopCat.{0}) (n : ℕ) (m : Chains ℤ X n)
    (hm : m ∈ (singularComplex ℤ X).cycles n) :
    ∃ z : LinearMap.ker (chainDegreeShortComplex
        (freeSimplicialComplex (TopCat.toSSet.obj X)) n).g.hom,
      z.val = oaiIntegralChainToRationalFree X n m ∧
      HomologicalComplex.homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom n
        (integralToRationalHomology X n
          ((integralAbsoluteHomologyEquiv X n).symm ((singularComplex ℤ X).cycleClass m hm))) =
        chainClass (freeSimplicialComplex (TopCat.toSSet.obj X)) n z := by
  obtain ⟨hx, he⟩ := integralAbsoluteHomologyEquiv_symm_cycleClass X n m hm
  let x := (integerFreeChainToOAI X n).symm m
  let w := freeToSimpChain (TopCat.toSSet.obj X) n (integerFreeChainToRational n x)
  have h : integralToRationalChainDegree X n (oaiToIntegralSingular X n m) = w := by
    have h' := integerFreeChainToRational_integralToRational X n x
    rwa [LinearEquiv.apply_symm_apply] at h'
  have hw : ((rationalSingularChainFunctor.obj X).sc n).g w = 0 := by
    have hc := ConcreteCategory.congr_hom
      ((integralToRationalChainMap X).comm n ((ComplexShape.down ℕ).next n))
      (oaiToIntegralSingular X n m)
    change (rationalSingularChainFunctor.obj X).d n ((ComplexShape.down ℕ).next n)
        (integralToRationalChainDegree X n (oaiToIntegralSingular X n m)) =
      integralToRationalChainDegree X _
        ((integralSingularChainFunctor.obj X).d n ((ComplexShape.down ℕ).next n)
          (oaiToIntegralSingular X n m)) at hc
    change (rationalSingularChainFunctor.obj X).d n ((ComplexShape.down ℕ).next n) w = 0
    rw [← h, hc, show (integralSingularChainFunctor.obj X).d n ((ComplexShape.down ℕ).next n)
      (oaiToIntegralSingular X n m) = 0 from hx, map_zero]
    rfl
  have hr := integralToRationalHomology_cycle X n _ hx w hw h
  let zr : LinearMap.ker (chainDegreeShortComplex (rationalSingularChainFunctor.obj X) n).g.hom :=
    ⟨w, by
      change (rationalSingularChainFunctor.obj X).d n (n-1) w = 0
      cases n with
      | zero =>
        rw [(rationalSingularChainFunctor.obj X).shape 0 0 (by simp)]
        rfl
      | succ k =>
        have hk : (ComplexShape.down ℕ).next (k+1) = k := by simp
        have hw' : (rationalSingularChainFunctor.obj X).d (k+1)
            ((ComplexShape.down ℕ).next (k+1)) w = 0 := hw
        rw [hk] at hw'
        exact hw'⟩
  let zf := shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (n+1) n (n-1)).map
    (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom) zr
  refine ⟨zf, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) n).inv_hom_id
      (integerFreeChainToRational n x)
  · rw [he, hr, ← rationalChainClass_eq_homologyπ (rationalSingularChainFunctor.obj X) n zr]
    exact chainClass_natural (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom n zr

end

end Novikov
