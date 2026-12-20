module

public import Novikov.RelativeCapProduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {X : TopCat.{u}}

abbrev relativeCochainComplex (A : Set X) : CochainComplex (ModuleCat.{u} ℚ) ℕ where
  X n := ModuleCat.of ℚ (Module.Dual ℚ ((relativeSingularComplex A).X n))
  d i j := ModuleCat.ofHom ((relativeSingularComplex A).d j i).hom.dualMap
  shape i j := by
    intro h
    ext φ a
    have hz := (relativeSingularComplex A).shape j i (by simpa using h)
    rw [hz]
    simp
  d_comp_d' i j k h1 h2 := by
    rw [← ModuleCat.ofHom_comp,LinearMap.dualMap_comp_dualMap,←ModuleCat.hom_comp]
    simp only [HomologicalComplex.d_comp_d,ModuleCat.hom_zero]
    ext φ a
    simp

abbrev relativeCohomology (A : Set X) (n : ℕ) := (relativeCochainComplex A).homology n

abbrev relativeCocycle (A : Set X) (n : ℕ) := LinearMap.ker ((relativeCochainComplex A).d n (n+1)).hom

def relativeCohomologyDualEquiv (A : Set X) (n : ℕ) : relativeCohomology A n ≃ₗ[ℚ] Module.Dual ℚ ((relativeSingularComplex A).homology n) := by
  have hprev : (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by cases n <;> simp
  have hnext : (ComplexShape.up ℕ).next n = (ComplexShape.down ℕ).prev n := by simp
  exact (ShortComplex.homologyMapIso ((relativeCochainComplex A).isoSc' (c := ComplexShape.up ℕ) _ _ _ hprev hnext)).toLinearEquiv.trans
    (dualHomologyEquiv ((relativeSingularComplex A).sc n))

def relativeCochainInclusionDegree (A : Set X) (n : ℕ) :
    (relativeCochainComplex A).X n ⟶ (rationalCochainComplex X).X n :=
  ModuleCat.ofHom ((simpChainToFree (TopCat.toSSet.obj X) n ≫ (relativeSingularComplexProjection A).f n).hom.dualMap)

lemma relativeCochainInclusionDegree_apply (A : Set X) (n : ℕ) (φ : (relativeCochainComplex A).X n)
    (c : (rationalSingularChains X).X n) :
    relativeCochainInclusionDegree A n φ c = φ (relativeSingularProject A n (simpChainToFree (TopCat.toSSet.obj X) n c)) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochainInclusionDegree_relative (A : Set X) (n : ℕ) (φ : (relativeCochainComplex A).X n) :
    IsRelativeCochain A n (relativeCochainInclusionDegree A n φ) := by
  intro s hs
  change relativeCochainInclusionDegree A n φ ((TopCat.toSSet.obj X).ιChainComplex s (R := rationalCoefficient.{u}) (ULift.up 1)) = 0
  change φ (relativeSingularProject A n (simpChainToFree (TopCat.toSSet.obj X) n ((TopCat.toSSet.obj X).ιChainComplex s (R := rationalCoefficient.{u}) (ULift.up 1)))) = 0
  rw [simpChainToFree_ι_apply]
  have he : relativeSingularProject A n (Finsupp.single s 1) = 0 := (basisProjection_eq_zero_iff _ _).mpr (Finsupp.single_mem_supported ℚ 1 hs)
  rw [he,map_zero]

set_option backward.isDefEq.respectTransparency false in
def relativeCochainInclusion (A : Set X) : relativeCochainComplex A ⟶ rationalCochainComplex X where
  f := relativeCochainInclusionDegree A
  comm' i j hij := by
    have hj : j=i+1 := hij.symm
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro c
    change relativeCochainInclusionDegree A i φ ((rationalSingularChains X).d (i+1) i c) =
      relativeCochainInclusionDegree A (i+1) (((relativeSingularComplex A).d (i+1) i).hom.dualMap φ) c
    rw [relativeCochainInclusionDegree_apply,relativeCochainInclusionDegree_apply,relativeSingularComplex_d]
    change φ (relativeSingularProject A i (simpChainToFree (TopCat.toSSet.obj X) i ((rationalSingularChains X).d (i+1) i c))) =
      φ (relativeSingularBoundary A i (relativeSingularProject A (i+1) (simpChainToFree (TopCat.toSSet.obj X) (i+1) c)))
    rw [relativeSingularBoundary_project]
    congr 2
    have he := ConcreteCategory.congr_hom ((simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom.comm (i+1) i) c
    rw [freeSimplicialComplex_d] at he
    exact he.symm

def relativeCocycleInclusion (A : Set X) (n : ℕ) (φ : relativeCocycle A n) : rationalCocycle X n :=
  ⟨relativeCochainInclusionDegree A n φ.1,LinearMap.mem_ker.mpr (by
    have he := ConcreteCategory.congr_hom ((relativeCochainInclusion A).comm n (n+1)) φ.1
    change (rationalCochainComplex X).d n (n+1) (relativeCochainInclusionDegree A n φ.1) =
      relativeCochainInclusionDegree A (n+1) ((relativeCochainComplex A).d n (n+1) φ.1) at he
    rw [LinearMap.mem_ker.mp φ.2,map_zero] at he
    exact he)⟩

def relativeCochainCapHomologyMap (A : Set X) (p q r : ℕ) (h : p+q=r) (φ : relativeCocycle A q) :
    (relativeSingularComplex A).homology r ⟶ (freeSimplicialComplex (TopCat.toSSet.obj X)).homology p :=
  relativeCapHomologyMap A p q r h (relativeCocycleInclusion A q φ) (relativeCochainInclusionDegree_relative A q φ.1)

end Novikov
