module

public import Novikov.SingularSubspace

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Convexity
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {X : TopCat.{u}}

lemma singularSimplexRestriction_range_subset (X : TopCat.{u}) (a l n : ℕ) (h : a+l ≤ n)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularSimplexRange X l (simplexRestriction (TopCat.toSSet.obj X) a l n h s) ⊆ singularSimplexRange X n s := by
  rintro _ ⟨t,rfl⟩
  exact ⟨StdSimplex.map (simplexInterval a l n h) t,(TopCat.toSSetObjEquiv_naturality_apply (simplexInterval a l n h) s t).symm⟩

def freeSingularCapAt (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r) (φ : (rationalCochainComplex X).X q) :
    freeSimplicialChain (TopCat.toSSet.obj X) r →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) p :=
  (simpChainToFree (TopCat.toSSet.obj X) p).hom.comp
    ((rationalCapChainMapAt X p q r h φ).hom.comp (freeToSimpChain (TopCat.toSSet.obj X) r).hom)

abbrev freeSingularCap (X : TopCat.{u}) (p q : ℕ) (φ : (rationalCochainComplex X).X q) :=
  freeSingularCapAt X p q (p+q) rfl φ

lemma freeSingularCap_single (X : TopCat.{u}) (p q : ℕ) (φ : (rationalCochainComplex X).X q)
    (s : (TopCat.toSSet.obj X) _⦋p+q⦌) (a : ℚ) :
    freeSingularCap X p q φ (Finsupp.single s a) =
      (a * simplicialCochainValues (TopCat.toSSet.obj X) q φ (simplexRestriction (TopCat.toSSet.obj X) p q (p+q) (by omega) s)) •
        Finsupp.single (simplexRestriction (TopCat.toSSet.obj X) 0 p (p+q) (by omega) s) 1 := by
  have h : Finsupp.single s a = a • Finsupp.single s 1 := by rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [h,map_smul,mul_smul]
  congr 1
  change simpChainToFree (TopCat.toSSet.obj X) p
    (rationalCapChainMapAt X p q (p+q) rfl φ (freeToSimpChain (TopCat.toSSet.obj X) (p+q) (Finsupp.single s 1))) = _
  rw [freeToSimpChain_single,rationalCapChainMapAt_on_simplex,map_smul,simpChainToFree_ι_apply]

lemma freeSingularCapAt_pairing (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r) (φ : (rationalCochainComplex X).X q)
    (ψ : (rationalCochainComplex X).X p) (z : freeSimplicialChain (TopCat.toSSet.obj X) r) :
    ψ (freeToSimpChain (TopCat.toSSet.obj X) p (freeSingularCapAt X p q r h φ z)) =
      rationalCupCochainsAt X p q r h ψ φ (freeToSimpChain (TopCat.toSSet.obj X) r z) := by
  change ψ (freeToSimpChain (TopCat.toSSet.obj X) p
    (simpChainToFree (TopCat.toSSet.obj X) p (rationalCapChainMapAt X p q r h φ
      (freeToSimpChain (TopCat.toSSet.obj X) r z)))) = _
  rw [show ∀ c, freeToSimpChain (TopCat.toSSet.obj X) p (simpChainToFree (TopCat.toSSet.obj X) p c) = c from
    fun c => ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) p).hom_inv_id c]
  exact rationalCapChainMapAt_pairing X p q r h φ ψ _

set_option backward.isDefEq.respectTransparency false in
lemma freeSingularCapAt_boundary (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r) (φ : rationalCocycle X q)
    (z : freeSimplicialChain (TopCat.toSSet.obj X) (r+1)) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) p (freeSingularCapAt X (p+1) q (r+1) (by omega) φ.1 z) =
      freeSingularCapAt X p q r h φ.1 (freeSimplicialBoundary (TopCat.toSSet.obj X) r z) := by
  subst r
  have hinj : Function.Injective (freeToSimpChain (TopCat.toSSet.obj X) p) :=
    (simpChainFreeIso (TopCat.toSSet.obj X) p).symm.toLinearEquiv.injective
  apply hinj
  apply (Module.eval_apply_injective ℚ)
  ext ψ
  change Module.Dual ℚ ((rationalSingularChainFunctor.obj X).X p) at ψ
  rw [freeToSimpChain_boundary]
  change (((rationalCochainComplex X).d p (p+1)) ψ)
    (freeToSimpChain (TopCat.toSSet.obj X) (p+1) (freeSingularCapAt X (p+1) q (p+q+1) (by omega) φ.1 z)) =
      ψ (freeToSimpChain (TopCat.toSSet.obj X) p (freeSingularCapAt X p q (p+q) rfl φ.1 (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z)))
  rw [freeSingularCapAt_pairing]
  have hp := freeSingularCapAt_pairing X p q (p+q) rfl φ.1 (show (rationalCochainComplex X).X p from ψ) (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z)
  refine Eq.trans ?_ hp.symm
  rw [freeToSimpChain_boundary,rationalCupCochainsAt_left_boundary X p q ψ φ.1 (LinearMap.mem_ker.mp φ.2)]
  rfl

def IsRelativeCochain (A : Set X) (q : ℕ) (φ : (rationalCochainComplex X).X q) : Prop :=
  ∀ s ∈ singularInside A q, simplicialCochainValues (TopCat.toSSet.obj X) q φ s = 0

lemma freeSingularCap_zero_on_inside (A : Set X) (p q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : IsRelativeCochain A q φ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (p+q))
    (hc : c ∈ Finsupp.supported ℚ ℚ (singularInside A (p+q))) : freeSingularCap X p q φ c = 0 := by
  rw [←Finsupp.sum_single c]
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hi := (Finsupp.mem_supported ℚ c).mp hc hs
  have h := hφ (simplexRestriction (TopCat.toSSet.obj X) p q (p+q) (by omega) s)
    ((singularSimplexRestriction_range_subset X p q (p+q) (by omega) s).trans hi)
  rw [freeSingularCap_single,h,mul_zero,zero_smul]

lemma freeSingularCapAt_zero_on_inside (A : Set X) (p q r : ℕ) (h : p+q=r)
    (φ : (rationalCochainComplex X).X q) (hφ : IsRelativeCochain A q φ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) r)
    (hc : c ∈ Finsupp.supported ℚ ℚ (singularInside A r)) : freeSingularCapAt X p q r h φ c = 0 := by
  subst r
  exact freeSingularCap_zero_on_inside A p q φ hφ c hc

def relativeSingularCap (A : Set X) (p q : ℕ) (φ : (rationalCochainComplex X).X q) :
    relativeSingularDegree A (p+q) →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) p :=
  (freeSingularCap X p q φ).comp (relativeSingularDegree A (p+q)).subtype

lemma relativeSingularCap_project (A : Set X) (p q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : IsRelativeCochain A q φ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (p+q)) :
    relativeSingularCap A p q φ (relativeSingularProject A (p+q) c) = freeSingularCap X p q φ c := by
  have h := freeSingularCap_zero_on_inside A p q φ hφ _ (basisProjection_difference_inside (singularInside A (p+q)) c)
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm

def relativeSingularCapAt (A : Set X) (p q r : ℕ) (h : p+q=r) (φ : (rationalCochainComplex X).X q) :
    relativeSingularDegree A r →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) p :=
  (freeSingularCapAt X p q r h φ).comp (relativeSingularDegree A r).subtype

lemma relativeSingularCapAt_project (A : Set X) (p q r : ℕ) (h : p+q=r) (φ : (rationalCochainComplex X).X q)
    (hφ : IsRelativeCochain A q φ) (c : freeSimplicialChain (TopCat.toSSet.obj X) r) :
    relativeSingularCapAt A p q r h φ (relativeSingularProject A r c) = freeSingularCapAt X p q r h φ c := by
  subst r
  exact relativeSingularCap_project A p q φ hφ c

lemma relativeSingularCapAt_boundary (A : Set X) (p q r : ℕ) (h : p+q=r) (φ : rationalCocycle X q)
    (hφ : IsRelativeCochain A q φ.1) (c : relativeSingularDegree A (r+1)) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) p (relativeSingularCapAt A (p+1) q (r+1) (by omega) φ.1 c) =
      relativeSingularCapAt A p q r h φ.1 (relativeSingularBoundary A r c) := by
  rw [←basisProjection_retract (singularInside A (r+1)) c,relativeSingularCapAt_project _ _ _ _ _ _ hφ,
    relativeSingularBoundary_project,relativeSingularCapAt_project _ _ _ _ _ _ hφ]
  exact freeSingularCapAt_boundary X p q r h φ c.1

abbrev relativeCapSourceComplex (A : Set X) (r : ℕ) := (relativeSingularComplex A).sc' (r+1) r (r-1)

abbrev relativeCapTargetComplex (X : TopCat.{u}) (p : ℕ) := (freeSimplicialComplex (TopCat.toSSet.obj X)).sc' (p+1) p (p-1)

set_option backward.isDefEq.respectTransparency false in
def relativeCapShortComplexMap (A : Set X) (p q r : ℕ) (h : p+q=r) (φ : rationalCocycle X q)
    (hφ : IsRelativeCochain A q φ.1) : relativeCapSourceComplex A r ⟶ relativeCapTargetComplex X p where
  τ₁ := ModuleCat.ofHom (relativeSingularCapAt A (p+1) q (r+1) (by omega) φ.1)
  τ₂ := ModuleCat.ofHom (relativeSingularCapAt A p q r h φ.1)
  τ₃ := if hp : p = 0 then 0 else ModuleCat.ofHom (relativeSingularCapAt A (p-1) q (r-1) (by omega) φ.1)
  comm₁₂ := by
    simp only [relativeCapSourceComplex,relativeCapTargetComplex,shortComplexFunctor'_obj_f,relativeSingularComplex_d,freeSimplicialComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change freeSimplicialBoundary (TopCat.toSSet.obj X) p (relativeSingularCapAt A (p+1) q (r+1) (by omega) φ.1 c) =
      (relativeSingularCapAt A p q r h φ.1) (relativeSingularBoundary A r c)
    exact relativeSingularCapAt_boundary A p q r h φ hφ c
  comm₂₃ := by
    split_ifs with hp
    · subst p
      have hzero : (freeSimplicialComplex (TopCat.toSSet.obj X)).d 0 0 = 0 := (freeSimplicialComplex (TopCat.toSSet.obj X)).shape _ _ (by simp)
      change (relativeSingularComplex A).d r (r-1) ≫ 0 =
        ModuleCat.ofHom (relativeSingularCapAt A 0 q r h φ.1) ≫ (freeSimplicialComplex (TopCat.toSSet.obj X)).d 0 0
      rw [hzero,comp_zero,comp_zero]
    · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      simp only [relativeCapSourceComplex,relativeCapTargetComplex,shortComplexFunctor'_obj_g,Nat.succ_sub_one,relativeSingularComplex_d,freeSimplicialComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change freeSimplicialBoundary (TopCat.toSSet.obj X) p (relativeSingularCapAt A (p+1) q (r+1) h φ.1 c) =
        relativeSingularCapAt A p q r (by omega) φ.1 (relativeSingularBoundary A r c)
      exact relativeSingularCapAt_boundary A p q r (by omega) φ hφ c

def relativeCapHomologyMap (A : Set X) (p q r : ℕ) (h : p+q=r) (φ : rationalCocycle X q)
    (hφ : IsRelativeCochain A q φ.1) :
    (relativeSingularComplex A).homology r ⟶ (freeSimplicialComplex (TopCat.toSSet.obj X)).homology p :=
  (ShortComplex.homologyMapIso ((relativeSingularComplex A).isoSc' (c := ComplexShape.down ℕ)
    (r+1) r (r-1) (by simp) (by cases r <;> simp))).hom ≫
  ShortComplex.homologyMap (relativeCapShortComplexMap A p q r h φ hφ) ≫
  (ShortComplex.homologyMapIso ((freeSimplicialComplex (TopCat.toSSet.obj X)).isoSc' (c := ComplexShape.down ℕ)
    (p+1) p (p-1) (by simp) (by cases p <;> simp))).inv

end Novikov
