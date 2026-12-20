module

public import Novikov.CompactlySupportedCohomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def relativeCochainRestrictionDegree (A : Set X) (n : ℕ) (φ : (rationalCochainComplex X).X n) : (relativeCochainComplex A).X n :=
  φ.comp ((freeToSimpChain (TopCat.toSSet.obj X) n).hom.comp (relativeSingularDegree A n).subtype)

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochainInclusionRestriction (A : Set X) (n : ℕ) (φ : (rationalCochainComplex X).X n) (hφ : IsRelativeCochain A n φ) :
    relativeCochainInclusionDegree A n (relativeCochainRestrictionDegree A n φ) = φ := by
  apply LinearMap.ext
  intro c
  rw [relativeCochainInclusionDegree_apply]
  let b := simpChainToFree (TopCat.toSSet.obj X) n c
  have h := relativeCochain_zero_inside A n φ hφ (b-(relativeSingularProject A n b).1)
    (basisProjection_difference_inside _ b)
  rw [map_sub,map_sub] at h
  change φ (freeToSimpChain (TopCat.toSSet.obj X) n (relativeSingularProject A n b).1) = φ c
  have he : freeToSimpChain (TopCat.toSSet.obj X) n b = c := ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) n).hom_inv_id c
  rwa [he,sub_eq_zero,eq_comm] at h

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochainInclusionDegree_injective (A : Set X) (n : ℕ) : Function.Injective (relativeCochainInclusionDegree A n) := by
  intro φ ψ h
  apply LinearMap.ext
  intro c
  have he := congrArg (fun z : (rationalCochainComplex X).X n => z (freeToSimpChain (TopCat.toSSet.obj X) n c.1)) h
  rw [relativeCochainInclusionDegree_apply,relativeCochainInclusionDegree_apply] at he
  have hret : simpChainToFree (TopCat.toSSet.obj X) n (freeToSimpChain (TopCat.toSSet.obj X) n c.1) = c.1 :=
    ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) n).inv_hom_id c.1
  rwa [hret,basisProjection_retract] at he

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochainRestriction_cocycle (A : Set X) (n : ℕ) (φ : rationalCocycle X n) (hφ : IsRelativeCochain A n φ.1) :
    (relativeCochainComplex A).d n (n+1) (relativeCochainRestrictionDegree A n φ.1) = 0 := by
  apply relativeCochainInclusionDegree_injective A (n+1)
  rw [map_zero]
  have h := ConcreteCategory.congr_hom ((relativeCochainInclusion A).comm n (n+1)) (relativeCochainRestrictionDegree A n φ.1)
  change (rationalCochainComplex X).d n (n+1) (relativeCochainInclusionDegree A n (relativeCochainRestrictionDegree A n φ.1)) =
    relativeCochainInclusionDegree A (n+1) ((relativeCochainComplex A).d n (n+1) (relativeCochainRestrictionDegree A n φ.1)) at h
  have hz : (rationalCochainComplex X).d n (n+1) φ.1 = 0 := LinearMap.mem_ker.mp φ.2
  rw [relativeCochainInclusionRestriction A n φ.1 hφ,hz] at h
  exact h.symm

def compactRelativeCochainDegreeMap (K : Set X) (hK : IsCompact K) (n : ℕ) :
    (relativeCochainComplex Kᶜ).X n →ₗ[ℚ] compactlySupportedCochainDegree X n :=
  (relativeCochainInclusionDegree Kᶜ n).hom.codRestrict _ (fun φ => ⟨K,hK,relativeCochainInclusionDegree_relative Kᶜ n φ⟩)

def compactRelativeCochainMap (K : Set X) (hK : IsCompact K) : relativeCochainComplex Kᶜ ⟶ compactlySupportedCochainComplex X :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (compactRelativeCochainDegreeMap K hK n)) (by
    intro n
    rw [compactlySupportedCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((relativeCochainInclusion Kᶜ).comm n (n+1)) c)

def compactRelativeCohomologyMap (K : Set X) (hK : IsCompact K) (n : ℕ) : relativeCohomology Kᶜ n ⟶ compactlySupportedCohomology X n :=
  HomologicalComplex.homologyMap (compactRelativeCochainMap K hK) n

set_option backward.isDefEq.respectTransparency false in
theorem compactlySupportedCohomology_relative_surjective (X : TopCat.{u}) (n : ℕ) (c : compactlySupportedCohomology X n) :
    ∃ (K : Set X) (hK : IsCompact K) (a : relativeCohomology Kᶜ n), compactRelativeCohomologyMap K hK n a = c := by
  let T := (compactlySupportedCochainComplex X).sc' (n-1) n (n+1)
  let eT := ShortComplex.homologyMapIso ((compactlySupportedCochainComplex X).isoSc' (c := ComplexShape.up ℕ)
    (n-1) n (n+1) (by cases n <;> simp) (by simp))
  obtain ⟨z,hz⟩ := shortComplexHomologyClass_surjective T (eT.hom c)
  let φ : rationalCocycle X n := ⟨z.1.1,by
    have h := LinearMap.mem_ker.mp z.2
    simp only [T,shortComplexFunctor'_obj_g,compactlySupportedCochainComplex_d] at h
    exact congrArg Subtype.val h⟩
  obtain ⟨K,hK,hφ⟩ := (show HasCompactCochainSupport X n φ.1 from z.1.2)
  let S := (relativeCochainComplex Kᶜ).sc' (n-1) n (n+1)
  let eS := ShortComplex.homologyMapIso ((relativeCochainComplex Kᶜ).isoSc' (c := ComplexShape.up ℕ)
    (n-1) n (n+1) (by cases n <;> simp) (by simp))
  let a : LinearMap.ker S.g.hom := ⟨relativeCochainRestrictionDegree Kᶜ n φ.1,LinearMap.mem_ker.mpr (relativeCochainRestriction_cocycle Kᶜ n φ hφ)⟩
  refine ⟨K,hK,eS.inv (shortComplexHomologyClass S a),?_⟩
  apply eT.toLinearEquiv.injective
  change eT.hom (compactRelativeCohomologyMap K hK n (eS.inv (shortComplexHomologyClass S a))) = eT.hom c
  rw [←hz]
  have hnat := (natIsoSc' (ModuleCat.{u} ℚ) (ComplexShape.up ℕ) (n-1) n (n+1) (by cases n <;> simp) (by simp)).hom.naturality (compactRelativeCochainMap K hK)
  have hnat' := congrArg ((ShortComplex.homologyFunctor (ModuleCat.{u} ℚ)).map) hnat
  simp only [Functor.map_comp] at hnat'
  change compactRelativeCohomologyMap K hK n ≫ eT.hom = eS.hom ≫
    ShortComplex.homologyMap ((shortComplexFunctor' _ _ (n-1) n (n+1)).map (compactRelativeCochainMap K hK)) at hnat'
  have he := ConcreteCategory.congr_hom hnat' (eS.inv (shortComplexHomologyClass S a))
  change eT.hom (compactRelativeCohomologyMap K hK n (eS.inv (shortComplexHomologyClass S a))) =
    ShortComplex.homologyMap ((shortComplexFunctor' _ _ (n-1) n (n+1)).map (compactRelativeCochainMap K hK)) (eS.hom (eS.inv (shortComplexHomologyClass S a))) at he
  rw [show eS.hom (eS.inv (shortComplexHomologyClass S a)) = shortComplexHomologyClass S a from ConcreteCategory.congr_hom eS.inv_hom_id _,shortComplexHomologyClass_natural] at he
  refine he.trans ?_
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  exact relativeCochainInclusionRestriction Kᶜ n φ.1 hφ

end Novikov
