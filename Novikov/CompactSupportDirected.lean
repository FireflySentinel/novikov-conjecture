module

public import Novikov.CompactRelativeCohomology
public import Novikov.CompactSupportExcision

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

abbrev cochainDegreeShortComplex (C : CochainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) := C.sc' (n-1) n (n+1)

def cochainDegreeHomologyIso (C : CochainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) : C.homology n ≅ (cochainDegreeShortComplex C n).homology :=
  ShortComplex.homologyMapIso (C.isoSc' (c := ComplexShape.up ℕ) (n-1) n (n+1) (by cases n <;> simp) (by simp))

set_option backward.isDefEq.respectTransparency false in
lemma cochainDegreeHomologyIso_natural {C D : CochainComplex (ModuleCat.{u} ℚ) ℕ} (f : C ⟶ D) (n : ℕ) :
    HomologicalComplex.homologyMap f n ≫ (cochainDegreeHomologyIso D n).hom =
    (cochainDegreeHomologyIso C n).hom ≫ ShortComplex.homologyMap ((shortComplexFunctor' _ _ (n-1) n (n+1)).map f) := by
  have h := (natIsoSc' (ModuleCat.{u} ℚ) (ComplexShape.up ℕ) (n-1) n (n+1) (by cases n <;> simp) (by simp)).hom.naturality f
  have he := congrArg ((ShortComplex.homologyFunctor (ModuleCat.{u} ℚ)).map) h
  simp only [Functor.map_comp] at he
  exact he

def cochainClass (C : CochainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) : LinearMap.ker (cochainDegreeShortComplex C n).g.hom →ₗ[ℚ] C.homology n :=
  (cochainDegreeHomologyIso C n).inv.hom.comp (shortComplexHomologyClass (cochainDegreeShortComplex C n))

theorem cochainClass_surjective (C : CochainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) : Function.Surjective (cochainClass C n) :=
  (cochainDegreeHomologyIso C n).symm.toLinearEquiv.surjective.comp (shortComplexHomologyClass_surjective _)

set_option backward.isDefEq.respectTransparency false in
lemma cochainClass_zero_iff_boundary (C : CochainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) (z : LinearMap.ker (cochainDegreeShortComplex C n).g.hom) :
    cochainClass C n z = 0 ↔ ∃ c : C.X (n-1), C.d (n-1) n c = z.1 := by
  change (cochainDegreeHomologyIso C n).symm.toLinearEquiv (shortComplexHomologyClass (cochainDegreeShortComplex C n) z) = 0 ↔ _
  rw [←map_zero (cochainDegreeHomologyIso C n).symm.toLinearEquiv,(cochainDegreeHomologyIso C n).symm.toLinearEquiv.injective.eq_iff]
  exact shortComplexHomologyClass_zero_iff_boundary (cochainDegreeShortComplex C n) z

set_option backward.isDefEq.respectTransparency false in
lemma cochainClass_natural {C D : CochainComplex (ModuleCat.{u} ℚ) ℕ} (f : C ⟶ D) (n : ℕ)
    (z : LinearMap.ker (cochainDegreeShortComplex C n).g.hom) :
    HomologicalComplex.homologyMap f n (cochainClass C n z) =
      cochainClass D n (shortComplexCycleMap ((shortComplexFunctor' _ _ (n-1) n (n+1)).map f) z) := by
  apply (cochainDegreeHomologyIso D n).toLinearEquiv.injective
  have he := ConcreteCategory.congr_hom (cochainDegreeHomologyIso_natural f n) (cochainClass C n z)
  change (cochainDegreeHomologyIso D n).hom (HomologicalComplex.homologyMap f n (cochainClass C n z)) =
    (ShortComplex.homologyMap ((shortComplexFunctor' _ _ (n-1) n (n+1)).map f)) ((cochainDegreeHomologyIso C n).hom (cochainClass C n z)) at he
  have hc (E : CochainComplex (ModuleCat.{u} ℚ) ℕ) (a : LinearMap.ker (cochainDegreeShortComplex E n).g.hom) :
      (cochainDegreeHomologyIso E n).hom (cochainClass E n a) = shortComplexHomologyClass (cochainDegreeShortComplex E n) a :=
    ConcreteCategory.congr_hom (cochainDegreeHomologyIso E n).inv_hom_id _
  rw [hc] at he
  have hn := shortComplexHomologyClass_natural ((shortComplexFunctor' _ _ (n-1) n (n+1)).map f) z
  change (ShortComplex.homologyMap ((shortComplexFunctor' _ _ (n-1) n (n+1)).map f)) (shortComplexHomologyClass (cochainDegreeShortComplex C n) z) = _ at hn
  rw [hn] at he
  change _ = (cochainDegreeHomologyIso D n).hom (cochainClass D n _)
  rw [hc]
  exact he

def relativeSupportCochainMap (K L : Set X) (h : K ⊆ L) : relativeCochainComplex Kᶜ ⟶ relativeCochainComplex Lᶜ :=
  dualRationalChainMap (relativePairComplexMap (𝟙 X) Lᶜ Kᶜ (Set.compl_subset_compl.mpr h))

set_option backward.isDefEq.respectTransparency false in
lemma relativeSupportCochainMap_inclusion (K L : Set X) (h : K ⊆ L) :
    relativeSupportCochainMap K L h ≫ relativeCochainInclusion Lᶜ = relativeCochainInclusion Kᶜ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual ℚ (relativeSingularDegree Kᶜ n) at φ
  apply LinearMap.ext
  intro c
  change relativeCochainInclusionDegree Lᶜ n ((relativePairDegreeMap (𝟙 X) Lᶜ Kᶜ n).dualMap φ) c = relativeCochainInclusionDegree Kᶜ n φ c
  change φ (relativePairDegreeMap (𝟙 X) Lᶜ Kᶜ n (relativeSingularProject Lᶜ n (simpChainToFree (TopCat.toSSet.obj X) n c))) = _
  have hm : Set.MapsTo (𝟙 X) Lᶜ Kᶜ := Set.compl_subset_compl.mpr h
  rw [relativePairDegreeMap_project (𝟙 X) Lᶜ Kᶜ hm,TopCat.toSSet.map_id,freeSimplicialMap_eq_mapDomain]
  change φ (relativeSingularProject Kᶜ n (Finsupp.mapDomain id (simpChainToFree (TopCat.toSSet.obj X) n c))) = _
  rw [Finsupp.mapDomain_id]
  rfl

lemma relativeSupportCochainMap_compatible (K L : Set X) (hK : IsCompact K) (hL : IsCompact L) (h : K ⊆ L) :
    relativeSupportCochainMap K L h ≫ compactRelativeCochainMap L hL = compactRelativeCochainMap K hK := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (congrArg (fun f : relativeCochainComplex Kᶜ ⟶ rationalCochainComplex X => f.f n) (relativeSupportCochainMap_inclusion K L h)) φ

set_option backward.isDefEq.respectTransparency false in
theorem compactRelativeCohomology_eventually_zero (K : Set X) (hK : IsCompact K) (n : ℕ) (a : relativeCohomology Kᶜ n)
    (ha : compactRelativeCohomologyMap K hK n a = 0) :
    ∃ (L : Set X), IsCompact L ∧ ∃ h : K ⊆ L, HomologicalComplex.homologyMap (relativeSupportCochainMap K L h) n a = 0 := by
  obtain ⟨φ,rfl⟩ := cochainClass_surjective (relativeCochainComplex Kᶜ) n a
  change HomologicalComplex.homologyMap (compactRelativeCochainMap K hK) n (cochainClass (relativeCochainComplex Kᶜ) n φ) = 0 at ha
  rw [cochainClass_natural,cochainClass_zero_iff_boundary] at ha
  obtain ⟨η,hη⟩ := ha
  have hcompact : HasCompactCochainSupport X (n-1) η.1 := η.2
  obtain ⟨J,hJ,hηrel⟩ := hcompact
  let L := K ∪ J
  have hKL : K ⊆ L := Set.subset_union_left
  have hJL : J ⊆ L := Set.subset_union_right
  have hηrel' : IsRelativeCochain Lᶜ (n-1) η.1 := relativeCochain_mono (Set.compl_subset_compl.mpr hJL) (n-1) η.1 hηrel
  let η' := relativeCochainRestrictionDegree Lᶜ (n-1) η.1
  refine ⟨L,hK.union hJ,hKL,?_⟩
  rw [cochainClass_natural,cochainClass_zero_iff_boundary]
  refine ⟨η',?_⟩
  apply relativeCochainInclusionDegree_injective Lᶜ n
  have he := ConcreteCategory.congr_hom ((relativeCochainInclusion Lᶜ).comm (n-1) n) η'
  change (rationalCochainComplex X).d (n-1) n (relativeCochainInclusionDegree Lᶜ (n-1) η') =
    relativeCochainInclusionDegree Lᶜ n ((relativeCochainComplex Lᶜ).d (n-1) n η') at he
  rw [relativeCochainInclusionRestriction _ _ _ hηrel'] at he
  have hn : (rationalCochainComplex X).d (n-1) n η.1 = relativeCochainInclusionDegree Kᶜ n φ.1 := by
    have hh := ConcreteCategory.congr_hom ((compactlySupportedCochainInclusion X).comm (n-1) n) η
    change (rationalCochainComplex X).d (n-1) n η.1 = ((compactlySupportedCochainComplex X).d (n-1) n η).1 at hh
    rw [hη] at hh
    exact hh
  have hm := ConcreteCategory.congr_hom (congrArg (fun f : relativeCochainComplex Kᶜ ⟶ rationalCochainComplex X => f.f n) (relativeSupportCochainMap_inclusion K L hKL)) φ.1
  change relativeCochainInclusionDegree Lᶜ n ((relativeSupportCochainMap K L hKL).f n φ.1) = relativeCochainInclusionDegree Kᶜ n φ.1 at hm
  exact he.symm.trans (hn.trans hm.symm)

end Novikov
