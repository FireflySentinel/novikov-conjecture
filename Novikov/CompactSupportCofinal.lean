module

public import Novikov.CompactSupportOpenNaturality
public import Novikov.DirectedModuleFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma relativeSupportCochainMap_id (K : Set X) : relativeSupportCochainMap K K Set.Subset.rfl = 𝟙 _ := by
  unfold relativeSupportCochainMap
  rw [relativePairComplexMap_id]
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeSupportCochainMap_comp {K L J : Set X} (hKL : K ⊆ L) (hLJ : L ⊆ J) :
    relativeSupportCochainMap K L hKL ≫ relativeSupportCochainMap L J hLJ = relativeSupportCochainMap K J (hKL.trans hLJ) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro c
  change φ (relativePairDegreeMap (𝟙 X) Lᶜ Kᶜ n (relativePairDegreeMap (𝟙 X) Jᶜ Lᶜ n c)) =
    φ (relativePairDegreeMap (𝟙 X) Jᶜ Kᶜ n c)
  rw [←basisProjection_retract (singularInside Jᶜ n) c,
    relativePairDegreeMap_id_project Jᶜ Lᶜ (Set.compl_subset_compl.mpr hLJ),
    relativePairDegreeMap_id_project Lᶜ Kᶜ (Set.compl_subset_compl.mpr hKL),
    relativePairDegreeMap_id_project Jᶜ Kᶜ (Set.compl_subset_compl.mpr (hKL.trans hLJ))]

variable {ι : Type v} [Preorder ι]

set_option backward.isDefEq.respectTransparency false in
def compactSupportCohomologyFunctor (K : ι → Compacts X) (hK : Monotone K) (n : ℕ) : ι ⥤ ModuleCat.{u} ℚ where
  obj i := relativeCohomology ((K i : Set X)ᶜ) n
  map f := HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (K _ : Set X) (K _ : Set X) (hK (leOfHom f))) n
  map_id i := by rw [relativeSupportCochainMap_id,HomologicalComplex.homologyMap_id]
  map_comp f g := by rw [←HomologicalComplex.homologyMap_comp,relativeSupportCochainMap_comp]

set_option backward.isDefEq.respectTransparency false in
def compactSupportCofinalMap (K : ι → Compacts X) (hK : Monotone K) (n : ℕ) :
    moduleFunctorDirectLimit (compactSupportCohomologyFunctor K hK n) →ₗ[ℚ] compactlySupportedCohomology X n :=
  Module.DirectLimit.lift ℚ ι _ (moduleFunctorTransition (compactSupportCohomologyFunctor K hK n))
    (fun i => (compactRelativeCohomologyMap (X := X) (K i : Set X) (K i).isCompact n).hom) (by
      intro i j hij a
      have he := congrArg (fun f => HomologicalComplex.homologyMap f n) (relativeSupportCochainMap_compatible (X := X) (K i : Set X) (K j : Set X)
        (K i).isCompact (K j).isCompact (hK hij))
      rw [HomologicalComplex.homologyMap_comp] at he
      exact ConcreteCategory.congr_hom he a)

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportCofinalMap_of (K : ι → Compacts X) (hK : Monotone K) (n : ℕ) (i : ι) (a : relativeCohomology ((K i : Set X)ᶜ) n) :
    compactSupportCofinalMap K hK n (Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition (compactSupportCohomologyFunctor K hK n)) i a) =
      compactRelativeCohomologyMap (X := X) (K i : Set X) (K i).isCompact n a :=
  Module.DirectLimit.lift_of _ _ _

variable [IsDirectedOrder ι]

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportCofinalMap_bijective (K : ι → Compacts X) (hK : Monotone K) (hcof : ∀ J : Compacts X, ∃ i, J ≤ K i) (n : ℕ) :
    Function.Bijective (compactSupportCofinalMap K hK n) := by
  let F := compactSupportCohomologyFunctor K hK n
  let : Nonempty ι := ⟨(hcof ⊥).choose⟩
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨i,b,rfl⟩ := Module.DirectLimit.exists_of (f := moduleFunctorTransition F) a
    have hb : compactRelativeCohomologyMap (X := X) (K i : Set X) (K i).isCompact n b = 0 :=
      (compactSupportCofinalMap_of K hK n i b).symm.trans ha
    obtain ⟨J,hJ,hKJ,hbJ⟩ := compactRelativeCohomology_eventually_zero (K i : Set X) (K i).isCompact n b hb
    obtain ⟨j,hj⟩ := hcof ⟨J,hJ⟩
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    have hJK : J ⊆ (K k : Set X) := hj.trans (hK hjk)
    have hzero : moduleFunctorTransition F i k hik b = 0 := by
      change HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (K i : Set X) (K k : Set X) (hK hik)) n b = 0
      rw [←relativeSupportCochainMap_comp hKJ hJK,HomologicalComplex.homologyMap_comp,CategoryTheory.comp_apply,hbJ,map_zero]
    rw [←Module.DirectLimit.of_f (hij := hik),hzero,map_zero]
  · intro a
    obtain ⟨J,hJ,b,hb⟩ := compactlySupportedCohomology_relative_surjective X n a
    obtain ⟨i,hi⟩ := hcof ⟨J,hJ⟩
    refine ⟨Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition F) i
      (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) J (K i : Set X) hi) n b),?_⟩
    rw [compactSupportCofinalMap_of K hK n i]
    have he := congrArg (fun f => HomologicalComplex.homologyMap f n) (relativeSupportCochainMap_compatible (X := X) J (K i : Set X) hJ (K i).isCompact hi)
    rw [HomologicalComplex.homologyMap_comp] at he
    exact (ConcreteCategory.congr_hom he b).trans hb

def compactSupportCofinalEquiv (K : ι → Compacts X) (hK : Monotone K) (hcof : ∀ J : Compacts X, ∃ i, J ≤ K i) (n : ℕ) :
    moduleFunctorDirectLimit (compactSupportCohomologyFunctor K hK n) ≃ₗ[ℚ] compactlySupportedCohomology X n :=
  LinearEquiv.ofBijective (compactSupportCofinalMap K hK n) (compactSupportCofinalMap_bijective K hK hcof n)

end Novikov
