module

public import Novikov.ChainClassNaturality
public import Novikov.DirectedModuleFunctor
public import Novikov.MayerVietorisTransition

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}} {ι : Type v} [Preorder ι]

lemma singularSimplexRange_isCompact (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    IsCompact (singularSimplexRange X n s) :=
  isCompact_range (X.toSSetObjEquiv (op ⦋n⦌) s).continuous

lemma singularChainRanges_isCompact (X : TopCat.{u}) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    IsCompact (⋃ s ∈ c.support, singularSimplexRange X n s) :=
  c.support.isCompact_biUnion (fun s _ => singularSimplexRange_isCompact X n s)

theorem singularChainSubmodule_directed_cover [Nonempty ι] [IsDirectedOrder ι] (U : ι → Set X) (hmono : Monotone U)
    (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    ∃ i, c ∈ (singularChainSubmodule (U i)).degree n := by
  have hd : Directed (· ⊆ ·) U := hmono.directed_le
  obtain ⟨i,hi⟩ := (singularChainRanges_isCompact X n c).elim_directed_cover U hU ((Set.subset_univ _).trans hcov) hd
  refine ⟨i,(Finsupp.mem_supported ℚ c).mpr ?_⟩
  intro s hs x hx
  exact hi (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,hx⟩⟩)

set_option backward.isDefEq.respectTransparency false in
def singularSupportChainFunctor (U : ι → Set X) (hU : Monotone U) : ι ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ where
  obj i := (singularChainSubmodule (U i)).subcomplex
  map f := ChainSubmodule.subcomplexMap _ _ (singularChainSubmodule_mono (hU (leOfHom f)))
  map_id i := by
    ext n : 1
    rfl
  map_comp f g := by
    ext n : 1
    rfl

abbrev singularSupportHomologyFunctor (U : ι → Set X) (hU : Monotone U) (n : ℕ) : ι ⥤ ModuleCat.{u} ℚ :=
  singularSupportChainFunctor U hU ⋙ homologyFunctor _ _ n

set_option backward.isDefEq.respectTransparency false in
def singularSupportHomologyColimitMap (U : ι → Set X) (hU : Monotone U) (n : ℕ) :
    moduleFunctorDirectLimit (singularSupportHomologyFunctor U hU n) →ₗ[ℚ] (freeSimplicialComplex (TopCat.toSSet.obj X)).homology n :=
  Module.DirectLimit.lift ℚ ι _ (moduleFunctorTransition (singularSupportHomologyFunctor U hU n))
    (fun i => (HomologicalComplex.homologyMap (singularChainSubmodule (U i)).subcomplexInclusion n).hom) (by
      intro i j hij a
      have h := congrArg (fun α => HomologicalComplex.homologyMap α n) (ChainSubmodule.subcomplexMap_inclusion
        (singularChainSubmodule (U i)) (singularChainSubmodule (U j)) (singularChainSubmodule_mono (hU hij)))
      rw [HomologicalComplex.homologyMap_comp] at h
      exact ConcreteCategory.congr_hom h a)

lemma singularSupportHomologyColimitMap_of (U : ι → Set X) (hU : Monotone U) (n : ℕ) (i : ι) (a : (singularSupportHomologyFunctor U hU n).obj i) :
    singularSupportHomologyColimitMap U hU n (Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition (singularSupportHomologyFunctor U hU n)) i a) =
      HomologicalComplex.homologyMap (singularChainSubmodule (U i)).subcomplexInclusion n a := Module.DirectLimit.lift_of _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem singularSupportHomologyColimitMap_bijective [Nonempty ι] [IsDirectedOrder ι] (U : ι → Set X) (hmono : Monotone U)
    (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i) (n : ℕ) :
    Function.Bijective (singularSupportHomologyColimitMap U hmono n) := by
  let F := singularSupportHomologyFunctor U hmono n
  let C := freeSimplicialComplex (TopCat.toSSet.obj X)
  let P := fun i => singularChainSubmodule (U i)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨i,b,rfl⟩ := Module.DirectLimit.exists_of (f := moduleFunctorTransition F) a
    obtain ⟨c,rfl⟩ := chainClass_surjective (P i).subcomplex n b
    have hzero : HomologicalComplex.homologyMap (P i).subcomplexInclusion n (chainClass (P i).subcomplex n c) = 0 :=
      (singularSupportHomologyColimitMap_of U hmono n i _).symm.trans ha
    rw [chainClass_natural] at hzero
    obtain ⟨w,hw⟩ := (chainClass_zero_iff_boundary C n _).mp hzero
    obtain ⟨j,hj⟩ := singularChainSubmodule_directed_cover U hmono hU hcov (n+1) w
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    have hwk : w ∈ (P k).degree (n+1) := singularChainSubmodule_mono (hmono hjk) (n+1) hj
    have hz : moduleFunctorTransition F i k hik (chainClass (P i).subcomplex n c) = 0 := by
      change HomologicalComplex.homologyMap ((P i).subcomplexMap (P k) (singularChainSubmodule_mono (hmono hik))) n (chainClass (P i).subcomplex n c) = 0
      rw [chainClass_natural,chainClass_zero_iff_boundary]
      refine ⟨⟨w,hwk⟩,?_⟩
      apply Subtype.ext
      rw [ChainSubmodule.subcomplex_d]
      exact hw
    rw [←Module.DirectLimit.of_f (hij := hik),hz,map_zero]
  · intro a
    obtain ⟨z,rfl⟩ := chainClass_surjective C n a
    obtain ⟨i,hi⟩ := singularChainSubmodule_directed_cover U hmono hU hcov n z.1
    let c : LinearMap.ker (chainDegreeShortComplex (P i).subcomplex n).g.hom := ⟨⟨z.1,hi⟩,LinearMap.mem_ker.mpr (by
      apply Subtype.ext
      cases n with
      | zero =>
        change (((P i).subcomplex.d 0 0) (⟨z.1,hi⟩ : (P i).subcomplex.X 0)).1 = 0
        rw [(P i).subcomplex.shape _ _ (by simp)]
        rfl
      | succ n =>
        change (((P i).subcomplex.d (n+1) n) (⟨z.1,hi⟩ : (P i).subcomplex.X (n+1))).1 = 0
        rw [ChainSubmodule.subcomplex_d]
        exact LinearMap.mem_ker.mp z.2)⟩
    refine ⟨Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition F) i (chainClass (P i).subcomplex n c),?_⟩
    have h := singularSupportHomologyColimitMap_of U hmono n i (chainClass (P i).subcomplex n c)
    change _ = HomologicalComplex.homologyMap (P i).subcomplexInclusion n (chainClass (P i).subcomplex n c) at h
    rw [h,chainClass_natural]
    congr 1

def singularSupportHomologyColimitEquiv [Nonempty ι] [IsDirectedOrder ι] (U : ι → Set X) (hmono : Monotone U)
    (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i) (n : ℕ) :
    moduleFunctorDirectLimit (singularSupportHomologyFunctor U hmono n) ≃ₗ[ℚ] (freeSimplicialComplex (TopCat.toSSet.obj X)).homology n :=
  LinearEquiv.ofBijective (singularSupportHomologyColimitMap U hmono n) (singularSupportHomologyColimitMap_bijective U hmono hU hcov n)

end Novikov
