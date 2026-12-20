module

public import Novikov.SingularDirectedCover
public import Novikov.MayerVietorisInclusions

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}} {ι : Type v} [Preorder ι]

set_option backward.isDefEq.respectTransparency false in
lemma insideSingularSubcomplex_eq (A : Set X) : (singularChainSubmodule A).subcomplex = insideChainComplex A := by
  apply HomologicalComplex.ext (C₁ := (singularChainSubmodule A).subcomplex) (C₂ := insideChainComplex A) rfl
  intro i n hi
  have he : i=n+1 := hi.symm
  subst i
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
  rw [ChainSubmodule.subcomplex_d,insideChainComplex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (freeSimplicialComplex_d (TopCat.toSSet.obj X) n) c.1

def insideSingularSubcomplexIso (A : Set X) : (singularChainSubmodule A).subcomplex ≅ insideChainComplex A :=
  eqToIso (insideSingularSubcomplex_eq A)

set_option backward.isDefEq.respectTransparency false in
lemma insideSingularSubcomplexIso_inclusion (A : Set X) : (insideSingularSubcomplexIso A).hom ≫ insideChainAmbientInclusion A =
    (singularChainSubmodule A).subcomplexInclusion := by
  ext n : 1
  simp only [insideSingularSubcomplexIso,CategoryTheory.eqToIso.hom,HomologicalComplex.comp_f,HomologicalComplex.eqToHom_f,eqToHom_refl,Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma insideSingularSubcomplexIso_natural {A B : Set X} (h : A ⊆ B) :
    (singularChainSubmodule A).subcomplexMap (singularChainSubmodule B) (singularChainSubmodule_mono h) ≫ (insideSingularSubcomplexIso B).hom =
      (insideSingularSubcomplexIso A).hom ≫ insideChainInclusion h := by
  ext n : 1
  simp only [insideSingularSubcomplexIso,CategoryTheory.eqToIso.hom,HomologicalComplex.comp_f,HomologicalComplex.eqToHom_f,eqToHom_refl,Category.id_comp,Category.comp_id]
  rfl

def singularSubcomplexHomologyIso (A : Set X) (n : ℕ) : (singularChainSubmodule A).subcomplex.homology n ≅ rationalHomology (TopCat.of A) n :=
  (homologyFunctor _ _ n).mapIso (insideSingularSubcomplexIso A) ≪≫ mayerVietorisSubspaceHomologyIso A n

set_option backward.isDefEq.respectTransparency false in
lemma singularSubcomplexHomologyIso_ambient (A : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (singularChainSubmodule A).subcomplexInclusion n ≫ (freeSingularHomologyIso X n).hom =
      (singularSubcomplexHomologyIso A n).hom ≫ ModuleCat.ofHom (rationalHomologyMap (singularSubspaceIncl A) n) := by
  simp only [singularSubcomplexHomologyIso,Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
  change _ = HomologicalComplex.homologyMap (insideSingularSubcomplexIso A).hom n ≫
    (mayerVietorisSubspaceHomologyIso A n).hom ≫ ModuleCat.ofHom (rationalHomologyMap (singularSubspaceIncl A) n)
  rw [←mayerVietorisSubspaceHomologyIso_ambient A n,←Category.assoc,←HomologicalComplex.homologyMap_comp,insideSingularSubcomplexIso_inclusion]

set_option backward.isDefEq.respectTransparency false in
lemma singularSubcomplexHomologyIso_natural {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    HomologicalComplex.homologyMap ((singularChainSubmodule A).subcomplexMap (singularChainSubmodule B) (singularChainSubmodule_mono h)) n ≫ (singularSubcomplexHomologyIso B n).hom =
      (singularSubcomplexHomologyIso A n).hom ≫ ModuleCat.ofHom (rationalHomologyMap (singularSubspaceInclusion h) n) := by
  simp only [singularSubcomplexHomologyIso,Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
  change HomologicalComplex.homologyMap ((singularChainSubmodule A).subcomplexMap (singularChainSubmodule B) (singularChainSubmodule_mono h)) n ≫
    HomologicalComplex.homologyMap (insideSingularSubcomplexIso B).hom n ≫ (mayerVietorisSubspaceHomologyIso B n).hom =
    HomologicalComplex.homologyMap (insideSingularSubcomplexIso A).hom n ≫ (mayerVietorisSubspaceHomologyIso A n).hom ≫
      ModuleCat.ofHom (rationalHomologyMap (singularSubspaceInclusion h) n)
  rw [←mayerVietorisSubspaceHomologyIso_natural h n,←Category.assoc,←HomologicalComplex.homologyMap_comp,
    insideSingularSubcomplexIso_natural h,HomologicalComplex.homologyMap_comp,Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem rationalHomology_directed_surjective [Nonempty ι] [IsDirectedOrder ι] (U : ι → Set X) (hmono : Monotone U)
    (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i) (n : ℕ) (a : rationalHomology X n) :
    ∃ (i : ι) (b : rationalHomology (TopCat.of (U i)) n), rationalHomologyMap (singularSubspaceIncl (U i)) n b = a := by
  let E := freeSingularHomologyIso X n
  obtain ⟨x,hx⟩ := (singularSupportHomologyColimitMap_bijective U hmono hU hcov n).2 (E.inv a)
  obtain ⟨i,b,rfl⟩ := Module.DirectLimit.exists_of (f := moduleFunctorTransition (singularSupportHomologyFunctor U hmono n)) x
  refine ⟨i,(singularSubcomplexHomologyIso (U i) n).hom b,?_⟩
  rw [singularSupportHomologyColimitMap_of] at hx
  have he := ConcreteCategory.congr_hom (singularSubcomplexHomologyIso_ambient (U i) n) b
  change E.hom (HomologicalComplex.homologyMap (singularChainSubmodule (U i)).subcomplexInclusion n b) = _ at he
  rw [hx,show E.hom (E.inv a) = a from ConcreteCategory.congr_hom E.inv_hom_id a] at he
  exact he.symm

set_option backward.isDefEq.respectTransparency false in
theorem rationalHomology_directed_eventually_zero [Nonempty ι] [IsDirectedOrder ι] (U : ι → Set X) (hmono : Monotone U)
    (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i) (n : ℕ) (i : ι) (a : rationalHomology (TopCat.of (U i)) n)
    (ha : rationalHomologyMap (singularSubspaceIncl (U i)) n a = 0) :
    ∃ (j : ι) (hij : i ≤ j), rationalHomologyMap (singularSubspaceInclusion (hmono hij)) n a = 0 := by
  let E := singularSubcomplexHomologyIso (U i) n
  let b := E.inv a
  let F := singularSupportHomologyFunctor U hmono n
  let z := Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition F) i b
  have hz : singularSupportHomologyColimitMap U hmono n z = 0 := by
    rw [singularSupportHomologyColimitMap_of]
    apply (freeSingularHomologyIso X n).toLinearEquiv.injective
    have he := ConcreteCategory.congr_hom (singularSubcomplexHomologyIso_ambient (U i) n) b
    change (freeSingularHomologyIso X n).hom (HomologicalComplex.homologyMap (singularChainSubmodule (U i)).subcomplexInclusion n b) =
      rationalHomologyMap (singularSubspaceIncl (U i)) n (E.hom b) at he
    rw [show E.hom b = a from ConcreteCategory.congr_hom E.inv_hom_id a,ha] at he
    exact he.trans (map_zero (freeSingularHomologyIso X n).toLinearEquiv).symm
  have hzero : z=0 := (singularSupportHomologyColimitMap_bijective U hmono hU hcov n).1 (hz.trans (map_zero _).symm)
  obtain ⟨j,hij,hj⟩ := Module.DirectLimit.of.zero_exact (f := moduleFunctorTransition F) hzero
  refine ⟨j,hij,?_⟩
  have h := ConcreteCategory.congr_hom (singularSubcomplexHomologyIso_natural (hmono hij) n) b
  change (singularSubcomplexHomologyIso (U j) n).hom (moduleFunctorTransition F i j hij b) = rationalHomologyMap (singularSubspaceInclusion (hmono hij)) n (E.hom b) at h
  rw [hj,map_zero,show E.hom b = a from ConcreteCategory.congr_hom E.inv_hom_id a] at h
  exact h.symm

end Novikov
