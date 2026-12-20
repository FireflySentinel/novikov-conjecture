module

public import Novikov.MayerVietorisHomology
public import Novikov.EuclideanLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def singularSubspaceInclusion {A B : Set X} (h : A ⊆ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion h,continuous_subtype_val.subtype_mk (fun x => h x.property)⟩

lemma singularSubspaceInclusion_comp {A B : Set X} (h : A ⊆ B) : singularSubspaceInclusion h ≫ singularSubspaceIncl B = singularSubspaceIncl A := rfl

def insideChainInclusion {A B : Set X} (h : A ⊆ B) : insideChainComplex A ⟶ insideChainComplex B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (Submodule.inclusion (show insideChainDegree A n ≤ insideChainDegree B n from fun c hc =>
    (Finsupp.mem_supported ℚ c).mpr (fun s hs => ((Finsupp.mem_supported ℚ c).mp hc hs).trans h)))) (by
      intro n
      rw [insideChainComplex_d,insideChainComplex_d]
      rfl)

set_option backward.isDefEq.respectTransparency false in
lemma singularSubspaceInsideIso_natural {A B : Set X} (h : A ⊆ B) :
    freeSimplicialComplexMap (TopCat.toSSet.map (singularSubspaceInclusion h)) ≫ (singularSubspaceInsideIso B).hom =
      (singularSubspaceInsideIso A).hom ≫ insideChainInclusion h := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl B)) n
    (freeSimplicialMap (TopCat.toSSet.map (singularSubspaceInclusion h)) n c) = freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) n c
  rw [←freeSimplicialMap_comp,←Functor.map_comp,singularSubspaceInclusion_comp]

set_option backward.isDefEq.respectTransparency false in
lemma mayerVietorisSubspaceHomologyIso_natural {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    HomologicalComplex.homologyMap (insideChainInclusion h) n ≫ (mayerVietorisSubspaceHomologyIso B n).hom =
      (mayerVietorisSubspaceHomologyIso A n).hom ≫ ModuleCat.ofHom (rationalHomologyMap (singularSubspaceInclusion h) n) := by
  let eA := singularSubspaceInsideIso A
  let eB := singularSubspaceInsideIso B
  let f := freeSimplicialComplexMap (TopCat.toSSet.map (singularSubspaceInclusion h))
  have he : insideChainInclusion h ≫ eB.inv = eA.inv ≫ f := by
    rw [←cancel_mono eB.hom,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,singularSubspaceInsideIso_natural h,
      ←Category.assoc,Iso.inv_hom_id,Category.id_comp]
  have ha (S : Set X) : (mayerVietorisSubspaceHomologyIso S n).hom = HomologicalComplex.homologyMap (singularSubspaceInsideIso S).inv n ≫ (freeSingularHomologyIso (TopCat.of S) n).hom := by
    change HomologicalComplex.homologyMap ((singularSubspaceInsideIso S).inv ≫ (simpChainFreeComplexIso (TopCat.toSSet.obj (TopCat.of S))).inv) n = _
    rw [HomologicalComplex.homologyMap_comp]
    rfl
  rw [ha A,ha B,←Category.assoc,←HomologicalComplex.homologyMap_comp,he,HomologicalComplex.homologyMap_comp,Category.assoc,
    freeSingularHomologyIso_natural (singularSubspaceInclusion h) n,←Category.assoc]

lemma insideInterChainMap_fst (U V : Set X) : insideInterChainMap U V ≫ pairInsideFst U V =
    insideChainInclusion (show U∩V ⊆ U by exact Set.inter_subset_left) := by
  ext n : 1
  rfl

lemma insideInterChainMap_snd (U V : Set X) : insideInterChainMap U V ≫ pairInsideSnd U V =
    -(insideChainInclusion (show U∩V ⊆ V by exact Set.inter_subset_right)) := by
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem mayerVietorisFirst_fst (U V : Set X) (n : ℕ) : mayerVietorisFirst U V n ≫ biprod.fst =
    ModuleCat.ofHom (rationalHomologyMap (singularSubspaceInclusion (show U∩V ⊆ U by exact Set.inter_subset_left)) n) := by
  simp only [mayerVietorisFirst,mayerVietorisSumHomologyIso,Iso.trans_hom,Category.assoc,biprod.mapIso,biprod.map_fst,
    pairInsideHomologyIso,biprod.lift_fst_assoc]
  rw [←Category.assoc (HomologicalComplex.homologyMap (insideInterChainMap U V) n),←HomologicalComplex.homologyMap_comp,insideInterChainMap_fst]
  change (mayerVietorisSubspaceHomologyIso (U∩V) n).inv ≫ _ ≫ (mayerVietorisSubspaceHomologyIso U n).hom = _
  rw [mayerVietorisSubspaceHomologyIso_natural,Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem mayerVietorisFirst_snd (U V : Set X) (n : ℕ) : mayerVietorisFirst U V n ≫ biprod.snd =
    ModuleCat.ofHom (-(rationalHomologyMap (singularSubspaceInclusion (show U∩V ⊆ V by exact Set.inter_subset_right)) n)) := by
  simp only [mayerVietorisFirst,mayerVietorisSumHomologyIso,Iso.trans_hom,Category.assoc,biprod.mapIso,biprod.map_snd,pairInsideHomologyIso,biprod.lift_snd_assoc]
  rw [←Category.assoc (HomologicalComplex.homologyMap (insideInterChainMap U V) n),←HomologicalComplex.homologyMap_comp,insideInterChainMap_snd,
    HomologicalComplex.homologyMap_neg,Preadditive.neg_comp,Preadditive.comp_neg]
  rw [mayerVietorisSubspaceHomologyIso_natural,Iso.inv_hom_id_assoc]
  rfl

def insideChainAmbientInclusion (U : Set X) : insideChainComplex U ⟶ freeSimplicialComplex (TopCat.toSSet.obj X) :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (insideChainDegree U n).subtype) (by
    intro n
    rw [insideChainComplex_d,freeSimplicialComplex_d]
    rfl)

lemma singularSubspaceInsideIso_ambient (U : Set X) : (singularSubspaceInsideIso U).hom ≫ insideChainAmbientInclusion U =
    freeSimplicialComplexMap (TopCat.toSSet.map (singularSubspaceIncl U)) := by
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma mayerVietorisSubspaceHomologyIso_ambient (U : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (insideChainAmbientInclusion U) n ≫ (freeSingularHomologyIso X n).hom =
      (mayerVietorisSubspaceHomologyIso U n).hom ≫ ModuleCat.ofHom (rationalHomologyMap (singularSubspaceIncl U) n) := by
  have he : insideChainAmbientInclusion U = (singularSubspaceInsideIso U).inv ≫ freeSimplicialComplexMap (TopCat.toSSet.map (singularSubspaceIncl U)) := by
    rw [←cancel_epi (singularSubspaceInsideIso U).hom,Iso.hom_inv_id_assoc,singularSubspaceInsideIso_ambient]
  have ha : (mayerVietorisSubspaceHomologyIso U n).hom = HomologicalComplex.homologyMap (singularSubspaceInsideIso U).inv n ≫ (freeSingularHomologyIso (TopCat.of U) n).hom := by
    change HomologicalComplex.homologyMap ((singularSubspaceInsideIso U).inv ≫ (simpChainFreeComplexIso (TopCat.toSSet.obj (TopCat.of U))).inv) n = _
    rw [HomologicalComplex.homologyMap_comp]
    rfl
  rw [ha,he,HomologicalComplex.homologyMap_comp,Category.assoc,freeSingularHomologyIso_natural,←Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma pairInsideInl_ambient (U V : Set X) : pairInsideInl U V ≫ insideUnionChainMap U V ≫ smallSingularInclusion (twoOpenCover U V) = insideChainAmbientInclusion U := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change c.1 + 0 = c.1
  exact add_zero _

set_option backward.isDefEq.respectTransparency false in
lemma pairInsideInr_ambient (U V : Set X) : pairInsideInr U V ≫ insideUnionChainMap U V ≫ smallSingularInclusion (twoOpenCover U V) = insideChainAmbientInclusion V := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change 0 + c.1 = c.1
  exact zero_add _

set_option backward.isDefEq.respectTransparency false in
theorem mayerVietorisSecond_inl (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ) (n : ℕ) :
    biprod.inl ≫ mayerVietorisSecond U V hU hV hcov n = ModuleCat.ofHom (rationalHomologyMap (singularSubspaceIncl U) n) := by
  simp only [mayerVietorisSecond,mayerVietorisSumHomologyIso,Iso.trans_inv,biprod.mapIso,biprod.inl_map_assoc,Category.assoc,
    pairInsideHomologyIso,biprod.inl_desc_assoc]
  change (mayerVietorisSubspaceHomologyIso U n).inv ≫ _ ≫ _ ≫
    HomologicalComplex.homologyMap (smallSingularInclusion (twoOpenCover U V)) n ≫ (freeSingularHomologyIso X n).hom = _
  rw [←Category.assoc (HomologicalComplex.homologyMap (insideUnionChainMap U V) n),←HomologicalComplex.homologyMap_comp,
    ←Category.assoc (HomologicalComplex.homologyMap (pairInsideInl U V) n),←HomologicalComplex.homologyMap_comp,pairInsideInl_ambient,
    mayerVietorisSubspaceHomologyIso_ambient,Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem mayerVietorisSecond_inr (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ) (n : ℕ) :
    biprod.inr ≫ mayerVietorisSecond U V hU hV hcov n = ModuleCat.ofHom (rationalHomologyMap (singularSubspaceIncl V) n) := by
  simp only [mayerVietorisSecond,mayerVietorisSumHomologyIso,Iso.trans_inv,biprod.mapIso,biprod.inr_map_assoc,Category.assoc,
    pairInsideHomologyIso,biprod.inr_desc_assoc]
  change (mayerVietorisSubspaceHomologyIso V n).inv ≫ _ ≫ _ ≫
    HomologicalComplex.homologyMap (smallSingularInclusion (twoOpenCover U V)) n ≫ (freeSingularHomologyIso X n).hom = _
  rw [←Category.assoc (HomologicalComplex.homologyMap (insideUnionChainMap U V) n),←HomologicalComplex.homologyMap_comp,
    ←Category.assoc (HomologicalComplex.homologyMap (pairInsideInr U V) n),←HomologicalComplex.homologyMap_comp,pairInsideInr_ambient,
    mayerVietorisSubspaceHomologyIso_ambient,Iso.inv_hom_id_assoc]

end Novikov
