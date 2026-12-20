module

public import Novikov.ChainQuotientMayerVietoris
public import Novikov.MayerVietorisHomology
public import Novikov.CompactSupportExcision

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def singularChainSubmodule (A : Set X) : ChainSubmodule (freeSimplicialComplex (TopCat.toSSet.obj X)) where
  degree := insideChainDegree A
  boundary_mem n c hc := by
    rw [freeSimplicialComplex_d]
    exact singularBoundary_preserves_inside A n c hc

lemma basisQuotientEquiv_mk {S : Type u} (A : Set S) (c : S →₀ ℚ) :
    basisQuotientEquiv A (Submodule.Quotient.mk c) = basisProjection A c := by
  unfold basisQuotientEquiv
  rw [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk (basisProjection A) _ c

set_option backward.isDefEq.respectTransparency false in
def singularChainSubmoduleRelativeIso (A : Set X) : (singularChainSubmodule A).quotientComplex ≅ relativeSingularComplex A :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (basisQuotientEquiv (singularInside A n)).toModuleIso) (by
    intro i n hi
    have he : i=n+1 := hi.symm
    subst i
    rw [ChainSubmodule.quotientComplex_d,relativeSingularComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective (insideChainDegree A (n+1)) z
    change relativeSingularBoundary A n ((basisQuotientEquiv (singularInside A (n+1))) (Submodule.Quotient.mk c)) =
      basisQuotientEquiv (singularInside A n) (Submodule.Quotient.mk ((freeSimplicialComplex (TopCat.toSSet.obj X)).d (n+1) n c))
    rw [basisQuotientEquiv_mk,basisQuotientEquiv_mk,freeSimplicialComplex_d]
    exact relativeSingularBoundary_project A n c)

lemma singularChainSubmodule_inf (A B : Set X) : (singularChainSubmodule A).inf (singularChainSubmodule B) = singularChainSubmodule (A∩B) := by
  apply ChainSubmodule.ext
  funext n
  exact (insideChainDegree_inter A B n).symm

lemma singularChainSubmodule_sup_le (A B : Set X) (n : ℕ) :
    ((singularChainSubmodule A).sup (singularChainSubmodule B)).degree n ≤ (singularChainSubmodule (A∪B)).degree n := by
  change insideChainDegree A n ⊔ insideChainDegree B n ≤ insideChainDegree (A∪B) n
  refine sup_le ?_ ?_
  · intro c hc
    exact (Finsupp.mem_supported ℚ c).mpr (fun _ hs => ((Finsupp.mem_supported ℚ c).mp hc hs).trans Set.subset_union_left)
  · intro c hc
    exact (Finsupp.mem_supported ℚ c).mpr (fun _ hs => ((Finsupp.mem_supported ℚ c).mp hc hs).trans Set.subset_union_right)

def twoOpenSubspaceCover (A B : Set X) : Bool → Set (A∪B : Set X) :=
  fun b => (Subtype.val : (A∪B : Set X) → X) ⁻¹' twoOpenCover A B b

lemma twoOpenSubspaceCover_covers (A B : Set X) : (Set.univ : Set (A∪B : Set X)) ⊆ ⋃ b, twoOpenSubspaceCover A B b := by
  intro x _
  rcases x.2 with ha | hb
  · exact Set.mem_iUnion.mpr ⟨true,ha⟩
  · exact Set.mem_iUnion.mpr ⟨false,hb⟩

def twoOpenSubspaceMapDegree (A B : Set X) (n : ℕ) :
    smallSingularSubmodule (X := TopCat.of (A∪B : Set X)) (twoOpenSubspaceCover A B) n →ₗ[ℚ]
      ((singularChainSubmodule A).sup (singularChainSubmodule B)).degree n :=
  ((freeSimplicialMap (singularSubspaceMap (A∪B)) n).comp (smallSingularSubmodule (X := TopCat.of (A∪B : Set X)) (twoOpenSubspaceCover A B) n).subtype).codRestrict _ (fun c => by
    change freeSimplicialMap (singularSubspaceMap (A∪B)) n c.1 ∈ insideChainDegree A n ⊔ insideChainDegree B n
    rw [←smallTwoOpenCover,mem_smallSingularSubmodule]
    intro s hs
    obtain ⟨t,ht,rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
    exact (singularSubspaceMap_small_iff (A∪B) (twoOpenCover A B) n t).mp ((mem_smallSingularSubmodule _ _ _).mp c.2 t ht))

lemma twoOpenSubspaceMapDegree_bijective (A B : Set X) (n : ℕ) : Function.Bijective (twoOpenSubspaceMapDegree A B n) := by
  constructor
  · intro c d h
    apply Subtype.ext
    have he : freeSimplicialMap (singularSubspaceMap (A∪B)) n c.1 = freeSimplicialMap (singularSubspaceMap (A∪B)) n d.1 := congrArg Subtype.val h
    rw [freeSimplicialMap_eq_mapDomain,freeSimplicialMap_eq_mapDomain] at he
    exact Finsupp.mapDomain_injective (singularSubspaceMap_injective (A∪B) n) he
  · intro c
    let f := (singularSubspaceMap (A∪B)).app (op ⦋n⦌)
    have hf := singularSubspaceMap_injective (A∪B) n
    let d := Finsupp.comapDomain f c.1 hf.injOn
    have hc : c.1 ∈ smallSingularSubmodule (twoOpenCover A B) n := by
      rw [smallTwoOpenCover]
      exact c.2
    have hr : ↑c.1.support ⊆ Set.range f := by
      intro s hs
      obtain ⟨i,hi⟩ := (mem_smallSingularSubmodule _ _ _).mp hc s hs
      apply singularSubspaceMap_exists_lift (A∪B) n s
      cases i with
      | false => exact hi.trans Set.subset_union_right
      | true => exact hi.trans Set.subset_union_left
    have hd : d ∈ smallSingularSubmodule (X := TopCat.of (A∪B : Set X)) (twoOpenSubspaceCover A B) n := by
      rw [mem_smallSingularSubmodule]
      intro t ht
      apply (singularSubspaceMap_small_iff (A∪B) (twoOpenCover A B) n t).mpr
      apply (mem_smallSingularSubmodule _ _ _).mp hc
      change f t ∈ c.1.support
      have hne : d t ≠ 0 := Finsupp.mem_support_iff.mp ht
      exact Finsupp.mem_support_iff.mpr hne
    refine ⟨⟨d,hd⟩,Subtype.ext ?_⟩
    change freeSimplicialMap (singularSubspaceMap (A∪B)) n d = c.1
    rw [freeSimplicialMap_eq_mapDomain]
    exact Finsupp.mapDomain_comapDomain f hf c.1 hr

set_option backward.isDefEq.respectTransparency false in
def twoOpenSubspaceSmallIso (A B : Set X) :
    smallSingularComplex (X := TopCat.of (A∪B : Set X)) (twoOpenSubspaceCover A B) ≅ ((singularChainSubmodule A).sup (singularChainSubmodule B)).subcomplex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (LinearEquiv.ofBijective _ (twoOpenSubspaceMapDegree_bijective A B n)).toModuleIso) (by
    intro i n hi
    have he : i=n+1 := hi.symm
    subst i
    rw [ChainSubmodule.subcomplex_d,smallSingularComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change (freeSimplicialComplex (TopCat.toSSet.obj X)).d (n+1) n (freeSimplicialMap (singularSubspaceMap (A∪B)) (n+1) c.1) =
      freeSimplicialMap (singularSubspaceMap (A∪B)) n (freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of (A∪B : Set X))) n c.1)
    rw [freeSimplicialComplex_d]
    exact freeSimplicialMap_boundary (singularSubspaceMap (A∪B)) n c.1)

set_option backward.isDefEq.respectTransparency false in
def singularChainSubmoduleInsideIso (A : Set X) : insideChainComplex A ≅ (singularChainSubmodule A).subcomplex :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i n hi
    have he : i=n+1 := hi.symm
    subst i
    rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id,ChainSubmodule.subcomplex_d,insideChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change (freeSimplicialComplex (TopCat.toSSet.obj X)).d (n+1) n c.1 = freeSimplicialBoundary (TopCat.toSSet.obj X) n c.1
    rw [freeSimplicialComplex_d]
    rfl)

set_option backward.isDefEq.respectTransparency false in
lemma twoOpenSubspaceSmallIso_natural (A B : Set X) :
    (twoOpenSubspaceSmallIso A B).hom ≫ ((singularChainSubmodule A).sup (singularChainSubmodule B)).subcomplexMap
      (singularChainSubmodule (A∪B)) (singularChainSubmodule_sup_le A B) =
    smallSingularInclusion (X := TopCat.of (A∪B : Set X)) (twoOpenSubspaceCover A B) ≫ (singularSubspaceInsideIso (A∪B)).hom ≫ (singularChainSubmoduleInsideIso (A∪B)).hom := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  rfl

theorem twoOpenSubspaceChainMap_quasiIso (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (((singularChainSubmodule A).sup (singularChainSubmodule B)).subcomplexMap (singularChainSubmodule (A∪B)) (singularChainSubmodule_sup_le A B)) := by
  have hopen (b : Bool) : IsOpen (twoOpenSubspaceCover A B b) := by
    apply IsOpen.preimage continuous_subtype_val
    cases b with
    | false => exact hB
    | true => exact hA
  have : QuasiIso (smallSingularInclusion (X := TopCat.of (A∪B : Set X)) (twoOpenSubspaceCover A B)) :=
    smallSingularInclusion_quasiIso _ hopen (twoOpenSubspaceCover_covers A B)
  rw [←quasiIso_iff_comp_left (twoOpenSubspaceSmallIso A B).hom,twoOpenSubspaceSmallIso_natural]
  infer_instance

theorem twoOpenSubspaceRelativeComparison_quasiIso (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (((singularChainSubmodule A).sup (singularChainSubmodule B)).quotientMap (singularChainSubmodule (A∪B)) (singularChainSubmodule_sup_le A B)) :=
  ChainSubmodule.quotientMap_quasiIso _ _ _ (twoOpenSubspaceChainMap_quasiIso A B hA hB)

end Novikov
