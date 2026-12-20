module

public import Novikov.RelativePairMap
public import Novikov.RelativeHomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def relativeSubsetInclusion (A B : Set X) (h : A ⊆ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun x => ⟨x.1,h x.2⟩,continuous_subtype_val.subtype_mk _⟩

@[simp] lemma relativeSubsetInclusion_comp (A B : Set X) (h : A ⊆ B) :
    relativeSubsetInclusion A B h ≫ singularSubspaceIncl B = singularSubspaceIncl A := rfl

lemma freeSimplicialComplexMap_comp (S T U : SSet.{u}) (f : S ⟶ T) (g : T ⟶ U) :
    freeSimplicialComplexMap (f ≫ g) = freeSimplicialComplexMap f ≫ freeSimplicialComplexMap g := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact freeSimplicialMap_comp f g n

set_option backward.isDefEq.respectTransparency false in
def relativeSubsetShortMap (A B : Set X) (h : A ⊆ B) : relativeSingularShortComplex A ⟶ relativeSingularShortComplex B where
  τ₁ := freeSimplicialComplexMap (TopCat.toSSet.map (relativeSubsetInclusion A B h))
  τ₂ := 𝟙 _
  τ₃ := relativePairComplexMap (𝟙 X) A B (show Set.MapsTo (𝟙 X) A B from h)
  comm₁₂ := by
    change freeSimplicialComplexMap (TopCat.toSSet.map (relativeSubsetInclusion A B h)) ≫ freeSimplicialComplexMap (TopCat.toSSet.map (singularSubspaceIncl B)) =
      freeSimplicialComplexMap (TopCat.toSSet.map (singularSubspaceIncl A)) ≫ 𝟙 _
    rw [←freeSimplicialComplexMap_comp,←TopCat.toSSet.map_comp,relativeSubsetInclusion_comp,Category.comp_id]
  comm₂₃ := by
    change 𝟙 _ ≫ relativeSingularComplexProjection B = relativeSingularComplexProjection A ≫ relativePairComplexMap (𝟙 X) A B (show Set.MapsTo (𝟙 X) A B from h)
    rw [Category.id_comp,relativePairComplexMap_projection,TopCat.toSSet.map_id]
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change relativeSingularProject B n c = relativeSingularProject B n (freeSimplicialMap (𝟙 (TopCat.toSSet.obj X)) n c)
    rw [freeSimplicialMap_eq_mapDomain]
    change _ = relativeSingularProject B n (Finsupp.mapDomain id c)
    rw [Finsupp.mapDomain_id]

theorem relativeSubsetComplexMap_quasiIso (A B : Set X) (h : A ⊆ B)
    (hA : QuasiIso (freeSimplicialComplexMap (TopCat.toSSet.map (relativeSubsetInclusion A B h)))) :
    QuasiIso (relativePairComplexMap (𝟙 X) A B (show Set.MapsTo (𝟙 X) A B from h)) := by
  apply HomologicalComplex.HomologySequence.quasiIso_τ₃ (relativeSubsetShortMap A B h) (relativeSingularShortExact A) (relativeSingularShortExact B) hA
  change QuasiIso (𝟙 (freeSimplicialComplex (TopCat.toSSet.obj X)))
  infer_instance

end Novikov
