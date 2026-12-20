module

public import Novikov.ManifoldPoincareDuality
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X Y : TopCat.{u}}

def relativePairSubspaceMap (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a => ⟨f a.1,hf a.2⟩,(f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma relativePairSubspaceMap_square (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) :
    relativePairSubspaceMap f A B hf ≫ singularSubspaceIncl B = singularSubspaceIncl A ≫ f := rfl

set_option backward.isDefEq.respectTransparency false in
def relativePairSequenceMap (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) :
    relativeSingularShortComplex A ⟶ relativeSingularShortComplex B where
  τ₁ := freeSimplicialComplexMap (TopCat.toSSet.map (relativePairSubspaceMap f A B hf))
  τ₂ := freeSimplicialComplexMap (TopCat.toSSet.map f)
  τ₃ := relativePairComplexMap f A B hf
  comm₁₂ := by
    symm
    change freeSimplicialComplexMap (singularSubspaceMap A) ≫ freeSimplicialComplexMap (TopCat.toSSet.map f) =
      freeSimplicialComplexMap (TopCat.toSSet.map (relativePairSubspaceMap f A B hf)) ≫ freeSimplicialComplexMap (singularSubspaceMap B)
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change freeSimplicialMap (TopCat.toSSet.map f) n (freeSimplicialMap (singularSubspaceMap A) n c) =
      freeSimplicialMap (singularSubspaceMap B) n (freeSimplicialMap (TopCat.toSSet.map (relativePairSubspaceMap f A B hf)) n c)
    rw [←freeSimplicialMap_comp,←freeSimplicialMap_comp]
    change freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A) ≫ TopCat.toSSet.map f) n c =
      freeSimplicialMap (TopCat.toSSet.map (relativePairSubspaceMap f A B hf) ≫ TopCat.toSSet.map (singularSubspaceIncl B)) n c
    rw [←Functor.map_comp,←Functor.map_comp,relativePairSubspaceMap_square]
  comm₂₃ := (relativePairComplexMap_projection f A B hf).symm

set_option backward.isDefEq.respectTransparency false in
theorem freeSingularComplexMap_quasiIso_of_bijective (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective (rationalHomologyMap f n)) : QuasiIso (freeSimplicialComplexMap (TopCat.toSSet.map f)) := by
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let g := homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map f)) n
  have h := freeSingularHomologyIso_natural f n
  have hi : IsIso (ModuleCat.ofHom (rationalHomologyMap f n)) := (ConcreteCategory.isIso_iff_bijective _).mpr (hf n)
  have hc : IsIso (g ≫ (freeSingularHomologyIso Y n).hom) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right g (freeSingularHomologyIso Y n).hom

set_option backward.isDefEq.respectTransparency false in
theorem relativePairComplexMap_quasiIso_of_bijective (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B)
    (hX : ∀ n, Function.Bijective (rationalHomologyMap f n))
    (hA : ∀ n, Function.Bijective (rationalHomologyMap (relativePairSubspaceMap f A B hf) n)) :
    QuasiIso (relativePairComplexMap f A B hf) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (relativePairSequenceMap f A B hf) (relativeSingularShortExact A) (relativeSingularShortExact B)
    (freeSingularComplexMap_quasiIso_of_bijective _ hA) (freeSingularComplexMap_quasiIso_of_bijective _ hX)

end Novikov
