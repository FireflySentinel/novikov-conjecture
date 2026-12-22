module

public import Novikov.SingularProductKunneth
public import Novikov.OrthogonalUnitaryHomology

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open Novikov.PontryaginDef
open scoped Simplicial

namespace Novikov

theorem singularProductIso_inv_naturality {A B Y : TopCat.{0}} (g : A ⟶ B) :
    (singularProductIso A Y).inv ≫ TopCat.toSSet.map (TopCat.ofHom
        ⟨Prod.map g id, g.hom.continuous.prodMap continuous_id⟩ :
          topologicalProduct A Y ⟶ topologicalProduct B Y) =
      simplicialProductMap (TopCat.toSSet.map g) (𝟙 (TopCat.toSSet.obj Y)) ≫
        (singularProductIso B Y).inv := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

theorem exists_singular_product_preimage {A B C Y : TopCat.{0}} (g : A ⟶ B) (g' : C ⟶ B) (m : ℕ)
    (H : ∀ p ≤ m, ∀ a : (freeSimplicialComplex (TopCat.toSSet.obj A)).homology p,
      ∃ a' : (freeSimplicialComplex (TopCat.toSSet.obj C)).homology p,
        freeHomologyMap (TopCat.toSSet.map g') p a' = freeHomologyMap (TopCat.toSSet.map g) p a)
    (z : (freeSimplicialComplex (TopCat.toSSet.obj (topologicalProduct A Y))).homology m) :
    ∃ z' : (freeSimplicialComplex (TopCat.toSSet.obj (topologicalProduct C Y))).homology m,
      freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom
          ⟨Prod.map g' id, g'.hom.continuous.prodMap continuous_id⟩ :
            topologicalProduct C Y ⟶ topologicalProduct B Y)) m z' =
        freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom
          ⟨Prod.map g id, g.hom.continuous.prodMap continuous_id⟩ :
            topologicalProduct A Y ⟶ topologicalProduct B Y)) m z := by
  let cross (D : TopCat.{0}) (p r : ℕ) (h : p + r = m)
      (a : simplicialCycles (TopCat.toSSet.obj D) p)
      (b : simplicialCycles (TopCat.toSSet.obj Y) r) :
      (freeSimplicialComplex (TopCat.toSSet.obj (topologicalProduct D Y))).homology m :=
    freeHomologyMap (singularProductIso D Y).inv m (simplicialPureCrossClass m p r h a b)
  have hnat (D E : TopCat.{0}) (u : D ⟶ E) (p r : ℕ) (h : p + r = m)
      (a : simplicialCycles (TopCat.toSSet.obj D) p)
      (b : simplicialCycles (TopCat.toSSet.obj Y) r) :
      freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom
          ⟨Prod.map u id, u.hom.continuous.prodMap continuous_id⟩ :
            topologicalProduct D Y ⟶ topologicalProduct E Y)) m (cross D p r h a b) =
        cross E p r h (simplicialCycleMap (TopCat.toSSet.map u) p a) b := by
    have h1 : freeHomologyMap (simplicialProductMap (TopCat.toSSet.map u)
          (𝟙 (TopCat.toSSet.obj Y))) m (simplicialPureCrossClass m p r h a b) =
        simplicialPureCrossClass m p r h (simplicialCycleMap (TopCat.toSSet.map u) p a) b := by
      refine (simplicialPureCrossClass_natural (TopCat.toSSet.map u)
        (𝟙 (TopCat.toSSet.obj Y)) m p r h a b).trans ?_
      refine simplicialPureCrossClass_congr _ _ _ _ _ _ _ _ rfl ?_
      rw [simplicialCycleMap_class, freeHomologyMap_id_apply]
    unfold cross
    rw [← freeHomologyMap_comp_apply, singularProductIso_inv_naturality,
      freeHomologyMap_comp_apply, h1]
  let P (w : rationalHomology (topologicalProduct A Y) m) : Prop :=
    ∃ z' : (freeSimplicialComplex (TopCat.toSSet.obj (topologicalProduct C Y))).homology m,
      freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom
          ⟨Prod.map g' id, g'.hom.continuous.prodMap continuous_id⟩ :
            topologicalProduct C Y ⟶ topologicalProduct B Y)) m z' =
        freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom
          ⟨Prod.map g id, g.hom.continuous.prodMap continuous_id⟩ :
            topologicalProduct A Y ⟶ topologicalProduct B Y)) m
          ((freeSingularHomologyIso (topologicalProduct A Y) m).toLinearEquiv.symm w)
  have key : P ((freeSingularHomologyIso (topologicalProduct A Y) m).toLinearEquiv z) := by
    refine singularPureCrossClass_induction A Y m P ?_ ?_ ?_ _
    · exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' + y', by rw [map_add, map_add, map_add, hx, hy]⟩
    · intro p r h a b
      have hp : p ≤ m := by omega
      obtain ⟨c, hc⟩ := H p hp (chainClass (freeSimplicialComplex (TopCat.toSSet.obj A)) p a)
      obtain ⟨a', rfl⟩ := chainClass_surjective
        (freeSimplicialComplex (TopCat.toSSet.obj C)) p c
      refine ⟨cross C p r h a' b, ?_⟩
      have e : (freeSingularHomologyIso (topologicalProduct A Y) m).toLinearEquiv.symm
          (singularPureCrossClass A Y m p r h a b) = cross A p r h a b :=
        (freeSingularHomologyIso (topologicalProduct A Y) m).toLinearEquiv.symm_apply_apply _
      rw [e, hnat C B g', hnat A B g]
      unfold cross
      refine congrArg _ (simplicialPureCrossClass_congr _ _ _ _ _ _ _ _ ?_ rfl)
      rw [simplicialCycleMap_class, simplicialCycleMap_class, hc]
  obtain ⟨z', hz'⟩ := key
  rw [LinearEquiv.symm_apply_apply] at hz'
  exact ⟨z', hz'⟩

end Novikov
