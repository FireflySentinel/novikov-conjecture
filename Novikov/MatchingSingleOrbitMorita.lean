module

public import Novikov.MatrixEmbeddingMorita
public import Novikov.ReducedProductEquiv
public import Novikov.VanishingOrbits

@[expose] public section

noncomputable section

open Matrix Bost Bost.CrossedProduct
open scoped Classical Matrix

namespace Novikov

variable {G A X ι κ : Type*} [Group G] [MulAction G X] [Fintype ι] [Fintype κ]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem matchingCorner_stabilizer (x : X) (s : κ → G) (e : ι ↪ κ) :
    (matchingCornerMap α e (x := fun i => s (e i) • x) (y := fun k => s k • x) (fun _ => rfl)).comp
      (stabilizerMatrixAlgEquiv α x (s ∘ e)).symm.toNonUnitalStarAlgHom =
    (stabilizerMatrixAlgEquiv α x s).symm.toNonUnitalStarAlgHom.comp
      (matrixEmbeddingMap e) := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  apply Matrix.ext
  intro k l
  let f := extendStarHom α (MulAction.stabilizer G x).subtype Subtype.val_injective
  let N : Matrix ι ι (CrossedProduct α) := fun i j => translate α (s (e i))⁻¹ (s (e j))⁻¹ (f (M i j))
  change extendMatrix e N k l = translate α (s k)⁻¹ (s l)⁻¹ (f (extendMatrix e M k l))
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hl
      rw [extendMatrix_apply e N, extendMatrix_apply e M]
    · rw [extendMatrix_right_zero e N _ _ hl, extendMatrix_right_zero e M _ _ hl, map_zero]
      exact ((translateAddEquiv α (s (e i))⁻¹ (s l)⁻¹).map_zero).symm
  · rw [extendMatrix_left_zero e N _ _ hk, extendMatrix_left_zero e M _ _ hk, map_zero]
    exact ((translateAddEquiv α (s k)⁻¹ (s l)⁻¹).map_zero).symm

theorem bijective_of_equiv_conjugacy {U V W Z : Type*} (a : U ≃ V) (b : W ≃ Z) (e : U ≃ W)
    (f : V → Z) (h : ∀ z, f (a z) = b (e z)) : Function.Bijective f := by
  constructor
  · intro p q hpq
    obtain ⟨p',rfl⟩ := a.surjective p
    obtain ⟨q',rfl⟩ := a.surjective q
    rw [h,h] at hpq
    exact congrArg a (e.injective (b.injective hpq))
  · intro p
    obtain ⟨q,rfl⟩ := b.surjective p
    obtain ⟨q',rfl⟩ := e.surjective q
    exact ⟨a q', h q'⟩

theorem matchingSingleOrbitCorner_bijective (x : X) (s : κ → G) (e : ι ↪ κ) (i : ι) :
    Function.Bijective (reducedRationalWittMap
      (matchingCornerMap α e (x := fun i => s (e i) • x) (y := fun k => s k • x) (fun _ => rfl))) := by
  let a := (stabilizerMatrixAlgEquiv α x (s ∘ e)).symm
  let b := (stabilizerMatrixAlgEquiv α x s).symm
  let f := matchingCornerMap α e (x := fun i => s (e i) • x) (y := fun k => s k • x) (fun _ => rfl)
  let D := CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype)
  let E := reducedMatrixEmbeddingEquiv (D := D) e i
  let ea := reducedRationalWittEquiv a
  let eb := reducedRationalWittEquiv b
  have h (z : ReducedRationalWitt (Matrix ι ι D)) : reducedRationalWittMap f (ea z) = eb (E z) := by
    exact reducedWittMap_square_apply a.toNonUnitalStarAlgHom f (matrixEmbeddingMap (R := D) e)
      b.toNonUnitalStarAlgHom (matchingCorner_stabilizer α x s e) z
  exact bijective_of_equiv_conjugacy ea.toEquiv eb.toEquiv E.toEquiv (reducedRationalWittMap f) h

theorem matchingOrbitCorner_bijective (e : ι ↪ κ) (x : ι → X) (y : κ → X)
    (h : ∀ i, y (e i) = x i) (i : ι) (z : X) (hy : ∀ k, ∃ g : G, g • z = y k) :
    Function.Bijective (reducedRationalWittMap (matchingCornerMap α e h)) := by
  choose s hs using hy
  have hy' : y = fun k => s k • z := funext fun k => (hs k).symm
  subst y
  have hx' : x = fun j => s (e j) • z := funext fun j => (h j).symm
  subst x
  exact matchingSingleOrbitCorner_bijective α z s e i


end Novikov
