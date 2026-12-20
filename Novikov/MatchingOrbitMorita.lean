module

public import Novikov.MatchingSingleOrbitMorita
public import Novikov.ReducedProductEquiv

@[expose] public section

noncomputable section

open Matrix Bost Bost.CrossedProduct
open scoped Classical Matrix

namespace Novikov

variable {G A X ι κ : Type*} [Group G] [MulAction G X] [Fintype ι] [Fintype κ]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]

variable (e : ι ↪ κ) (x : ι → X) (y : κ → X) (h : ∀ i, y (e i) = x i)

def cornerComponent (c : RowOrbits (G := G) x) : RowOrbits (G := G) y :=
  ⟨c.val, by
    obtain ⟨i, hi⟩ := c.property
    refine ⟨e i, ?_⟩
    change Quotient.mk (MulAction.orbitRel G X) (y (e i)) = _
    rw [h i]
    exact hi⟩

omit [Fintype ι] [Fintype κ] in
theorem cornerComponent_injective : Function.Injective (cornerComponent (G := G) e x y h) := by
  intro c d he
  exact Subtype.ext (congrArg (fun c : RowOrbits (G := G) y => c.val) he)

omit [Fintype ι] [Fintype κ] in
theorem cornerComponent_row (i : ι) :
    cornerComponent (G := G) e x y h (rowComponent (G := G) x i) = rowComponent (G := G) y (e i) := by
  apply Subtype.ext
  change Quotient.mk (MulAction.orbitRel G X) (x i) = Quotient.mk (MulAction.orbitRel G X) (y (e i))
  rw [h i]

omit [Fintype ι] [Fintype κ] in
theorem cornerComponent_surjective (hm : ∀ k, ∃ i : ι, ∃ g : G, g • x i = y k) :
    Function.Surjective (cornerComponent (G := G) e x y h) := by
  intro c
  obtain ⟨k, hk⟩ := c.property
  obtain ⟨i, g, hg⟩ := hm k
  refine ⟨rowComponent (G := G) x i, ?_⟩
  rw [cornerComponent_row]
  have hki : rowComponent (G := G) y k = rowComponent (G := G) y (e i) :=
    (same_component_iff y k (e i)).mpr ⟨g, by rwa [h i]⟩
  exact hki.symm.trans (Subtype.ext hk)

def componentEmbedding (c : RowOrbits (G := G) x) :
    ComponentRows x c ↪ ComponentRows y (cornerComponent (G := G) e x y h c) where
  toFun i := ⟨e i.val, (cornerComponent_row e x y h i.val).symm.trans
    (congrArg (cornerComponent e x y h) i.property)⟩
  inj' := by
    intro i j hij
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hij)

omit [Fintype ι] [Fintype κ] in
theorem componentEmbedding_range (c : RowOrbits (G := G) x)
    (k : ComponentRows y (cornerComponent (G := G) e x y h c)) :
    k ∈ Set.range (componentEmbedding e x y h c) ↔ k.val ∈ Set.range e := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  · rintro ⟨i,hi⟩
    have hc : rowComponent (G := G) x i = c := by
      apply cornerComponent_injective e x y h
      rw [cornerComponent_row]
      rw [hi]
      exact k.property
    exact ⟨⟨i,hc⟩, Subtype.ext hi⟩

def componentCorner (c : RowOrbits (G := G) x) :
    matchingAlgebra α (componentLabels (G := G) x c) →⋆ₙₐ[ℂ]
      matchingAlgebra α (componentLabels (G := G) y (cornerComponent (G := G) e x y h c)) :=
  matchingCornerMap α (componentEmbedding e x y h c) (fun i => h i.val)

theorem orbitRestriction_corner (M : matchingAlgebra α x) (c : RowOrbits (G := G) x) :
    orbitRestriction α y (matchingCornerMap α e h M) (cornerComponent (G := G) e x y h c) =
      componentCorner α e x y h c (orbitRestriction α x M c) := by
  apply Subtype.ext
  apply Matrix.ext
  intro k l
  let f := componentEmbedding e x y h c
  change extendMatrix e M.val k.val l.val = extendMatrix f (orbitRestriction α x M c).val k l
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hk
    by_cases hl : l ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hl
      change extendMatrix e M.val (e i.val) (e j.val) = extendMatrix f (orbitRestriction α x M c).val (f i) (f j)
      rw [extendMatrix_apply, extendMatrix_apply]
      rfl
    · rw [extendMatrix_right_zero _ _ _ _ hl]
      exact extendMatrix_right_zero _ _ _ _ (fun h' => hl ((componentEmbedding_range e x y h c l).mpr h'))
  · rw [extendMatrix_left_zero _ _ _ _ hk]
    exact extendMatrix_left_zero _ _ _ _ (fun h' => hk ((componentEmbedding_range e x y h c k).mpr h'))

theorem componentCorner_bijective (c : RowOrbits (G := G) x) :
    Function.Bijective (reducedRationalWittMap (componentCorner α e x y h c)) := by
  let i : ComponentRows x c := ⟨componentRepresentative x c,componentRepresentative_mem x c⟩
  let t := cornerComponent e x y h c
  exact matchingOrbitCorner_bijective α (componentEmbedding e x y h c)
    (componentLabels x c) (componentLabels y t) (fun i => h i.val) i
    (y (componentRepresentative y t)) (fun k =>
      (same_component_iff y k.val (componentRepresentative y t)).mp
        (k.property.trans (componentRepresentative_mem y t).symm))

def orbitWittEquiv (z : ι → X) : ReducedRationalWitt (matchingAlgebra α z) ≃+
    (∀ c : RowOrbits (G := G) z, ReducedRationalWitt (matchingAlgebra α (componentLabels z c))) :=
  (reducedRationalWittEquiv (orbitBlockEquiv α z).symm).trans
    (reducedWittPiEquiv (fun c : RowOrbits (G := G) z => matchingAlgebra α (componentLabels z c)))

def orbitRestrictionHom (z : ι → X) (c : RowOrbits (G := G) z) :
    matchingAlgebra α z →⋆ₙₐ[ℂ] matchingAlgebra α (componentLabels z c) :=
  (piWittEval (fun c : RowOrbits (G := G) z => matchingAlgebra α (componentLabels z c)) c).comp
    (orbitBlockEquiv α z).symm.toNonUnitalStarAlgHom

theorem orbitWittEquiv_apply (z : ι → X) (a : ReducedRationalWitt (matchingAlgebra α z)) (c : RowOrbits (G := G) z) :
    orbitWittEquiv α z a c = reducedRationalWittMap (orbitRestrictionHom α z c) a := by
  exact reducedWittMap_comp_apply_eq (orbitBlockEquiv α z).symm.toNonUnitalStarAlgHom
    (piWittEval (fun c : RowOrbits (G := G) z => matchingAlgebra α (componentLabels z c)) c)
    (orbitRestrictionHom α z c) rfl a

theorem orbitWittEquiv_corner (a : ReducedRationalWitt (matchingAlgebra α x)) (c : RowOrbits (G := G) x) :
    orbitWittEquiv α y (reducedRationalWittMap (matchingCornerMap α e h) a) (cornerComponent e x y h c) =
      reducedRationalWittMap (componentCorner α e x y h c) (orbitWittEquiv α x a c) := by
  have hsq : (orbitRestrictionHom α y (cornerComponent e x y h c)).comp (matchingCornerMap α e h) =
      (componentCorner α e x y h c).comp (orbitRestrictionHom α x c) := by
    apply NonUnitalStarAlgHom.ext
    intro M
    exact orbitRestriction_corner α e x y h M c
  calc
    _ = reducedRationalWittMap (orbitRestrictionHom α y (cornerComponent e x y h c))
      (reducedRationalWittMap (matchingCornerMap α e h) a) := orbitWittEquiv_apply α y _ _
    _ = reducedRationalWittMap (componentCorner α e x y h c)
      (reducedRationalWittMap (orbitRestrictionHom α x c) a) :=
      reducedWittMap_square_apply _ _ _ _ hsq a
    _ = _ := congrArg (reducedRationalWittMap (componentCorner α e x y h c)) (orbitWittEquiv_apply α x a c).symm

theorem bijective_of_dependent_product {U V I J : Type*} {P : I → Type*} {Q : J → Type*}
    (a : U ≃ (∀ i, P i)) (b : V ≃ (∀ j, Q j)) (e : I ≃ J)
    (g : ∀ i, P i ≃ Q (e i)) (f : U → V) (h : ∀ x i, b (f x) (e i) = g i (a x i)) : Function.Bijective f := by
  constructor
  · intro x y hxy
    apply a.injective
    funext i
    apply (g i).injective
    rw [← h, ← h, hxy]
  · intro y
    let z (i : I) := (g i).symm (b y (e i))
    refine ⟨a.symm z, b.injective ?_⟩
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [h, a.apply_symm_apply]
    exact (g i).apply_symm_apply _

theorem matchingCorner_bijective (hm : ∀ k, ∃ i : ι, ∃ g : G, g • x i = y k) :
    Function.Bijective (reducedRationalWittMap (matchingCornerMap α e h)) := by
  let E := Equiv.ofBijective (cornerComponent (G := G) e x y h)
    ⟨cornerComponent_injective e x y h,cornerComponent_surjective e x y h hm⟩
  let q (c : RowOrbits (G := G) x) := AddEquiv.ofBijective _ (componentCorner_bijective α e x y h c)
  exact bijective_of_dependent_product (orbitWittEquiv α x).toEquiv (orbitWittEquiv α y).toEquiv E
    (fun i => (q i).toEquiv) (reducedRationalWittMap (matchingCornerMap α e h))
    (fun a c => orbitWittEquiv_corner α e x y h a c)

end Novikov
