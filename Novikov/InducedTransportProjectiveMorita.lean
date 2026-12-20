module

public import Novikov.InductionStageExtension
public import Novikov.InducedTransportProjectiveProduct

@[expose] public section

noncomputable section

open Matrix Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov.InducedTransportProjective

section Matrix

variable {ι κ D : Type} [Fintype ι] [Fintype κ]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [CompleteSpace D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

theorem matrixEmbedding_bijective (e : ι ↪ κ) (i : ι) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (matrixEmbeddingMap (R:=D) e) n) := by
  let R := Matrix ι ι D
  let S := Matrix κ κ D
  let f : D →⋆ₙₐ[ℂ] R := nonUnitalCorner i
  let g : R →⋆ₙₐ[ℂ] S := matrixEmbeddingMap e
  let j : D →⋆ₙₐ[ℂ] S := nonUnitalCorner (e i)
  let E := Banach.reducedProjectiveRationalMatrixCornerEquiv (D:=D) i n
  let E' := Banach.reducedProjectiveRationalMatrixCornerEquiv (D:=D) (e i) n
  have hc : g.comp f=j := matrixEmbedding_corner (R:=D) e i
  have h (a : ReducedProjectiveRationalL D n) :
      reducedProjectiveRationalLMap g n (E a)=E' a := by
    calc
      _ = reducedProjectiveRationalLMap g n (reducedProjectiveRationalLMap f n a) :=
        congrArg (reducedProjectiveRationalLMap g n)
          (Banach.reducedProjectiveRationalMatrixCornerEquiv_apply i n a)
      _ = reducedProjectiveRationalLMap j n a := map_comp_apply_eq (A:=D) (B:=R) (C:=S) f g j hc n a
      _ = _ := (Banach.reducedProjectiveRationalMatrixCornerEquiv_apply (e i) n a).symm
  exact bijective_of_equiv_conjugacy E.toEquiv E'.toEquiv (Equiv.refl _) (reducedProjectiveRationalLMap g n) h

end Matrix

variable {G A X ι κ : Type} [Group G] [MulAction G X] [Fintype ι] [Fintype κ]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem matchingSingleOrbitCorner_bijective (x : X) (s : κ → G) (e : ι ↪ κ) (i : ι) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap
      (matchingCornerMap α e (x:=fun i => s (e i) • x) (y:=fun k => s k • x) (fun _=>rfl)) n) := by
  let a := (stabilizerMatrixAlgEquiv α x (s ∘ e)).symm
  let b := (stabilizerMatrixAlgEquiv α x s).symm
  let f := matchingCornerMap α e (x:=fun i => s (e i) • x) (y:=fun k => s k • x) (fun _=>rfl)
  let D := CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype)
  let E := LinearEquiv.ofBijective (reducedProjectiveRationalLMap (matrixEmbeddingMap (R:=D) e) n)
    (matrixEmbedding_bijective (D:=D) e i n)
  let ea := mapEquiv a n
  let eb := mapEquiv b n
  have h (z : ReducedProjectiveRationalL (Matrix ι ι D) n) :
      reducedProjectiveRationalLMap f n (ea z)=eb (E z) :=
    map_square_apply a.toNonUnitalStarAlgHom f (matrixEmbeddingMap (R:=D) e)
      b.toNonUnitalStarAlgHom (matchingCorner_stabilizer α x s e) n z
  exact bijective_of_equiv_conjugacy ea.toEquiv eb.toEquiv E.toEquiv (reducedProjectiveRationalLMap f n) h

theorem matchingOrbitCorner_bijective (e : ι ↪ κ) (x : ι → X) (y : κ → X)
    (h : ∀ i, y (e i)=x i) (i : ι) (z : X) (hy : ∀ k, ∃ g : G, g • z=y k) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (matchingCornerMap α e h) n) := by
  choose s hs using hy
  have hy' : y=fun k => s k • z := funext fun k => (hs k).symm
  subst y
  have hx' : x=fun j => s (e j) • z := funext fun j => (h j).symm
  subst x
  exact matchingSingleOrbitCorner_bijective α z s e i n

variable (e : ι ↪ κ) (x : ι → X) (y : κ → X) (h : ∀ i, y (e i)=x i)

theorem componentCorner_bijective (c : RowOrbits (G:=G) x) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (componentCorner α e x y h c) n) := by
  let i : ComponentRows x c := ⟨componentRepresentative x c,componentRepresentative_mem x c⟩
  let t := cornerComponent e x y h c
  exact matchingOrbitCorner_bijective α (componentEmbedding e x y h c)
    (componentLabels x c) (componentLabels y t) (fun i => h i.val) i
    (y (componentRepresentative y t)) (fun k =>
      (same_component_iff y k.val (componentRepresentative y t)).mp
        (k.property.trans (componentRepresentative_mem y t).symm)) n

local instance matchingComplete {τ : Type} [Fintype τ] (z : τ → X) :
    CompleteSpace (matchingAlgebra α z) := by
  let : CompleteSpace (CrossedProduct α) := Bost.CrossedProduct.instCompleteSpace
  let : CompleteSpace (Matrix τ τ (CrossedProduct α)) := Matrix.instCompleteSpace _ _ _
  exact (isClosed_matchingAlgebra α z).isComplete.completeSpace_coe

local instance matchingStar {τ : Type} [Fintype τ] (z : τ → X) :
    ContinuousStar (matchingAlgebra α z) where
  continuous_star := (continuous_star.comp continuous_subtype_val).subtype_mk _

def orbitProjectiveEquiv (z : ι → X) (n : ℤ) : ReducedProjectiveRationalL (matchingAlgebra α z) n ≃ₗ[ℤ]
    (∀ c : RowOrbits (G:=G) z, ReducedProjectiveRationalL (matchingAlgebra α (componentLabels z c)) n) := by
  let F (c : RowOrbits (G:=G) z) := ↥(matchingAlgebra α (componentLabels z c))
  let p := piProjectiveEquiv F (completeF:=fun c => matchingComplete α (componentLabels z c))
    (starF:=fun c => matchingStar α (componentLabels z c)) n
  exact (mapEquiv (orbitBlockEquiv α z).symm n).trans p

theorem orbitProjectiveEquiv_apply (z : ι → X) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra α z) n) (c : RowOrbits (G:=G) z) :
    orbitProjectiveEquiv α z n a c=reducedProjectiveRationalLMap (orbitRestrictionHom α z c) n a := by
  simp only [orbitProjectiveEquiv,LinearEquiv.trans_apply]
  exact map_comp_apply_eq (orbitBlockEquiv α z).symm.toNonUnitalStarAlgHom
    (piWittEval (fun q : RowOrbits (G:=G) z => matchingAlgebra α (componentLabels z q)) c)
    (orbitRestrictionHom α z c) rfl n a

theorem orbitProjectiveEquiv_corner (n : ℤ) (a : ReducedProjectiveRationalL (matchingAlgebra α x) n)
    (c : RowOrbits (G:=G) x) :
    orbitProjectiveEquiv α y n (reducedProjectiveRationalLMap (matchingCornerMap α e h) n a)
        (cornerComponent e x y h c)=
      reducedProjectiveRationalLMap (componentCorner α e x y h c) n (orbitProjectiveEquiv α x n a c) := by
  have hsq : (orbitRestrictionHom α y (cornerComponent e x y h c)).comp (matchingCornerMap α e h)=
      (componentCorner α e x y h c).comp (orbitRestrictionHom α x c) := by
    apply NonUnitalStarAlgHom.ext
    intro M
    exact orbitRestriction_corner α e x y h M c
  calc
    _ = reducedProjectiveRationalLMap (orbitRestrictionHom α y (cornerComponent e x y h c)) n
      (reducedProjectiveRationalLMap (matchingCornerMap α e h) n a) :=
        orbitProjectiveEquiv_apply α y n _ _
    _ = reducedProjectiveRationalLMap (componentCorner α e x y h c) n
      (reducedProjectiveRationalLMap (orbitRestrictionHom α x c) n a) :=
        map_square_apply _ _ _ _ hsq n a
    _ = _ := congrArg (reducedProjectiveRationalLMap (componentCorner α e x y h c) n)
      (orbitProjectiveEquiv_apply α x n a c).symm

theorem matchingCorner_injective (n : ℤ) :
    Function.Injective (reducedProjectiveRationalLMap (matchingCornerMap α e h) n) :=
  injective_of_product_components (orbitProjectiveEquiv α x n).toEquiv (orbitProjectiveEquiv α y n).toEquiv
    (cornerComponent e x y h)
    (fun c => reducedProjectiveRationalLMap (componentCorner α e x y h c) n)
    (fun c => (componentCorner_bijective α e x y h c n).injective)
    (reducedProjectiveRationalLMap (matchingCornerMap α e h) n)
    (fun a c => orbitProjectiveEquiv_corner α e x y h n a c)

theorem matchingCorner_bijective (hm : ∀ k, ∃ i : ι, ∃ g : G, g • x i=y k) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (matchingCornerMap α e h) n) := by
  let E := Equiv.ofBijective (cornerComponent (G:=G) e x y h)
    ⟨cornerComponent_injective e x y h,cornerComponent_surjective e x y h hm⟩
  let q (c : RowOrbits (G:=G) x) := LinearEquiv.ofBijective _
    (componentCorner_bijective α e x y h c n)
  exact bijective_of_dependent_product (orbitProjectiveEquiv α x n).toEquiv (orbitProjectiveEquiv α y n).toEquiv E
    (fun i => (q i).toEquiv) (reducedProjectiveRationalLMap (matchingCornerMap α e h) n)
    (fun a c => orbitProjectiveEquiv_corner α e x y h n a c)

end Novikov.InducedTransportProjective
