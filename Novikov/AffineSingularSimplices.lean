module

public import Novikov.TupleSubdivision

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

lemma tupleSimplex_weights {I J : Type*} [Fintype I] (t : StdSimplex ℝ I)
    (x : I → StdSimplex ℝ J) (j : J) :
    (t.iConvexComb x).weights j = ∑ i, t.weights i * (x i).weights j := by
  rw [Convexity.iConvexComb,StdSimplex.weights_sConvexComb,StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (by simp) (by intro i a b; rw [add_smul])]
  simp only [Finsupp.sum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [Finsupp.sum_fintype _ _ (by simp)]

def tupleAffineSimplex {I : Type u} [Finite I] (n : SimplexCategory)
    (x : Fin (n.len+1) → StdSimplex ℝ I) :
    C(SimplexWeight n,StdSimplex ℝ I) where
  toFun t := t.iConvexComb x
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous_iff.mpr
    apply continuous_pi
    intro j
    change Continuous fun t : SimplexWeight n => (t.iConvexComb x).weights j
    simp only [tupleSimplex_weights]
    exact continuous_finsetSum _ (fun i _ => (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const)

set_option backward.isDefEq.respectTransparency false in
def tupleAffineToSingular (I : Type u) [Finite I] :
    tupleSimplicial (StdSimplex ℝ I) ⟶ TopCat.toSSet.obj (TopCat.of (StdSimplex ℝ I)) where
  app n := TypeCat.ofHom (fun x => ((TopCat.of (StdSimplex ℝ I)).toSSetObjEquiv n).symm (tupleAffineSimplex n.unop x))
  naturality {n m} f := by
    ext x
    change ((TopCat.of (StdSimplex ℝ I)).toSSetObjEquiv (op m.unop)).symm
        (tupleAffineSimplex m.unop (x ∘ ⇑f.unop)) =
      (TopCat.toSSet.obj (TopCat.of (StdSimplex ℝ I))).map f.unop.op
        (((TopCat.of (StdSimplex ℝ I)).toSSetObjEquiv (op n.unop)).symm (tupleAffineSimplex n.unop x))
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    apply ContinuousMap.ext
    intro t
    change t.iConvexComb (x ∘ ⇑f.unop) = (StdSimplex.map f.unop t).iConvexComb x
    exact (iConvexComb_map t (⇑f.unop) x).symm

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma tupleAffineToSingular_apply_equiv {I : Type u} [Finite I] (n : SimplexCategory)
    (x : (tupleSimplicial (StdSimplex ℝ I)).obj (op n)) :
    ((TopCat.of (StdSimplex ℝ I)).toSSetObjEquiv (op n)) ((tupleAffineToSingular I).app _ x) =
      tupleAffineSimplex n x := by
  change ((TopCat.of (StdSimplex ℝ I)).toSSetObjEquiv (op n))
    (((TopCat.of (StdSimplex ℝ I)).toSSetObjEquiv (op n)).symm (tupleAffineSimplex n x)) = _
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
lemma tupleAffineToSingular_natural {I J : Type u} [Finite I] [Finite J] (f : I → J) :
    tupleSimplicialMap (StdSimplex.map (R := ℝ) f) ≫ tupleAffineToSingular J =
      tupleAffineToSingular I ≫ TopCat.toSSet.map (TopCat.ofHom ⟨StdSimplex.map f,StdSimplex.continuous_map ℝ f⟩) := by
  ext n x
  apply ((TopCat.of (StdSimplex ℝ J)).toSSetObjEquiv n).injective
  apply ContinuousMap.ext
  intro t
  change ((TopCat.of (StdSimplex ℝ J)).toSSetObjEquiv n)
      (((TopCat.of (StdSimplex ℝ J)).toSSetObjEquiv n).symm (tupleAffineSimplex n.unop (StdSimplex.map f ∘ x))) t = _
  rw [Equiv.apply_symm_apply]
  change t.iConvexComb (StdSimplex.map f ∘ x) = StdSimplex.map f (t.iConvexComb x)
  exact (Convexity.map_iConvexComb _ _).symm

lemma tupleAffineSimplex_vertices (n : SimplexCategory) :
    tupleAffineSimplex n (fun i => StdSimplex.single (R := ℝ) i) = ContinuousMap.id (SimplexWeight n) := by
  apply ContinuousMap.ext
  intro t
  exact StdSimplex.iConvexComb_single t

lemma affineSimplex_interpolation_isAffine {I J : Type*}
    (x : I → StdSimplex ℝ J) : IsAffineMap ℝ (fun t : StdSimplex ℝ I => t.iConvexComb x) where
  map_sConvexComb s := (sConvexComb_map_iConvexComb x s).symm

set_option backward.isDefEq.respectTransparency false in
lemma tupleAffineToSingular_affine_natural {I J : Type u} [Finite I] [Finite J]
    (f : C(StdSimplex ℝ I,StdSimplex ℝ J)) (hf : IsAffineMap ℝ f) :
    tupleSimplicialMap f ≫ tupleAffineToSingular J =
      tupleAffineToSingular I ≫ TopCat.toSSet.map (TopCat.ofHom f) := by
  ext n x
  apply ((TopCat.of (StdSimplex ℝ J)).toSSetObjEquiv n).injective
  apply ContinuousMap.ext
  intro t
  change ((TopCat.of (StdSimplex ℝ J)).toSSetObjEquiv n)
      (((TopCat.of (StdSimplex ℝ J)).toSSetObjEquiv n).symm (tupleAffineSimplex n.unop (f ∘ x))) t = _
  rw [Equiv.apply_symm_apply]
  change t.iConvexComb (f ∘ x) = f (t.iConvexComb x)
  exact (hf.map_iConvexComb _ _).symm

end Novikov
