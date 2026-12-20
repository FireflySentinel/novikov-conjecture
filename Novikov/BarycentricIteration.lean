module

public import Novikov.BarycentricMesh
public import Novikov.SingularSubdivision

@[expose] public section

noncomputable section

open CategoryTheory Topology Convexity Opposite
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

lemma tupleSubdivision_chain_support {A : Type u} (b : TupleBarycenter A) (n : ℕ)
    (c : freeSimplicialChain (tupleSimplicial A) n) (y : (tupleSimplicial A) _⦋n⦌)
    (hy : y ∈ (tupleSubdivision b n c).support) :
    ∃ x ∈ c.support, BarycentricTuple b n x y := by
  have he : ∑ x ∈ c.support, Finsupp.single x (c x) = c := Finsupp.sum_single _
  rw [←he,map_sum] at hy
  rw [Finsupp.mem_support_iff,Finsupp.finsetSum_apply] at hy
  have hb : ∃ x ∈ c.support, (tupleSubdivision b n (Finsupp.single x (c x))) y ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (Finset.sum_eq_zero h)
  obtain ⟨x,hx,he⟩ := hb
  exact ⟨x,hx,tupleSubdivision_support b n x (c x) y (Finsupp.mem_support_iff.mpr he)⟩

def tupleSubdivisionIterate {A : Type u} (b : TupleBarycenter A) (n : ℕ) (k : ℕ) :
    freeSimplicialChain (tupleSimplicial A) n →ₗ[ℚ] freeSimplicialChain (tupleSimplicial A) n :=
  match k with
  | 0 => LinearMap.id
  | k+1 => (tupleSubdivision b n).comp (tupleSubdivisionIterate b n k)

@[simp] lemma tupleSubdivisionIterate_zero {A : Type u} (b : TupleBarycenter A) (n : ℕ)
    (c : freeSimplicialChain (tupleSimplicial A) n) : tupleSubdivisionIterate b n 0 c = c := rfl

lemma tupleSubdivisionIterate_succ {A : Type u} (b : TupleBarycenter A) (n k : ℕ)
    (c : freeSimplicialChain (tupleSimplicial A) n) :
    tupleSubdivisionIterate b n (k+1) c = tupleSubdivision b n (tupleSubdivisionIterate b n k c) := rfl

theorem tupleSubdivisionIterate_mesh {I : Type u} (n k : ℕ)
    (x : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌) (D : ℝ) (hD : 0≤D)
    (hx : tupleCoordinateSpread x D)
    (y : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌)
    (hy : y ∈ (tupleSubdivisionIterate (convexTupleBarycenter (StdSimplex ℝ I)) n k (Finsupp.single x 1)).support) :
    tupleCoordinateSpread y (((n:ℝ)/(n+1))^k * D) := by
  induction k generalizing y with
  | zero =>
    simp only [tupleSubdivisionIterate_zero,Finsupp.mem_support_iff,Finsupp.single_apply] at hy
    split_ifs at hy with h
    · subst y
      simpa using hx
    · contradiction
  | succ k ih =>
    rw [tupleSubdivisionIterate_succ] at hy
    obtain ⟨z,hz,hzy⟩ := tupleSubdivision_chain_support _ _ _ _ hy
    have h := barycentricTuple_mesh hzy (((n:ℝ)/(n+1))^k * D) (by positivity) (ih z hz)
    convert h using 1
    rw [pow_succ']
    ring

def singularSubdivisionIterate (X : TopCat.{u}) (n : ℕ) (k : ℕ) :
    freeSimplicialChain (TopCat.toSSet.obj X) n →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) n :=
  match k with
  | 0 => LinearMap.id
  | k+1 => (singularSubdivisionChain X n).comp (singularSubdivisionIterate X n k)

@[simp] lemma singularSubdivisionIterate_zero (X : TopCat.{u}) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    singularSubdivisionIterate X n 0 c = c := rfl

lemma singularSubdivisionIterate_succ (X : TopCat.{u}) (n k : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    singularSubdivisionIterate X n (k+1) c = singularSubdivisionChain X n (singularSubdivisionIterate X n k c) := rfl

lemma singularSubdivisionIterate_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n k : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    freeSimplicialMap (TopCat.toSSet.map f) n (singularSubdivisionIterate X n k c) =
      singularSubdivisionIterate Y n k (freeSimplicialMap (TopCat.toSSet.map f) n c) := by
  induction k with
  | zero => simp
  | succ k ih => rw [singularSubdivisionIterate_succ,singularSubdivisionChain_natural,ih,singularSubdivisionIterate_succ]

lemma singularSubdivisionIterate_affineComm {I : Type u} [Finite I] (n k : ℕ)
    (c : freeSimplicialChain (tupleSimplicial (StdSimplex ℝ I)) n) :
    singularSubdivisionIterate (TopCat.of (StdSimplex ℝ I)) n k
      (freeSimplicialMap (tupleAffineToSingular I) n c) =
      freeSimplicialMap (tupleAffineToSingular I) n (tupleSubdivisionIterate (convexTupleBarycenter _) n k c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [singularSubdivisionIterate_succ,ih,singularSubdivisionChain_affineComm,tupleSubdivisionIterate_succ]

lemma singularSubdivisionIterate_single (X : TopCat.{u}) (n k : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularSubdivisionIterate X n k (Finsupp.single s 1) =
      freeSimplicialMap (TopCat.toSSet.map (subdivisionGeneratorMap X n s)) n
        (freeSimplicialMap (tupleAffineToSingular (subdivisionVertex.{u} n)) n
          (tupleSubdivisionIterate (convexTupleBarycenter _) n k (Finsupp.single (subdivisionVertices.{u} n) 1))) := by
  have he : freeSimplicialMap (TopCat.toSSet.map (subdivisionGeneratorMap X n s)) n
      (freeSimplicialMap (tupleAffineToSingular (subdivisionVertex.{u} n)) n (Finsupp.single (subdivisionVertices.{u} n) 1)) =
        Finsupp.single s 1 := by
    rw [freeSimplicialMap_single,←universalSubdivisionOriginal,freeSimplicialMap_single,subdivisionGeneratorMap_original]
  rw [←singularSubdivisionIterate_affineComm,singularSubdivisionIterate_natural,he]

end Novikov
