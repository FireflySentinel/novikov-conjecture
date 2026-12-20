module

public import Novikov.FiniteGroupClassifyingHomology
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

def tupleChainAugment (A : Type u) : freeSimplicialChain (tupleSimplicial A) 0 →ₗ[ℚ] ℚ :=
  Finsupp.lsum (R := ℚ) ℚ (fun _ => LinearMap.id)

@[simp] lemma tupleChainAugment_single (A : Type u) (x : (tupleSimplicial A) _⦋0⦌) (a : ℚ) :
    tupleChainAugment A (Finsupp.single x a) = a :=
  Finsupp.lsum_single (S := ℚ) (fun _ : (tupleSimplicial A) _⦋0⦌ => LinearMap.id) x a

lemma tupleChainAugment_boundary (A : Type u) (c : freeSimplicialChain (tupleSimplicial A) 1) :
    tupleChainAugment A (freeSimplicialBoundary (tupleSimplicial A) 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x a =>
    rw [freeSimplicialBoundary_single,map_sum,Fin.sum_univ_two]
    simp

set_option backward.isDefEq.respectTransparency false in
lemma tupleChainCone_identity_zero {A : Type u} (a : A) (c : freeSimplicialChain (tupleSimplicial A) 0) :
    freeSimplicialBoundary (tupleSimplicial A) 0 (tupleChainCone a 0 c) =
      c - Finsupp.single (show (tupleSimplicial A) _⦋0⦌ from fun _ => a) (tupleChainAugment A c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Finsupp.single_add,hx,hy]
    abel
  | single x r =>
    rw [tupleChainCone_single,tupleChainAugment_single,freeSimplicialBoundary_single,Fin.sum_univ_two]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul]
    rw [tupleFaceCone_zero,sub_eq_add_neg]
    congr 2
    apply congrArg (fun y : (tupleSimplicial A) _⦋0⦌ => Finsupp.single y r)
    funext i
    fin_cases i
    rfl

lemma tupleChainCone_boundary {A : Type u} (a : A) (n : ℕ) (c : freeSimplicialChain (tupleSimplicial A) (n+1)) :
    freeSimplicialBoundary (tupleSimplicial A) (n+1) (tupleChainCone a (n+1) c) =
      c - tupleChainCone a n (freeSimplicialBoundary (tupleSimplicial A) n c) :=
  eq_sub_of_add_eq (tupleChainCone_identity a n c)

abbrev TupleBarycenter (A : Type u) := ∀ n : ℕ, (tupleSimplicial A) _⦋n⦌ → A

def convexTupleBarycenter (A : Type u) [ConvexSpace ℝ A] : TupleBarycenter A :=
  fun n x => (StdSimplex.barycenter (K := ℝ) (M := Fin (n+1))).iConvexComb x

def tupleSubdivision {A : Type u} (b : TupleBarycenter A) (n : ℕ) :
    freeSimplicialChain (tupleSimplicial A) n →ₗ[ℚ] freeSimplicialChain (tupleSimplicial A) n :=
  match n with
  | 0 => LinearMap.id
  | n + 1 => Finsupp.lsum (R := ℚ) ℚ (fun x =>
      (tupleChainCone (b (n+1) x) n).comp ((tupleSubdivision b n).comp
        ((freeSimplicialBoundary (tupleSimplicial A) n).comp (Finsupp.lsingle x))))

@[simp] lemma tupleSubdivision_zero {A : Type u} (b : TupleBarycenter A) (c : freeSimplicialChain (tupleSimplicial A) 0) :
    tupleSubdivision b 0 c = c := rfl

lemma tupleSubdivision_succ_single {A : Type u} (b : TupleBarycenter A) (n : ℕ)
    (x : (tupleSimplicial A) _⦋n+1⦌) (a : ℚ) :
    tupleSubdivision b (n+1) (Finsupp.single x a) =
      tupleChainCone (b (n+1) x) n (tupleSubdivision b n (freeSimplicialBoundary (tupleSimplicial A) n (Finsupp.single x a))) := by
  rw [tupleSubdivision,Finsupp.lsum_single]
  rfl

theorem tupleSubdivision_boundary {A : Type u} (b : TupleBarycenter A) (n : ℕ)
    (c : freeSimplicialChain (tupleSimplicial A) (n+1)) :
    freeSimplicialBoundary (tupleSimplicial A) n (tupleSubdivision b (n+1) c) =
      tupleSubdivision b n (freeSimplicialBoundary (tupleSimplicial A) n c) := by
  induction n with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add,hx,hy]
    | single x a =>
      rw [tupleSubdivision_succ_single,tupleSubdivision_zero,tupleChainCone_identity_zero,
        tupleChainAugment_boundary]
      have h : Finsupp.single (show (tupleSimplicial A) _⦋0⦌ from fun _ => b 1 x) (0 : ℚ) = 0 :=
        Finsupp.single_zero _
      rw [h,sub_zero]
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add,hx,hy]
    | single x a =>
      rw [tupleSubdivision_succ_single,tupleChainCone_boundary,ih,freeSimplicialBoundary_sq_zero,map_zero,map_zero,sub_zero]

def tupleSubdivisionHomotopy {A : Type u} (b : TupleBarycenter A) (n : ℕ) :
    freeSimplicialChain (tupleSimplicial A) n →ₗ[ℚ] freeSimplicialChain (tupleSimplicial A) (n+1) :=
  match n with
  | 0 => 0
  | n + 1 => Finsupp.lsum (R := ℚ) ℚ (fun x =>
      (tupleChainCone (b (n+1) x) (n+1)).comp
        ((tupleSubdivision b (n+1) - LinearMap.id -
          (tupleSubdivisionHomotopy b n).comp (freeSimplicialBoundary (tupleSimplicial A) n)).comp
          (Finsupp.lsingle x)))

@[simp] lemma tupleSubdivisionHomotopy_zero {A : Type u} (b : TupleBarycenter A) (c : freeSimplicialChain (tupleSimplicial A) 0) :
    tupleSubdivisionHomotopy b 0 c = 0 := rfl

lemma tupleSubdivisionHomotopy_succ_single {A : Type u} (b : TupleBarycenter A) (n : ℕ)
    (x : (tupleSimplicial A) _⦋n+1⦌) (a : ℚ) :
    tupleSubdivisionHomotopy b (n+1) (Finsupp.single x a) =
      tupleChainCone (b (n+1) x) (n+1)
        (tupleSubdivision b (n+1) (Finsupp.single x a) - Finsupp.single x a -
          tupleSubdivisionHomotopy b n (freeSimplicialBoundary (tupleSimplicial A) n (Finsupp.single x a))) := by
  rw [tupleSubdivisionHomotopy,Finsupp.lsum_single]
  rfl

theorem tupleSubdivisionHomotopy_identity {A : Type u} (b : TupleBarycenter A) (n : ℕ)
    (c : freeSimplicialChain (tupleSimplicial A) (n+1)) :
    freeSimplicialBoundary (tupleSimplicial A) (n+1) (tupleSubdivisionHomotopy b (n+1) c) +
      tupleSubdivisionHomotopy b n (freeSimplicialBoundary (tupleSimplicial A) n c) =
    tupleSubdivision b (n+1) c - c := by
  induction n with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc
        _ = ((freeSimplicialBoundary (tupleSimplicial A) _ (tupleSubdivisionHomotopy b _ x)) +
          tupleSubdivisionHomotopy b _ (freeSimplicialBoundary (tupleSimplicial A) _ x)) +
          ((freeSimplicialBoundary (tupleSimplicial A) _ (tupleSubdivisionHomotopy b _ y)) +
          tupleSubdivisionHomotopy b _ (freeSimplicialBoundary (tupleSimplicial A) _ y)) := by abel
        _ = _ := by rw [hx,hy]; abel
    | single x a =>
      rw [tupleSubdivisionHomotopy_succ_single,tupleSubdivisionHomotopy_zero,sub_zero,add_zero,tupleChainCone_boundary,map_sub,
        tupleSubdivision_boundary,tupleSubdivision_zero,sub_self,map_zero,sub_zero]
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc
        _ = ((freeSimplicialBoundary (tupleSimplicial A) _ (tupleSubdivisionHomotopy b _ x)) +
          tupleSubdivisionHomotopy b _ (freeSimplicialBoundary (tupleSimplicial A) _ x)) +
          ((freeSimplicialBoundary (tupleSimplicial A) _ (tupleSubdivisionHomotopy b _ y)) +
          tupleSubdivisionHomotopy b _ (freeSimplicialBoundary (tupleSimplicial A) _ y)) := by abel
        _ = _ := by rw [hx,hy]; abel
    | single x a =>
      rw [tupleSubdivisionHomotopy_succ_single,tupleChainCone_boundary]
      simp only [map_sub]
      rw [tupleSubdivision_boundary]
      have h := ih (freeSimplicialBoundary (tupleSimplicial A) (n+1) (Finsupp.single x a))
      rw [freeSimplicialBoundary_sq_zero,map_zero,add_zero] at h
      rw [h]
      simp only [map_sub]
      abel

set_option backward.isDefEq.respectTransparency false in
lemma tupleChainCone_natural {A B : Type u} (f : A → B) (a : A) (n : ℕ)
    (c : freeSimplicialChain (tupleSimplicial A) n) :
    freeSimplicialMap (tupleSimplicialMap f) (n+1) (tupleChainCone a n c) =
      tupleChainCone (f a) n (freeSimplicialMap (tupleSimplicialMap f) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    rw [tupleChainCone_single,freeSimplicialMap_single,freeSimplicialMap_single,tupleChainCone_single]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem tupleSubdivision_natural {A B : Type u} (b : TupleBarycenter A) (b' : TupleBarycenter B) (f : A → B)
    (hf : ∀ n x, f (b n x) = b' n ((tupleSimplicialMap f).app (op ⦋n⦌) x))
    (n : ℕ) (c : freeSimplicialChain (tupleSimplicial A) n) :
    freeSimplicialMap (tupleSimplicialMap f) n (tupleSubdivision b n c) =
      tupleSubdivision b' n (freeSimplicialMap (tupleSimplicialMap f) n c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add,hx,hy]
    | single x a =>
      rw [tupleSubdivision_succ_single,freeSimplicialMap_single,tupleSubdivision_succ_single,
        tupleChainCone_natural,ih,←freeSimplicialMap_boundary,freeSimplicialMap_single,hf]

theorem tupleSubdivisionHomotopy_natural {A B : Type u} (b : TupleBarycenter A) (b' : TupleBarycenter B) (f : A → B)
    (hf : ∀ n x, f (b n x) = b' n ((tupleSimplicialMap f).app (op ⦋n⦌) x))
    (n : ℕ) (c : freeSimplicialChain (tupleSimplicial A) n) :
    freeSimplicialMap (tupleSimplicialMap f) (n+1) (tupleSubdivisionHomotopy b n c) =
      tupleSubdivisionHomotopy b' n (freeSimplicialMap (tupleSimplicialMap f) n c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add,hx,hy]
    | single x a =>
      rw [tupleSubdivisionHomotopy_succ_single,freeSimplicialMap_single,tupleSubdivisionHomotopy_succ_single,
        tupleChainCone_natural]
      simp only [map_sub]
      rw [tupleSubdivision_natural b b' f hf,ih,←freeSimplicialMap_boundary,
        freeSimplicialMap_single,hf]

lemma convexTupleBarycenter_natural {A B : Type u} [ConvexSpace ℝ A] [ConvexSpace ℝ B] (f : A → B)
    (hf : IsAffineMap ℝ f) (n : ℕ) (x : (tupleSimplicial A) _⦋n⦌) :
    f (convexTupleBarycenter A n x) =
      convexTupleBarycenter B n ((tupleSimplicialMap f).app (op ⦋n⦌) x) :=
  hf.map_iConvexComb _ _

end Novikov
