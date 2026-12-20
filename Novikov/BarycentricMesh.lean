module

public import Novikov.BarycentricSupport
public import Novikov.AffineSingularSimplices

@[expose] public section

noncomputable section

open Convexity CategoryTheory Opposite
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

def tupleCoordinateSpread {I : Type u} {n : ℕ}
    (x : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌) (D : ℝ) : Prop :=
  ∀ (i j : Fin (n+1)) (v : I), |(x i).weights v - (x j).weights v| ≤ D

lemma convexTupleBarycenter_weights {I : Type u} (n : ℕ)
    (x : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌) (v : I) :
    (convexTupleBarycenter (StdSimplex ℝ I) n x).weights v =
      ((n+1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n+1), (x i).weights v := by
  change ((StdSimplex.barycenter (K := ℝ) (M := Fin (n+1))).iConvexComb (show Fin (n+1)→StdSimplex ℝ I from x)).weights v = _
  rw [tupleSimplex_weights,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [StdSimplex.weights_barycenter_apply,Fintype.card_fin]

lemma tupleBarycenter_coordBounds {I : Type u} (n : ℕ)
    (x : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌) (v : I) (lo hi : ℝ)
    (h : ∀ i : Fin (n+1), lo ≤ (x i).weights v ∧ (x i).weights v ≤ hi) :
    lo ≤ (convexTupleBarycenter (StdSimplex ℝ I) n x).weights v ∧
      (convexTupleBarycenter (StdSimplex ℝ I) n x).weights v ≤ hi := by
  rw [convexTupleBarycenter_weights]
  have hcard : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i : Fin (n+1) => fun _ => (h i).1)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i : Fin (n+1) => fun _ => (h i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl hu
  constructor
  · rw [inv_mul_eq_div]
    exact (le_div_iff₀ hcard).mpr (by simpa [mul_comm] using hl)
  · rw [inv_mul_eq_div]
    exact (div_le_iff₀ hcard).mpr (by simpa [mul_comm] using hu)

lemma barycentricTuple_coordBounds {I : Type u} {n : ℕ}
    {x y : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌}
    (hxy : BarycentricTuple (convexTupleBarycenter (StdSimplex ℝ I)) n x y)
    (v : I) (lo hi : ℝ)
    (h : ∀ i : Fin (n+1), lo ≤ (x i).weights v ∧ (x i).weights v ≤ hi) :
    ∀ i : Fin (n+1), lo ≤ (y i).weights v ∧ (y i).weights v ≤ hi := by
  induction hxy with
  | base x => exact h
  | step x i y hy ih =>
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact tupleBarycenter_coordBounds _ _ _ _ _ h
    · exact ih (fun j => h (i.succAbove j)) j

lemma tupleBarycenter_coordinateDist {I : Type u} {n : ℕ}
    (x : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌) (D : ℝ) (hD : tupleCoordinateSpread x D)
    (j : Fin (n+1)) (v : I) :
    |(convexTupleBarycenter (StdSimplex ℝ I) n x).weights v - (x j).weights v| ≤
      (n:ℝ)/(n+1) * D := by
  rw [convexTupleBarycenter_weights]
  have he : ((n+1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n+1), (x i).weights v - (x j).weights v =
    ((n+1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n+1), ((x i).weights v-(x j).weights v) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sub]
    have hne : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [←mul_assoc,inv_mul_cancel₀ hne,one_mul]
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤((n+1:ℕ):ℝ)⁻¹)]
  have h₁ := Finset.abs_sum_le_sum_abs (fun i : Fin (n+1) => (x i).weights v - (x j).weights v) Finset.univ
  have h₂ : ∑ i : Fin (n+1), |(x i).weights v - (x j).weights v| ≤ n * D := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    rw [sub_self,abs_zero,add_zero]
    calc
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (n+1))).erase j, D :=
        Finset.sum_le_sum (fun i _ => hD i j v)
      _ = _ := by simp [Finset.card_erase_of_mem,Finset.mem_univ,nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity : 0 ≤ ((n+1:ℕ):ℝ)⁻¹)
  convert hh using 1
  push_cast
  ring

theorem barycentricTuple_mesh {I : Type u} {n : ℕ}
    {x y : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌}
    (hxy : BarycentricTuple (convexTupleBarycenter (StdSimplex ℝ I)) n x y) (D : ℝ) (hD : 0≤D)
    (hx : tupleCoordinateSpread x D) :
    tupleCoordinateSpread y ((n:ℝ)/(n+1)*D) := by
  induction hxy with
  | base x =>
    intro i j v
    have hij : i=j := by apply Fin.ext; omega
    simp [hij]
  | @step n x i y hy ih =>
    have hFace : tupleCoordinateSpread ((tupleSimplicial (StdSimplex ℝ I)).δ i x) D := by
      intro j k v
      exact hx (i.succAbove j) (i.succAbove k) v
    have hy' := ih hFace
    have hle : ((n:ℝ)/(n+1)*D) ≤ ((n+1:ℕ):ℝ)/((n+1:ℕ) + 1) * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      push_cast
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    let b := convexTupleBarycenter (StdSimplex ℝ I) (n+1) x
    let E : ℝ := ((n+1:ℕ):ℝ)/((n+1:ℕ)+1)*D
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hcross (v : I) (j : Fin (n+1)) : |b.weights v - (y j).weights v| ≤ E := by
      have hbound (k : Fin (n+1)) :
          b.weights v-E ≤ (((tupleSimplicial (StdSimplex ℝ I)).δ i x) k).weights v ∧
          (((tupleSimplicial (StdSimplex ℝ I)).δ i x) k).weights v ≤ b.weights v+E := by
        have hh := tupleBarycenter_coordinateDist x D hx (i.succAbove k) v
        change |b.weights v-(((tupleSimplicial (StdSimplex ℝ I)).δ i x) k).weights v| ≤ E at hh
        rw [abs_le] at hh
        constructor <;> linarith
      have hb := barycentricTuple_coordBounds hy v (b.weights v-E) (b.weights v+E) hbound j
      rw [abs_le]
      constructor <;> linarith
    intro j k v
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun k => ?_) k
      · change |b.weights v-b.weights v| ≤ E
        simpa
      · exact hcross v k
    · refine Fin.cases ?_ (fun k => ?_) k
      · change |(y j).weights v-b.weights v| ≤ E
        rw [abs_sub_comm]
        exact hcross v j
      · exact (hy' j k v).trans hle

end Novikov
