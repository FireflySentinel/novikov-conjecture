module

public import Novikov.PathCore
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

open scoped NNReal BigOperators

namespace Novikov.PathCalculus

abbrev Lengths := List ℝ≥0

def shiftCuts (v : List ℝ) (u : ℝ≥0) : List ℝ := v.map (fun t : ℝ => t-(u : ℝ)) ++ [-(u : ℝ)]

def concatenatedCuts (v : List ℝ) (u : Lengths) : List ℝ := u.foldl shiftCuts v

def priorTimes (t : ℝ≥0) : Lengths → List ℝ
  | [] => []
  | u :: l => (t : ℝ) :: priorTimes (t+u) l

@[simp] theorem priorTimes_append (t : ℝ≥0) (w z : Lengths) :
    priorTimes t (w++z) = priorTimes t w ++ priorTimes (t+w.sum) z := by
  induction w generalizing t with
  | nil => simp [priorTimes]
  | cons a w ih =>
    simp only [List.cons_append,List.sum_cons,priorTimes,List.cons.injEq,true_and,ih]
    rw [add_assoc]

@[simp] theorem concatenatedCuts_append (v : List ℝ) (w z : Lengths) :
    concatenatedCuts v (w++z) = concatenatedCuts (concatenatedCuts v w) z := by simp [concatenatedCuts]

theorem concatenatedCuts_absolute (v : List ℝ) (u : Lengths) :
    concatenatedCuts v u = (v ++ priorTimes 0 u).map (fun t => t-(u.sum : ℝ)) := by
  induction u using List.reverseRecOn with
  | nil => simp [concatenatedCuts,priorTimes]
  | append_singleton a l ih =>
    rw [concatenatedCuts_append,ih]
    simp only [concatenatedCuts,List.foldl_cons,List.foldl_nil,shiftCuts,List.map_map,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,priorTimes_append,priorTimes,zero_add,List.map_append,NNReal.coe_add,List.map_cons,List.map_nil]
    simp only [Function.comp_def]
    have h : (fun t : ℝ => t - (a.sum : ℝ) - (l : ℝ)) = (fun t : ℝ => t - ((a.sum : ℝ) + l)) := by
      funext t; ring
    rw [h, List.append_assoc]
    congr 1
    ring

theorem priorTimes_length (t : ℝ≥0) (u : Lengths) : (priorTimes t u).length = u.length := by induction u generalizing t <;> simp_all [priorTimes]

theorem priorTimes_last_lt (t : ℝ≥0) (u : Lengths) : ∀ z ∈ priorTimes t u, z ≤ (t+u.sum : ℝ≥0) := by
  induction u generalizing t with
  | nil => simp [priorTimes]
  | cons a l ih =>
    intro z hz
    simp only [priorTimes,List.mem_cons] at hz
    rcases hz with rfl | hz
    · norm_cast
      exact le_add_of_nonneg_right zero_le
    · simpa [List.sum_cons,add_assoc] using ih (t+a) z hz

variable {G : Type*} [Group G]

omit [Group G] in
@[simp] theorem chart_append_cuts {n : ℕ} (c : Chart G n) (g : G) (u : ℝ≥0) :
    List.ofFn (c.append g u).cuts = shiftCuts (List.ofFn c.cuts) u := by
  unfold Chart.append shiftCuts
  rw [List.ofFn_succ']
  simp [List.map_ofFn,Function.comp_def,List.concat_eq_append]

def absoluteTimeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if j ≤ i then 1 else 0

theorem absoluteTimeMatrix_triangular (n : ℕ) : (absoluteTimeMatrix n).IsLowerTriangular := by
  intro i j h
  change i < j at h
  simp [absoluteTimeMatrix, not_le_of_gt h]

theorem absoluteTimeMatrix_det (n : ℕ) : (absoluteTimeMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (absoluteTimeMatrix_triangular n)]
  simp [absoluteTimeMatrix]

theorem absoluteTimeMatrix_apply (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    Matrix.mulVec (absoluteTimeMatrix n) u i = ∑ j ∈ Finset.Iic i, u j := by
  simp [Matrix.mulVec,dotProduct,absoluteTimeMatrix]
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp

end Novikov.PathCalculus
