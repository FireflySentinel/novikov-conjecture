module

public import NovikovDefinitions.KernelEstimates

public import Novikov.RowSupremum
public import Novikov.KernelOrder

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Function
open scoped Matrix.Norms.Operator ENNReal Classical

variable {G X : Type*} [Group G] {N m : ℕ}
    (s : PositionField G N) (r : ℝ) (w z : SmoothedWord G) (h : G)





theorem PositionField.leftBad_order (q : IntegratedWord m) (u : Times m)
    (g : Fin (m+1) → G) (hu : u ∈ orthant m) (ht : ∀ a, 2 ≤ IntegratedWords.sideTime q a u) (i : RowIndex G) :
    s.leftBad r (kernelSide q u g hu ht .x) (List.ofFn g).prod i ↔
      s.bad r i.path (i.path.concatenate .x (prefixes (g 0) (intervals (timeAssignment q.word u) g))) := by
  rw [leftBad,kernelSide_first_order q u g hu ht i]

theorem PositionField.rightBad_order (q : IntegratedWord m) (u : Times m)
    (g : Fin (m+1) → G) (hu : u ∈ orthant m) (ht : ∀ a, 2 ≤ IntegratedWords.sideTime q a u) (i : RowIndex G) :
    s.rightBad r (kernelSide q u g hu ht .y) (List.ofFn g).prod i ↔
      s.bad r (i.path.translate (List.ofFn g).prod)
        ((i.path.translate (List.ofFn g).prod).concatenate .y
          (prefixes (g 0) (intervals (timeAssignment q.word u) g)).reverse) := by
  rw [rightBad,kernelSide_second_order q u g hu ht i]

theorem filterRows_smul (P : X → X → Prop) (a : ℝ) (L : Matrix X X ℝ) :
    filterRows P (a • L) = a • filterRows P L := by
  ext i j
  by_cases hp : P i j <;> simp [filterRows,hp]

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d]
    (C : ChartConnection G) (weight : RowIndex G → ℝ) (cells : X → Set (RowIndex G))
    (points : X → RowIndex G) (p : Matrix d d (CutAlgebra α)) (l : List G) (a : ℝ)

local notation "F" => sampledWord C weight cells points s.sample w z p l a

theorem sampledWord_leftBad :
    (fun i => (F).leftBad (s.sample.onSample points) r i) =
      fun i => s.leftBad r w l.prod (points i) := by
  funext i
  apply propext
  have e := s.bad_iff (points i).path w.path 1 l.prod r
  rw [Path.translate_one,translate_one] at e
  exact e.symm

theorem sampledWord_rightBad :
    (fun i => (F).rightBad (s.sample.onSample points) r i) =
      fun i => s.rightBad r z l.prod (points i) := by
  funext i
  apply propext
  have e := s.bad_iff (points i).path z.path l.prod 1 r
  rw [Path.translate_one,translate_one] at e
  exact e.symm

variable [Fintype X] (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))



private theorem product_bound {L R : Matrix X X ℝ} {a : ℝ} {b : ℝ} {M N : ℝ≥0∞}
    (hL : ‖L‖ₑ ≤ M) (hR : ‖R‖ₑ ≤ N) :
    ENNReal.ofReal (‖a • L‖ * ‖R‖ * b) ≤ ‖a‖ₑ * M * N * ENNReal.ofReal b := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm,ofReal_norm,enorm_smul]
  gcongr

include hC hd in
theorem sampledWord_bound :
    ENNReal.ofReal (F).weight ≤ rowProduct w z C weight p l a (fun _ => True) (fun _ => True) :=
  product_bound (w.sampledRows_enorm C weight cells points hC hd)
    (z.sampledRows_enorm C weight cells points hC hd)

include hC hd in
theorem sampledWord_left_bound :
    ENNReal.ofReal ((F).leftWeight (s.sample.onSample points) r) ≤
      rowProduct w z C weight p l a (s.leftBad r w l.prod) (fun _ => True) := by
  have e := sampledWord_leftBad s r w z C weight cells points p l a
  unfold SampleSummand.leftWeight
  simp only [show ∀ i, (F).leftBad (s.sample.onSample points) r i =
      s.leftBad r w l.prod (points i) from congrFun e]
  unfold sampledWord
  dsimp only
  rw [filterRows_smul]
  exact product_bound (w.filteredRows_enorm C weight cells points hC hd _)
    (z.sampledRows_enorm C weight cells points hC hd)

include hC hd in
theorem sampledWord_right_bound :
    ENNReal.ofReal ((F).rightWeight (s.sample.onSample points) r) ≤
      rowProduct w z C weight p l a (fun _ => True) (s.rightBad r z l.prod) := by
  have e := sampledWord_rightBad s r w z C weight cells points p l a
  unfold SampleSummand.rightWeight
  simp only [show ∀ i, (F).rightBad (s.sample.onSample points) r i =
      s.rightBad r z l.prod (points i) from congrFun e]
  exact product_bound (w.sampledRows_enorm C weight cells points hC hd)
    (z.filteredRows_enorm C weight cells points hC hd _)

end Novikov.PathCalculus
