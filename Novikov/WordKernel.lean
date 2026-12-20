module

public import NovikovDefinitions.KernelEstimates

public import NovikovDefinitions.NormalWord

public import Novikov.ExpandedTime
public import Novikov.WordLift

@[expose] public section

noncomputable section

open MeasureTheory Bost Bost.CrossedProduct
open scoped Matrix Matrix.Norms.Operator Classical

namespace Novikov.PathCalculus

open ScalarStep IntegratedWords

variable {G : Type*} [Group G] {m : ℕ}

theorem rank_assignment_aux (u : ℕ → NNReal) (w : OperatorWord) (b : ℕ) :
    (timeAssignmentAux u w b).map TimedOperator.rank = w.map OperatorLetter.order := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,t⟩
    cases k <;> cases t <;> rw [timeAssignmentAux,List.map_cons,List.map_cons,ih] <;> rfl

theorem normal_assignment {w : OperatorWord} (h : NormalWord w) (u : Times m) :
    TimedNormal (timeAssignment w u) := by
  have hh : (w.map OperatorLetter.order).Pairwise (· ≤ ·) := List.pairwise_map.mpr h
  suffices h' : ((timeAssignment w u).map TimedOperator.rank).Pairwise (· ≤ ·) from
    List.pairwise_map.mp h'
  rw [timeAssignment,rank_assignment_aux]
  exact hh

def SmoothSupport (q : IntegratedWord m) : Prop :=
  ∀ s u, u ∈ orthant m → q.multiplier u ≠ 0 → 2 ≤ IntegratedWords.sideTime q s u

theorem smoothSupport_of_both {l : RawSeries} (h : ∀ s, HasSideSupport l s 2)
    {q : IntegratedWord m} (hq : q ∈ l m) : SmoothSupport q :=
  fun s u hu hm => le_of_not_gt fun e => hm (h s m q hq u hu e)

variable (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)





theorem abs_wordSign (s : Side) : |wordSign q u g s| = 1 := by
  unfold wordSign
  split <;> simp



variable {q u} (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u)

theorem kernelSide_valid (hr : RegularTimes u) (s : Side) :
    (kernelSide q u g hu ht s).valid :=
  SmoothedWord.valid_of_lengths _ hr (expandWord_lengths u hu q g s)

theorem kernelSide_jumps (s : Side) :
    (kernelSide q u g hu ht s).path.jumps.card ≤ m :=
  ((kernelSide q u g hu ht s).path_jumps).trans (intervalNumber_expand q u g s)

theorem signed_word_eval (s : Side) (hq : NormalWord q.word) {C : ChartConnection G}
    (hC : Invariant C) (i : RowIndex G) (f : TestForm G) :
    i.eval (run C (expandedSide q u g s) ⟨f.charts,f.smooth⟩) =
      wordSign q u g s * i.eval ((kernelSide q u g hu ht s).operator C f.charts) := by
  have ho := expandWord_ordered s (timeAssignment q.word u) g (normal_assignment hq u)
  have hm := (kernelSide q u g hu ht s).time
  have he := normalize_apply hC (expandedSide q u g s) ho hm ⟨f.charts,f.smooth⟩
  rw [he,wordSign]
  split <;> simp [RowIndex.eval,kernelSide]

theorem evaluateFirst_kernel [Countable G] (hr : RegularTimes u) (hq : NormalWord q.word)
    {C : ChartConnection G} (hC : Invariant C) (i : RowIndex G) (f : TestForm G) :
    i.eval (evaluateFirst C (expandWord (timeAssignment q.word u) g) f.charts) =
      wordSign q u g .x *
        (∫ᵛ x, x.eval f.charts ∂[Sampling.rowMul; (kernelSide q u g hu ht .x).rows C i]) := by
  rw [← SmoothedWord.integral_representation _ C i f (kernelSide_valid g hu ht hr .x),
    ← signed_word_eval g hu ht .x hq hC i f,expandedSide,run_first,smoothFirstWord_eval]

theorem evaluateSecond_kernel [Countable G] (hr : RegularTimes u) (hq : NormalWord q.word)
    {C : ChartConnection G} (hC : Invariant C) (i : RowIndex G) (f : TestForm G) :
    i.eval (evaluateSecond C (expandWord (timeAssignment q.word u) g) f.charts) =
      wordSign q u g .y *
        (∫ᵛ x, x.eval f.charts ∂[Sampling.rowMul; (kernelSide q u g hu ht .y).rows C i]) := by
  rw [← SmoothedWord.integral_representation _ C i f (kernelSide_valid g hu ht hr .y),
    ← signed_word_eval g hu ht .y hq hC i f,expandedSide,run_second,smoothSecondWord_eval]

section

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

theorem groupCoefficient_fst (α : IsometricAction ℂ G R) (p : CrossedProduct α) (l : List G) :
    (groupCoefficient α p l).1 = l.prod := by
  suffices H : ∀ b : G, ∀ a : R,
      (l.foldl (fun (h,c) t => (h*t,c * α h (p t))) (b,a)).1 = b * l.prod by
    exact (H 1 1).trans (one_mul _)
  induction l with
  | nil => simp
  | cons t l ih =>
    intro b a
    rw [List.foldl_cons,ih,List.prod_cons,mul_assoc]

end

open Cut

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d]

theorem coefficientAt_wordBlock (p : Matrix d d (CutAlgebra α)) (l : List G) (h : G) :
    coefficientAt (wordAction α d) (coefficientLift α d p) l h =
      coefficientLift α d (wordBlock p l) h := by
  rw [coefficientAt, groupCoefficient_fst, coefficientLift_word,single_apply]
  simp [eq_comm]

theorem evaluateTerm_kernel [Countable G] (hr : RegularTimes u) (hq : NormalWord q.word)
    {C : ChartConnection G} (hC : Invariant C) (p : Matrix d d (CutAlgebra α))
    (i j : RowIndex G) (f k : TestForm G) (h : G) :
    evaluateTerm C (wordAction α d) (coefficientLift α d p) q u g (i.test f) (j.test k) h =
      ((wordSign q u g .x *
        (∫ᵛ x, x.eval f.charts ∂[Sampling.rowMul; (kernelSide q u g hu ht .x).rows C i]) *
        (wordSign q u g .y *
        (∫ᵛ y, y.eval k.charts ∂[Sampling.rowMul; (kernelSide q u g hu ht .y).rows C j])) : ℝ) : ℂ) •
        coefficientLift α d (wordBlock p (List.ofFn g)) h := by
  simp only [evaluateTerm,RowIndex.test_eval,coefficientAt_wordBlock]
  exact congrArg (fun z : ℝ => (z:ℂ) • coefficientLift α d (wordBlock p (List.ofFn g)) h)
    (congrArg₂ (· * ·) (evaluateFirst_kernel g hu ht hr hq hC i f)
      (evaluateSecond_kernel g hu ht hr hq hC j k))

end Novikov.PathCalculus
