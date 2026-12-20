module

public import Novikov.RawProductExpansion
public import Novikov.ComposedPairMeasure
public import Novikov.WordCoefficientContinuous

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open ScalarStep IntegratedWords Set Function

variable {G : Type*} [Group G]

theorem evaluateFirst_neg_family (C : ChartConnection G) (w : List (ExpandedOperator G)) (f : ChartFamily G)
    (hf : chartSmooth f) : evaluateFirst C w (-f) = -evaluateFirst C w f := by
  let F : SmoothChart G := ⟨f,hf⟩
  have h := congrArg Subtype.val (map_neg (smoothFirstWord C w) F)
  change (smoothFirstWord C w (-F)).val = -(smoothFirstWord C w F).val at h
  rw [smoothFirstWord_eval,smoothFirstWord_eval] at h
  exact h

theorem evaluateSecond_neg_family (C : ChartConnection G) (w : List (ExpandedOperator G)) (f : ChartFamily G)
    (hf : chartSmooth f) : evaluateSecond C w (-f) = -evaluateSecond C w f := by
  let F : SmoothChart G := ⟨f,hf⟩
  have h := congrArg Subtype.val (map_neg (smoothSecondWord C w) F)
  change (smoothSecondWord C w (-F)).val = -(smoothSecondWord C w F).val at h
  rw [smoothSecondWord_eval,smoothSecondWord_eval] at h
  exact h

variable {m : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (hu : u ∈ orthant m) (ht : ∀ t, 2 ≤ sideTime q t u)

theorem evaluateFirst_normal_family {C : ChartConnection G} (hC : Invariant C) (hq : NormalWord q.word)
    (f : ChartFamily G) (hf : chartSmooth f) :
    evaluateFirst C (expandWord (timeAssignment q.word u) g) f =
      if phase (expandedSide q u g .x) then -((kernelSide q u g hu ht .x).operator C f)
      else (kernelSide q u g hu ht .x).operator C f := by
  have h := normalize_apply hC (expandedSide q u g .x) (expandWord_ordered .x _ g (normal_assignment hq u))
    (kernelSide q u g hu ht .x).time (⟨f,hf⟩ : SmoothChart G)
  change (run C (program .x (expandWord (timeAssignment q.word u) g)) (⟨f,hf⟩ : SmoothChart G) : ChartFamily G) = _ at h
  rw [run_first,smoothFirstWord_eval] at h
  exact h

theorem evaluateSecond_normal_family {C : ChartConnection G} (hC : Invariant C) (hq : NormalWord q.word)
    (f : ChartFamily G) (hf : chartSmooth f) :
    evaluateSecond C (expandWord (timeAssignment q.word u) g) f =
      if phase (expandedSide q u g .y) then -((kernelSide q u g hu ht .y).operator C f)
      else (kernelSide q u g hu ht .y).operator C f := by
  have h := normalize_apply hC (expandedSide q u g .y) (expandWord_ordered .y _ g (normal_assignment hq u))
    (kernelSide q u g hu ht .y).time (⟨f,hf⟩ : SmoothChart G)
  change (run C (program .y (expandWord (timeAssignment q.word u) g)) (⟨f,hf⟩ : SmoothChart G) : ChartFamily G) = _ at h
  rw [run_second,smoothSecondWord_eval] at h
  exact h

variable {n : ℕ} (r : IntegratedWord n) (v : Times n) (b : Fin (n+1)→G)
    (hv : v∈orthant n) (hs : ∀ t, 2 ≤ sideTime r t v)
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (hq : NormalWord q.word) (hr : NormalWord r.word)

local notation "C" => R.connection τ
local notation "wq" => expandWord (timeAssignment q.word u) g
local notation "wr" => expandWord (timeAssignment r.word v) b
local notation "Q" => kernelSide q u g hu ht
local notation "R'" => kernelSide r v b hv hs

include hq hr

theorem evaluateFirst_append_normal (i : RowIndex G) (F : TestForm G) :
    i.eval (evaluateFirst C (wq++wr) F.charts) =
      (wordSign q u g .x * wordSign r v b .x) * i.eval ((Q .x).operator C ((R' .x).operator C F.charts)) := by
  let f := (R' .x).operator C F.charts
  have hf : chartSmooth f := ((AffineRegular.testForm F).smoothedWord R τ (R' .x)).smooth
  rw [evaluateFirst_append,evaluateFirst_normal_family r v b hv hs (R.invariant τ) hr F.charts F.smooth]
  by_cases hR : phase (expandedSide r v b .x)
  · rw [ite_eq_left hR,evaluateFirst_neg_family _ _ _ hf,
      evaluateFirst_normal_family q u g hu ht (R.invariant τ) hq f hf]
    by_cases hQ : phase (expandedSide q u g .x) <;> simp [hR,hQ,wordSign,RowIndex.eval,Gr.neg_apply,f]
  · rw [ite_eq_right hR,evaluateFirst_normal_family q u g hu ht (R.invariant τ) hq f hf]
    by_cases hQ : phase (expandedSide q u g .x) <;> simp [hR,hQ,wordSign,RowIndex.eval,Gr.neg_apply,f]

theorem evaluateSecond_append_normal (i : RowIndex G) (F : TestForm G) :
    i.eval (evaluateSecond C (wq++wr) F.charts) =
      (wordSign q u g .y * wordSign r v b .y) * i.eval ((R' .y).operator C ((Q .y).operator C F.charts)) := by
  let f := (Q .y).operator C F.charts
  have hf : chartSmooth f := ((AffineRegular.testForm F).smoothedWord R τ (Q .y)).smooth
  rw [evaluateSecond_append,evaluateSecond_normal_family q u g hu ht (R.invariant τ) hq F.charts F.smooth]
  by_cases hQ : phase (expandedSide q u g .y)
  · rw [ite_eq_left hQ,evaluateSecond_neg_family _ _ _ hf,
      evaluateSecond_normal_family r v b hv hs (R.invariant τ) hr f hf]
    by_cases hR : phase (expandedSide r v b .y) <;> simp [hR,hQ,wordSign,RowIndex.eval,Gr.neg_apply,f]
  · rw [ite_eq_right hQ,evaluateSecond_normal_family r v b hv hs (R.invariant τ) hr f hf]
    by_cases hR : phase (expandedSide r v b .y) <;> simp [hR,hQ,wordSign,RowIndex.eval,Gr.neg_apply,f]

open Sampling MeasureTheory MeasureTheory.VectorMeasure Bost Cut
open scoped VectorMeasure Matrix.Norms.Operator

variable [Countable G]
variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d]

theorem evaluateExpandedProduct_measure (hqreg : RegularTimes u) (hrreg : RegularTimes v)
    (p : Matrix d d (CutAlgebra α)) (i j : RowIndex G) (F H : TestForm G) (h : G) :
    evaluateExpandedCoefficient C (wordAction α d) (coefficientLift α d p) (wq++wr) (List.ofFn g++List.ofFn b)
      (i.test F) (j.test H) h =
    coefficientLiftCLM h (∫ᵛ x, x.1.eval F.charts * x.2.eval H.charts ∂•
      (composedPairWordRow C (fun _ => 1) (Q .x) (Q .y) (R' .x) (R' .y) (i,j)
        (((wordSign q u g .x * wordSign q u g .y) * (wordSign r v b .x * wordSign r v b .y)) •
          (wordBlock p (List.ofFn g) * wordBlock p (List.ofFn b))))) := by
  rw [composedPairWordRow_test _ _ _ _ _ _ R τ F H (kernelSide_valid g hu ht hqreg .x) (kernelSide_valid g hu ht hqreg .y)
    (kernelSide_valid b hv hs hrreg .x) (kernelSide_valid b hv hs hrreg .y)]
  simp only [evaluateExpandedCoefficient,coefficientAt_wordBlock,wordBlock_append,_root_.map_smul,coefficientLiftCLM_apply]
  change (((i.eval (evaluateFirst C (wq++wr) F.charts) * j.eval (evaluateSecond C (wq++wr) H.charts) : ℝ):ℂ) •
    coefficientLift α d (wordBlock p (List.ofFn g) * wordBlock p (List.ofFn b)) h) = _
  rw [evaluateFirst_append_normal q u g hu ht r v b hv hs R τ hq hr i F,
    evaluateSecond_append_normal q u g hu ht r v b hv hs R τ hq hr j H,smul_smul]
  let X := i.eval ((Q .x).operator C ((R' .x).operator C F.charts))
  let Y := j.eval ((R' .y).operator C ((Q .y).operator C H.charts))
  let B := coefficientLift α d (wordBlock p (List.ofFn g) * wordBlock p (List.ofFn b)) h
  change (((wordSign q u g .x * wordSign r v b .x * X) * (wordSign q u g .y * wordSign r v b .y * Y) : ℝ):ℂ) • B =
    (((X*Y)*((wordSign q u g .x*wordSign q u g .y)*(wordSign r v b .x*wordSign r v b .y)) : ℝ):ℂ) • B
  exact congrArg (fun z : ℝ => (z:ℂ) • B) (by ring)

end Novikov.PathCalculus
