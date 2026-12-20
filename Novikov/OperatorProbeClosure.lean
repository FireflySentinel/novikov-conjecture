module

public import Novikov.OperatorProbes
public import Novikov.TestFormOperators

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Function
open scoped ContDiff NNReal Classical

variable {X G : Type*} [Group G] {P : Submodule ℝ (X → ℝ)}

def ProbedChart (P : Submodule ℝ (X → ℝ)) (F : X → TestForm G) : Prop :=
  ∀ n (l : Fin (n+1)→G) (v : Fin n→ℝ), validCutCoordinates v →
    ProbedForm P univ (cutCoordinates v) (fun x => (F x).charts n l)

namespace ProbedChart

variable {F : X → TestForm G} (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)

theorem of_axes (hf : ∀ n (l : Fin (n+1)→G) (v : Fin n→ℝ), validCutCoordinates v →
    ProbedForm P (chartAxes n : Set ℤ) (cutCoordinates v) (fun x => (F x).charts n l)) :
    ProbedChart P F := by
  intro n l v hv I
  refine ⟨fun x => (F x).smooth n l I,fun q _ => ?_⟩
  by_cases hq : ∀ i∈q,i∈chartAxes n
  · exact (hf n l v hv I).mem q hq
  push Not at hq
  have e (x : X) : formCoordinateDerivs q (fun w => (F x).charts n l w I) (cutCoordinates v) = 0 := by
    rw [← localDerivs_coeff,localDerivs_zero_outside (F x).finiteDependence n l q hq]
    rfl
  simp_rw [e]
  exact P.zero_mem

theorem timed (hf : ProbedChart P F) (t : TimedOperator) :
    ProbedChart P (fun x => (F x).applyTimed R τ t) := by
  let C := R.connection τ
  apply of_axes
  intro n l v hv
  change ProbedForm P _ _ (fun x => applyTimed C t (F x).charts n l)
  have h := hf n l v hv
  have hω : Gr.GCD ∞ (C.form n l) := Gr.GCD.oneForm (C.smooth n l)
  cases t with
  | differential s => exact (h.exterior.add (h.mul_left _ hω)).restrict (subset_univ _)
  | curvature s => exact (h.mul_left _ (hω.d (by simp))).restrict (subset_univ _)
  | interval k s u =>
    let c := C.coeff (n+1) (Fin.snoc l 1)
    have hc : ∀ i, Gr.CD ∞ (fun w => c w i) := C.smooth _ _
    have hcurv := curvatureIntegral_smooth (n:ℤ) _ (pulledConnectionCoeff_smooth (chartAxes n) (n:ℤ) c hc)
    have h₁ := hf (n+1) (Fin.snoc l 1) (appendCuts v u) (appendCuts_valid v hv u)
    rw [← relative_moveCuts v hv u] at h₁
    have hw := ProbedForm.weighted _ _ h₁ c hc
    have hsub : (chartAxes n : Set ℤ) ⊆ {i : ℤ | i≠n} := by
      intro i hi
      exact ne_of_lt (Finset.mem_Ico.mp hi).2
    cases k with
    | K => exact (ProbedForm.eval n u (hw.horizontal n)).restrict hsub
    | H => exact (ProbedForm.eval n u (hw.vertical n)).restrict hsub
    | L => exact (ProbedForm.eval n u ((hw.horizontal n).mul_left _ hcurv)).restrict hsub
    | Y => exact (ProbedForm.eval n u ((hw.vertical n).mul_left _ hcurv).neg).restrict hsub

theorem first (hf : ProbedChart P F) (a : ExpandedOperator G) :
    ProbedChart P (fun x => (F x).applyFirstOp R τ a) := by
  cases a with
  | translation g => exact fun n l v hv => hf n (fun i => g⁻¹*l i) v hv
  | letter t =>
    by_cases ht : t.side = .x
    · simpa only [TestForm.applyFirstOp,ite_eq_left ht] using hf.timed R τ t
    · cases ho : t.odd with
      | false => simpa only [TestForm.applyFirstOp,ite_eq_right ht,ho,Bool.false_eq_true,ite_false] using hf
      | true =>
        simp only [TestForm.applyFirstOp,ite_eq_right ht,ho,ite_true]
        exact fun n l v hv => (hf n l v hv).bar

theorem firstWord (hf : ProbedChart P F) (w : List (ExpandedOperator G)) :
    ProbedChart P (fun x => (F x).evaluateFirstWord R τ w) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact ih.first R τ a

end ProbedChart

end Novikov.PathCalculus
