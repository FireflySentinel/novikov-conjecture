module

public import Novikov.TraceJetSupport
public import Novikov.TransportProduct

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal

variable {G : Type*}

theorem shearCoordinates_cancel (l : List (ℤ × ℤ × ℝ)) (h : ∀ a ∈ l, a.1 ≠ a.2.1) (v : ℤ → ℝ) :
    shearCoordinates (inverseShears l) (shearCoordinates l v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [show inverseShears (a::l) = inverseShears l ++ [(a.1,a.2.1,-a.2.2)] by simp [inverseShears],
      shearCoordinates_append]
    change shearCuts a.1 a.2.1 (-a.2.2) (shearCoordinates (inverseShears l)
      (shearCoordinates l (shearCuts a.1 a.2.1 a.2.2 v))) = v
    rw [ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    have ha := h a (by simp)
    unfold shearCuts
    simp only [update_self,update_of_ne (Ne.symm ha),update_idem]
    rw [show v a.1 + a.2.2*v a.2.1 + (-a.2.2)*v a.2.1 = v a.1 by ring,update_eq_self]

theorem concatMotionCuts_front (n m : ℕ) (v : ℤ → ℝ) :
    concatMotionCuts n (m+1) v = concatMotionCuts (n+1) m (moveCuts (chartAxes n) n v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [concatMotionCuts,ih]
    conv_rhs => rw [concatMotionCuts]
    rw [show n+(m+1)=n+1+m by omega]

theorem moveCuts_extractionCuts (n : ℕ) (l : List AxisExtraction)
    (h : ∀ e∈l,(n:ℤ)<e.axis) (v : ℤ → ℝ) :
    moveCuts (chartAxes n) n (extractionCuts l v) = extractionCuts l (moveCuts (chartAxes n) n v) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hax : a.axis ∉ chartAxes n := fun he => not_lt_of_ge ha.le (Finset.mem_Ico.mp he).2
    change moveCuts (chartAxes n) n (extractionCuts l (update v a.axis a.time)) =
      extractionCuts l (update (moveCuts (chartAxes n) n v) a.axis a.time)
    rw [ih (fun e he => h e (List.mem_cons_of_mem _ he)),moveCuts_comm_update _ ha.ne' hax]

variable [Group G]

theorem FullChart.terminalCuts (p : FullChart G) (l : List (SingleLetter G)) :
    concatMotionCuts p.1 (intervalNumber l) (extractionCuts (traceExtractions p.1 l)
      (cutCoordinates p.2.cuts)) = cutCoordinates (p.terminal l).2.cuts := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | translate g => exact ih (p.next (.translate g))
    | curvature => exact ih p
    | interval k u =>
      change concatMotionCuts p.1 (intervalNumber l+1) (extractionCuts (traceExtractions (p.1+1) l)
        (update (cutCoordinates p.2.cuts) p.1 u)) = cutCoordinates ((p.next (.interval k u)).terminal l).2.cuts
      rw [concatMotionCuts_front,moveCuts_extractionCuts _ _ (fun e he => by
        have hh := traceExtractions_axes (p.1+1) l e he
        omega), FullChart.coordinates_append p.2 1 u]
      exact ih (p.next (.interval k u))

omit [Group G] in
theorem prefixTime_traceAtInput (p : TraceChart G) (l : List (SingleLetter G)) (v : Fin p.n → ℝ) :
    prefixTime p.n (intervalNumber l) (traceAtInput p l v) = elapsed l := by
  have hsum := traceExtractions_sum p.n l (cutCoordinates v)
  rw [prefixTime,←hsum]
  split_ifs with h
  · simp [h]
  · rw [traceAtInput,cumulativeShears_coordinates,ite_eq_left (by omega),
      show ((((p.n+intervalNumber l:ℕ):ℤ)-1)-(p.n:ℤ)).toNat+1 = intervalNumber l by omega]
    simp only [Nat.cast_add]

theorem FullChart.traceAtInput_physical (p : FullChart G) (l : List (SingleLetter G))
    (j : Fin (p.terminal l).1) :
    let q : TraceChart G := ⟨p.1,p.2.labels⟩
    physicalCuts p.1 (traceAtInput q l p.2.cuts) j.val = (p.terminal l).2.cuts j + elapsed l := by
  intro q
  have hj : (j.val:ℤ) ∈ chartAxes (p.1+intervalNumber l) := by
    rw [← p.terminal_dimension l]
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have he := prefixAbsoluteCuts_physical q.n (intervalNumber l) (intervalNumber l) le_rfl
    (traceAtInput q l p.2.cuts) j.val hj
  rw [prefixTime_traceAtInput,traceAtInput,
    shearCoordinates_cancel _ (cumulativeShears_valid _ _)] at he
  change concatMotionCuts p.1 (intervalNumber l)
    (extractionCuts (traceExtractions p.1 l) (cutCoordinates p.2.cuts)) j.val = _ at he
  rw [p.terminalCuts,cutCoordinates_axis] at he
  exact (eq_sub_iff_add_eq.mp he).symm

end Novikov.PathCalculus

namespace Novikov.CurvatureParameters

open PathCalculus

variable {G : Type*} [Group G] [DecidableEq G] [PseudoMetricSpace G]

theorem traceAtInput_integral (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (τ : Set.Icc (0:ℝ) 1)
    (i : RowIndex G) (w : SmoothedWord G) :
    let q : TraceChart G := ⟨i.full.1,i.full.2.labels⟩
    let v := traceAtInput q w.letters i.full.2.cuts
    let Q := terminalTrace q w.letters
    (∫ s in (0:ℝ)..prefixTime q.n (intervalNumber w.letters) v,
      p.motionRate Q.labels (fun j => physicalCuts q.n v j.val-s) τ) =
        rowTransportLog (p.connection τ) w i := by
  intro q v Q
  rw [rowTransportLog,p.transportProduct_eq_exp hdist,Real.log_exp]
  unfold Q v
  rw [prefixTime_traceAtInput]
  have he : terminalTrace q w.letters =
      ⟨(i.full.terminal w.letters).1,(i.full.terminal w.letters).2.labels⟩ :=
    i.full.terminalTrace_eq _
  let hh (a : TraceChart G) (s : ℝ) := p.motionRate a.labels (fun j => physicalCuts q.n v j.val-s) τ
  apply intervalIntegral.integral_congr
  intro s _
  refine (congrArg (fun a => hh a s) he).trans ?_
  exact congrArg (fun x => p.motionRate (i.full.terminal w.letters).2.labels x τ)
    (funext fun j => congrArg (fun a => a-s) (i.full.traceAtInput_physical w.letters j))

end Novikov.CurvatureParameters
