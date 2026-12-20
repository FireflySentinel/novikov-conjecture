module

public import Novikov.PathTrace
public import Novikov.PathAbsoluteBound
public import Novikov.Terminal

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators NNReal ContDiff

theorem concatMotionPullback_front (n m : ℕ) (f : LocalForm) :
    concatMotionPullback n (m+1) f = motionPullback (chartAxes n) n (concatMotionPullback (n+1) m f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [concatMotionPullback_succ,ih,concatMotionPullback_succ]
    rw [show n+(m+1)=n+1+m by omega]

theorem WordBody.flip_pullback (b : WordBody) (p : Bool) : (b.flip p).pullback = b.pullback := by cases b <;> rfl

theorem WordBody.flipList_pullback (b : WordBody) (l : List AxisExtraction) : (b.flipList l).pullback = b.pullback := by
  induction l generalizing b with
  | nil => rfl
  | cons e l ih => rw [show b.flipList (e::l) = (b.flip e.vertical).flipList l from rfl,ih,WordBody.flip_pullback]

variable {G : Type*} [Group G]

theorem bodyPullbackList_compileTrace (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) (f : LocalForm) :
    bodyPullbackList (deferredBodies (compileTrace C p l)) f =
      concatMotionPullback p.n (intervalNumber l) f := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | translate g => exact ih (p.next (.translate g))
    | curvature =>
      change ((WordBody.multiplication (Gr.d (C.form p.n p.labels))).flipList (wordExtractions (compileTrace C p l))).pullback
        (bodyPullbackList (deferredBodies (compileTrace C p l)) f) = _
      rw [WordBody.flipList_pullback]
      exact ih p
    | interval k u =>
      change ((weightedBody (chartAxes p.n) p.n (C.coeff (p.n+1) (Fin.snoc p.labels 1)) k).flipList
        (wordExtractions (compileTrace C (p.next (.interval k u)) l))).pullback
          (bodyPullbackList (deferredBodies (compileTrace C (p.next (.interval k u)) l)) f) = _
      rw [WordBody.flipList_pullback,ih]
      exact (concatMotionPullback_front p.n (intervalNumber l) f).symm

theorem absoluteTimeForm_terminal (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G))
    (f : LocalForm) (v : ℤ → ℝ) :
    absoluteTimeForm p.n (intervalNumber l) (bodyPullbackList (deferredBodies (compileTrace C p l)) f) v =
      absoluteMotionHom p.n (intervalNumber l) (f (concatMotionCuts p.n (intervalNumber l)
        (shearCoordinates (inverseShears (cumulativeShears p.n (intervalNumber l))) v))) := by
  rw [bodyPullbackList_compileTrace,absoluteTimeForm_concatMotion]

private theorem ins_ins_self_local (i : ℤ) (f : Gr ℝ) : Gr.ins i (Gr.ins i f) = 0 := by
  ext I
  by_cases hi : i∈I <;> simp [Gr.ins_apply,hi]

theorem interior_square (S : Finset ℤ) (f : Gr ℝ) : Gr.interior S (Gr.interior S f) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [Gr.interior_apply]
  | insert i S hi ih =>
    have hh (g : Gr ℝ) : Gr.interior (insert i S) g = Gr.ins i g + Gr.interior S g := by rw [Gr.interior_apply,Finset.sum_insert hi,← Gr.interior_apply]
    rw [hh,hh,map_add,map_add,ins_ins_self_local,ih,zero_add,add_zero,Gr.ins_interior_anticommute S hi]
    abel

theorem interior_motionVertical (S : Finset ℤ) (j : ℤ) (hj : j∉S) (f : LocalForm) (v : ℤ → ℝ) :
    Gr.interior S (motionVertical S j f v) =
      Gr.omitAxis j (Gr.ins j (Gr.interior (insert j S) (f (moveCuts S j v)))) := by
  unfold motionVertical horizontal
  simp only
  have he (g : Gr ℝ) : Gr.interior (insert j S) g = Gr.ins j g + Gr.interior S g := by
    rw [Gr.interior_apply,Finset.sum_insert hj,← Gr.interior_apply]
  rw [← Gr.omitAxis_interior_comm S hj] 
  have hh (g : Gr ℝ) : Gr.omitAxis j (-g) = -Gr.omitAxis j g := by ext I; by_cases hi : j∈I <;> simp [Gr.omitAxis_apply,hi]
  rw [map_neg,hh]
  have h0 := interior_square (insert j S) (f (moveCuts S j v))
  rw [he] at h0
  rw [show Gr.interior S (Gr.interior (insert j S) (f (moveCuts S j v))) =
    -Gr.ins j (Gr.interior (insert j S) (f (moveCuts S j v))) by exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h0),hh,neg_neg]

theorem curvatureIntegral_motionVertical (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun w => c w i)) :
    curvatureIntegral j (pulledConnectionCoeff S j c) =
      integrateForm j (motionVertical S j (Gr.d (fun w => Gr.oneForm (c w)))) := by
  rw [curvatureIntegral_eq j _ (fun i => (pulledConnectionCoeff_smooth S j c hc i).of_le (by simp))]
  have he : (fun w => Gr.oneForm (pulledConnectionCoeff S j c w)) =
      motionPullback S j (fun w => Gr.oneForm (c w)) := funext fun v => (motion_pullback_oneForm S j c v).symm
  rw [he]
  congr 1
  funext v
  have H : Gr.d (motionPullback S j (fun w => Gr.oneForm (c w))) =
      motionPullback S j (Gr.d (fun w => Gr.oneForm (c w))) :=
    funext (motion_pullback_d S j _ ((Gr.GCD.oneForm hc).of_le (by simp)))
  rw [H]
  exact vertical_motionPullback _ _ _ _

end Novikov.PathCalculus
