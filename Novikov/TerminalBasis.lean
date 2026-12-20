module

public import NovikovDefinitions.KernelEstimates

public import Novikov.Terminal

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal

variable {G : Type*} [Group G]

namespace FullChart

def agreeing (a : ℝ) (c d : FullChart G) : Prop :=
  c.1 = d.1 ∧ ∀ i j, i.val = j.val → a < c.2.cuts i → c.2.cuts i = d.2.cuts j

omit [Group G] in
theorem agreeing.append {a : ℝ} {c d : FullChart G} (h : agreeing a c d)
    (g : G) (u : ℝ≥0) : agreeing (a-u) ⟨c.1+1,c.2.append g u⟩ ⟨d.1+1,d.2.append g u⟩ := by
  rcases c with ⟨n,c⟩
  rcases d with ⟨m,d⟩
  have eq : n=m := h.1
  subst m
  refine ⟨rfl,?_⟩
  intro i j he
  have he' : i = j := Fin.ext he
  subst j
  change Fin (n+1) at i
  induction i using Fin.lastCases with
  | last => simp [Chart.append]
  | cast i =>
    simp only [Chart.append,Fin.snoc_castSucc,sub_lt_sub_iff_right]
    intro hi
    exact congrArg (· - (u:ℝ)) (h.2 i i rfl hi)

theorem agreeing.terminal {a : ℝ} {c d : FullChart G} (h : agreeing a c d)
    (l : List (SingleLetter G)) :
    agreeing (a-elapsed l) (c.terminal l) (d.terminal l) := by
  induction l generalizing c d a with
  | nil => simpa [elapsed,FullChart.terminal]
  | cons b l ih =>
    rw [terminal_cons,terminal_cons,elapsed,List.map_cons,List.sum_cons,← sub_sub]
    cases b with
    | curvature =>
      simp only [SingleLetter.duration, sub_zero]
      exact ih h
    | translate g =>
      simp only [SingleLetter.duration, sub_zero]
      exact ih (show agreeing a (c.next (.translate g)) (d.next (.translate g)) from h)
    | interval k u => exact ih (h.append 1 u)



omit [Group G] in
theorem axisAt_eq (c : FullChart G) (h : StrictMono c.2.cuts) (i : Fin c.1) :
    c.axisAt (c.2.cuts i) = (i.val : ℤ) := by
  have e : {j : ℤ | ∃ k, c.2.cuts k = c.2.cuts i ∧ j = (k.val:ℤ)} = {(i.val:ℤ)} := by
    ext j
    simp [h.injective.eq_iff]
  rw [axisAt,e,csInf_singleton]

omit [Group G] in
theorem axisAt_eq_of_agreeing {a t : ℝ} {c d : FullChart G}
    (h : agreeing a c d) (h' : agreeing a d c) (ht : a < t) :
    c.axisAt t = d.axisAt t := by
  apply congrArg sInf
  ext j
  constructor
  · rintro ⟨i,hi,hj⟩
    let k : Fin d.1 := Fin.cast h.1 i
    exact ⟨k,(h.2 i k rfl (ht.trans_eq hi.symm)).symm.trans hi,hj⟩
  · rintro ⟨i,hi,hj⟩
    let k : Fin c.1 := Fin.cast h'.1 i
    exact ⟨k,(h'.2 i k rfl (ht.trans_eq hi.symm)).symm.trans hi,hj⟩



omit [Group G] in
theorem liftedBasis_eq (c : FullChart G) (hc : Chart.Regular c.2.cuts)
    (J : Finset (Fin c.2.path.jumps.card)) :
    c.liftedBasis c.2.path J = basisMonomial (J.map (c.2.survivor hc).toEmbedding) := by
  have he : J.image (fun j => c.axisAt ((Chart.canonical c.2.path).cuts j)) =
      axesMonomial (J.map (c.2.survivor hc).toEmbedding) := by
    rw [axesMonomial,Finset.map_map,Finset.map_eq_image]
    apply Finset.image_congr
    intro j _
    dsimp only
    rw [← Chart.survivor_eq _ hc, axisAt_eq _ hc.1]
    rfl
  exact Gr.ext fun I => by simp only [liftedBasis,basisMonomial,he,Gr.mk_apply]

theorem terminal_liftedBasis {c d : FullChart G} (he : c.1 = d.1)
    (l : List (SingleLetter G)) (ht : 1 ≤ elapsed l)
    (p : Path G) (J : Finset (Fin p.jumps.card)) :
    (c.terminal l).liftedBasis p J = (d.terminal l).liftedBasis p J := by
  have h : agreeing 0 c d := ⟨he,fun i _ _ hi => ((c.2.nonpos i).not_gt hi).elim⟩
  have h' : agreeing 0 d c := ⟨he.symm,fun i _ _ hi => ((d.2.nonpos i).not_gt hi).elim⟩
  have e : (fun j => (c.terminal l).axisAt ((Chart.canonical p).cuts j)) =
      fun j => (d.terminal l).axisAt ((Chart.canonical p).cuts j) := by
    funext j
    exact axisAt_eq_of_agreeing (h.terminal l) (h'.terminal l)
      (by linarith [((Chart.canonical_interior p).2 j).1])
  unfold liftedBasis
  rw [e]



theorem eval_terminal_test (C : ChartConnection G) (c : FullChart G)
    (l : List (SingleLetter G)) (hc : Chart.Regular (c.terminal l).2.cuts)
    (p : Path G) (he : (c.terminal l).2.path = p)
    (f : TestForm G) :
    c.eval (applySingleWord C l f.charts) =
      ∑ J : Finset (Fin p.jumps.card), (RowIndex.ofPath p J).eval f.charts •
        c.eval (applySingleWord C l (constantForm ((c.terminal l).liftedBasis p J))) := by
  subst p
  rw [eval_trace]
  have ht : (c.terminal l).eval f.charts =
      ∑ J : Finset (Fin (c.terminal l).2.path.jumps.card),
        (RowIndex.ofPath (c.terminal l).2.path J).eval f.charts •
          (c.terminal l).liftedBasis (c.terminal l).2.path J := by
    simp only [liftedBasis_eq _ hc]
    exact test_chart_expansion f (c.terminal l).2 hc
  rw [ht,map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [eval_trace,map_smul]
  rfl

end FullChart

end Novikov.PathCalculus
