module

public import Novikov.TupleCompression
public import Novikov.WordBracketSlots

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal
open Function

variable {G : Type*} [Group G]

def expandedLeading (u : ℕ→ℝ≥0) (b : ℕ→G) (w : OperatorWord) (i j : ℕ) : List (ExpandedOperator G) :=
  .translation (b j) :: expandAssignedAux u b w i (j+1)

omit [Group G] in
theorem expandedLeading_append (u : ℕ→ℝ≥0) (b : ℕ→G) (w v : OperatorWord) (i j : ℕ) :
    expandedLeading u b (w++v) i j =
      expandedLeading u b w i j ++ expandAssignedAux u b v (i+wordIntervals w) (j+1+wordIntervals w) := by
  simp [expandedLeading,expandAssignedAux_append,List.cons_append]

omit [Group G] in
theorem expandedLeading_lastTranslation (u : ℕ→ℝ≥0) (b : ℕ→G) (w : OperatorWord) (i j : ℕ)
    (hw : ∀ q∈w,q.kind≠.D) :
    ∃ (P : List (ExpandedOperator G)) (o : List Side), (∀ q∈P,q.noDifferential) ∧
      ∀ a : G, expandedLeading u (update b (j+wordIntervals w) a) w i j =
        P++[.translation a]++curvatureWord o := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨[],[],by simp,by intro a; simp [expandedLeading,wordIntervals,expandAssignedAux,timeAssignmentAux,expandWordAux,curvatureWord]⟩
  | append_singleton w q ih =>
    have hw' : ∀ q∈w,q.kind≠.D := fun q hq => hw q (by simp [hq])
    have hq : q.kind≠.D := hw q (by simp)
    obtain ⟨P,o,hP,hEq⟩ := ih hw'
    by_cases ho : q.kind=.O
    · refine ⟨P,o++[q.side],hP,?_⟩
      intro a
      have he : wordIntervals (w++[q])=wordIntervals w := by
        rw [wordIntervals_append]
        simp [wordIntervals,ho,OperatorKind.intervalCount]
      rw [he,expandedLeading_append,hEq]
      have hq' : expandAssignedAux u (update b (j+wordIntervals w) a) [q] (i+wordIntervals w) (j+1+wordIntervals w) = [.letter (.curvature q.side)] := by
        rcases q with ⟨k,s⟩
        change k=.O at ho
        subst k
        rfl
      rw [hq']
      simp [curvatureWord,List.append_assoc]
    · have hq' : q.kind.intervalCount=1 := by
        rcases q with ⟨k,s⟩
        cases k <;> first | rfl | exact False.elim (hq rfl) | exact False.elim (ho rfl)
      let P' := expandedLeading u b w i j ++ [.letter (timedOf q (u (i+wordIntervals w)))]
      have hd (a : G) : expandedLeading u (update b (j+wordIntervals (w++[q])) a) w i j = expandedLeading u b w i j := by
        unfold expandedLeading
        have hn : j ≠ j+wordIntervals (w++[q]) := by
          rw [wordIntervals_append,show wordIntervals [q]=1 from hq']; omega
        rw [update_of_ne hn]
        congr 1
        apply expandAssignedAux_congr
        · intros; rfl
        · intro k hk hk'
          apply update_of_ne
          rw [wordIntervals_append,show wordIntervals [q]=1 from hq']
          omega
      have htyped : (ExpandedOperator.letter (timedOf q (u (i+wordIntervals w))) : ExpandedOperator G).noDifferential := by
        rcases q with ⟨k,s⟩
        cases k <;> trivial
      refine ⟨P',[],?_,?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr|hr
        · rcases List.mem_cons.mp hr with rfl|hr
          · trivial
          · exact expandAssignedAux_noDifferential _ _ w i (j+1) hw' r hr
        · have he := List.mem_singleton.mp hr
          rw [he]
          exact htyped
      · intro a
        rw [expandedLeading_append,hd,expandAssignedAux_cons,expandedOf_eq]
        have he' : j+wordIntervals (w++[q])=j+1+wordIntervals w := by
          rw [wordIntervals_append,show wordIntervals [q]=1 from hq']; omega
        rw [← he',update_self]
        simp [P',afterLetter,hq',expandAssignedAux,timeAssignmentAux,expandWordAux,curvatureWord,List.append_assoc]

end Novikov.PathCalculus
