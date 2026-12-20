module

public import Novikov.RawProductExpansion

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords
open scoped NNReal

variable {G : Type*} [Group G]

def TimedOperator.swap : TimedOperator → TimedOperator
  | .interval k s t => .interval k s.other t
  | .differential s => .differential s.other
  | .curvature s => .curvature s.other

def ExpandedOperator.swap : ExpandedOperator G → ExpandedOperator G
  | .translation g => .translation g⁻¹
  | .letter a => .letter a.swap

def reverseExpanded (w : List (ExpandedOperator G)) := w.reverse.map ExpandedOperator.swap

theorem smoothFirstWord_append (C : ChartConnection G) (w z : List (ExpandedOperator G)) (f : SmoothChart G) :
    smoothFirstWord C (w++z) f = smoothFirstWord C w (smoothFirstWord C z f) := by
  apply Subtype.ext
  simp only [smoothFirstWord_eval,evaluateFirst_append]

theorem smoothSecondWord_append (C : ChartConnection G) (w z : List (ExpandedOperator G)) (f : SmoothChart G) :
    smoothSecondWord C (w++z) f = smoothSecondWord C z (smoothSecondWord C w f) := by
  apply Subtype.ext
  simp only [smoothSecondWord_eval,evaluateSecond_append]

def ExpandedEq (C : ChartConnection G) (w z : List (ExpandedOperator G)) : Prop :=
  (∀ f : SmoothChart G, smoothFirstWord C w f = smoothFirstWord C z f) ∧
  (∀ f : SmoothChart G, smoothSecondWord C w f = smoothSecondWord C z f)

theorem ExpandedEq.refl (C : ChartConnection G) (w : List (ExpandedOperator G)) :
    ExpandedEq C w w := ⟨fun _ => rfl,fun _ => rfl⟩

theorem ExpandedEq.trans {C : ChartConnection G} {w z t : List (ExpandedOperator G)}
    (hw : ExpandedEq C w z) (hz : ExpandedEq C z t) : ExpandedEq C w t :=
  ⟨fun f => (hw.1 f).trans (hz.1 f),fun f => (hw.2 f).trans (hz.2 f)⟩

theorem ExpandedEq.prepend {C : ChartConnection G} {w z : List (ExpandedOperator G)}
    (hw : ExpandedEq C w z) (v : List (ExpandedOperator G)) :
    ExpandedEq C (v++w) (v++z) := by
  constructor <;> intro f
  · rw [smoothFirstWord_append,smoothFirstWord_append,hw.1]
  · rw [smoothSecondWord_append,smoothSecondWord_append,hw.2]

theorem ExpandedEq.append {C : ChartConnection G} {w z : List (ExpandedOperator G)}
    (hw : ExpandedEq C w z) (v : List (ExpandedOperator G)) :
    ExpandedEq C (w++v) (z++v) := by
  constructor <;> intro f
  · rw [smoothFirstWord_append,smoothFirstWord_append,hw.1]
  · rw [smoothSecondWord_append,smoothSecondWord_append,hw.2]

theorem expandedEq_instant (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : ExpandedOperator G) (ha : a.instantaneous) (g : G) :
    ExpandedEq (R.connection τ) [a,.translation g] [.translation g,a] := by
  constructor <;> intro f <;> apply Subtype.ext
  · rw [smoothFirstWord_eval,smoothFirstWord_eval,translation_instant_first R τ a ha g f.1 f.2]
  · rw [smoothSecondWord_eval,smoothSecondWord_eval,translation_instant_second R τ a ha g f.1 f.2]

omit [Group G] in
theorem expandAssignedAux_single (u : ℕ→ℝ≥0) (g : ℕ→G) (a : OperatorLetter) (i j : ℕ) :
    expandAssignedAux u g [a] i j = expandedOf (g j) a (u i) := by
  rw [expandAssignedAux_cons]
  simp [expandAssignedAux,timeAssignmentAux,expandWordAux]

theorem reverseExpanded_append (w v : List (ExpandedOperator G)) :
    reverseExpanded (w++v) = reverseExpanded v ++ reverseExpanded w := by
  simp [reverseExpanded]

theorem reverseExpanded_step (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : OperatorLetter) (t : ℝ≥0) (b : G) (v : ℕ→ℝ≥0) (h : ℕ→G) (w : OperatorWord) (k l : ℕ)
    (ht : a.kind.intervalCount=1 → t=v k) (hb : a.kind.intervalCount=1 → b⁻¹=h l) :
    ExpandedEq (R.connection τ)
      (reverseExpanded (expandedOf b a t) ++ expandedLeading v h w (k+a.kind.intervalCount) (l+a.kind.intervalCount))
      (expandedLeading v h (adjointLetter a::w) k l) := by
  unfold expandedLeading
  rw [expandAssignedAux_cons]
  rcases a with ⟨r,s⟩
  cases r
  all_goals
    try
      rw [ht rfl]
      simp only [expandedOf,timedOf,reverseExpanded,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.map_cons,List.map_nil,ExpandedOperator.swap,TimedOperator.swap,adjointLetter,hb rfl]
      exact ExpandedEq.refl _ _
  · exact (expandedEq_instant R τ (.letter (.differential s.other)) trivial (h l)).append
      (expandAssignedAux v h w k (l+1))
  · exact (expandedEq_instant R τ (.letter (.curvature s.other)) trivial (h l)).append
      (expandAssignedAux v h w k (l+1))

theorem reverseExpanded_leading (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (u v : ℕ→ℝ≥0) (g h : ℕ→G) (w : OperatorWord) (i j k l : ℕ)
    (ht : ∀ a b : ℕ, a+b+1=wordIntervals w → u (i+a)=v (k+b))
    (hg : ∀ a b : ℕ, a+b=wordIntervals w → (g (j+a))⁻¹=h (l+b)) :
    ExpandedEq (R.connection τ) (reverseExpanded (expandedLeading u g w i j))
      (expandedLeading v h (adjointWord w) k l) := by
  induction w using List.reverseRecOn generalizing k l with
  | nil =>
    have h0 : (g j)⁻¹ = h l := hg 0 0 rfl
    change ExpandedEq _ [.translation (g j)⁻¹] [.translation (h l)]
    rw [h0]
    exact ExpandedEq.refl _ _
  | append_singleton w a ih =>
    have hl : wordIntervals (w++[a]) = wordIntervals w + a.kind.intervalCount := by
      rw [wordIntervals_append]
      rfl
    have hstar : adjointWord (w++[a]) = adjointLetter a :: adjointWord w := by simp [adjointWord]
    rw [hstar,expandedLeading_append,expandAssignedAux_single,reverseExpanded_append]
    apply ExpandedEq.trans ((ih (k+a.kind.intervalCount) (l+a.kind.intervalCount) ?_ ?_).prepend _)
    · apply reverseExpanded_step
      · intro he
        simpa only [Nat.add_zero] using ht (wordIntervals w) 0 (by omega)
      · intro he
        simpa only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1] using hg (wordIntervals w+1) 0 (by omega)
    · intro a' b' he
      rw [Nat.add_assoc]
      exact ht _ _ (by omega)
    · intro a' b' he
      rw [Nat.add_assoc]
      exact hg _ _ (by omega)


variable {m : ℕ}

def reverseIncrements (m : ℕ) (G : Type*) [Group G] : (Fin (m+1) → G) ≃ (Fin (m+1) → G) where
  toFun g i := (g i.rev)⁻¹
  invFun g i := (g i.rev)⁻¹
  left_inv := by intro g; funext i; simp
  right_inv := by intro g; funext i; simp

theorem reverseIncrements_apply (g : Fin (m+1) → G) (i : Fin (m+1)) :
    reverseIncrements m G g i = (g i.rev)⁻¹ := rfl

theorem reverseIncrements_list (g : Fin (m+1) → G) :
    List.ofFn (reverseIncrements m G g) = (List.ofFn g).reverse.map Inv.inv := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp only [List.getElem_ofFn,reverseIncrements_apply,List.getElem_map,List.getElem_reverse]
  congr 2
  apply Fin.ext
  simp [Fin.val_rev]

theorem reverseExpanded_word (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G) :
    ExpandedEq (R.connection τ) (reverseExpanded (expandWord (timeAssignment q.word u) g))
      (expandWord (timeAssignment (starWord q).word (reverseTimes u)) (reverseIncrements m G g)) := by
  apply reverseExpanded_leading R τ (timeFunction u) (timeFunction (reverseTimes u))
    (incrementFunction g) (incrementFunction (reverseIncrements m G g)) q.word 0 0 0 0
  · intro a b h
    rw [q.length_eq] at h
    simp only [timeFunction,zero_add,dite_eq_left (show a < m by omega),dite_eq_left (show b < m by omega),reverseTimes]
    congr 2
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · intro a b h
    rw [q.length_eq] at h
    simp only [incrementFunction,zero_add,dite_eq_left (show a < m+1 by omega),dite_eq_left (show b < m+1 by omega),
      reverseIncrements_apply]
    congr 2
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

end Novikov.PathCalculus
