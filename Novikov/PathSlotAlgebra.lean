module

public import Novikov.PathSlotIBP

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal

variable {G : Type*} [Group G]

theorem wordScalar_replace_curvatureBefore_interval {n : ℕ} (C : ChartConnection G) (a : WordSlot)
    (ha : a.letter.kind.intervalCount=1) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (k : Side) (j : IntervalKind) (v : Times n) (g : Fin (n+2)→G) (t : ℝ) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    wordScalar C (a.leftWord++[⟨.O,k⟩,⟨intervalOperatorKind j,a.letter.side⟩]++a.rightWord) (i.insertNth t v) g x y =
      smoothContextPairValue C (firstContext a.leftWord (i.insertNth 0 v) g) (lastContext a.leftWord a.rightWord (i.insertNth 0 v) g)
        [.curvature k,.interval j a.letter.side (Real.toNNReal t)] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let o : OperatorLetter := ⟨.O,k⟩
  let b : OperatorLetter := ⟨intervalOperatorKind j,a.letter.side⟩
  have hh : wordIntervals ((a.leftWord++[o])++[b]++a.rightWord)=n+1 := by
    repeat rw [wordIntervals_append]
    rw [show wordIntervals [o]=0 from rfl,show wordIntervals [b]=1 from intervalOperatorKind_count j,add_zero]
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from ha] at hlen
    exact hlen
  have hi : intervalPosition (a.leftWord++[o]) a.rightWord b (intervalOperatorKind_count j) hh = i := by
    apply Fin.ext
    change wordIntervals (a.leftWord++[o])=wordIntervals a.leftWord
    rw [wordIntervals_append,show wordIntervals [o]=0 from rfl,add_zero]
  have he := expandedWord_insert_split (a.leftWord++[o]) a.rightWord b (intervalOperatorKind_count j) hh v g t
  dsimp only at he
  rw [hi] at he
  have hP : firstContext (a.leftWord++[o]) (i.insertNth 0 v) g =
      firstContext a.leftWord (i.insertNth 0 v) g ++ [.letter (.curvature k)] := by
    simp only [firstContext,expandAssignedAux_append,expandAssignedAux_cons,expandedOf_eq,List.cons_append]
    rfl
  have hQ : lastContext (a.leftWord++[o]) a.rightWord (i.insertNth 0 v) g =
      lastContext a.leftWord a.rightWord (i.insertNth 0 v) g := by
    simp only [lastContext,wordIntervals_append,show wordIntervals [o]=0 from rfl,add_zero]
  rw [hP,hQ] at he
  have hw : a.leftWord++[o,b]++a.rightWord=(a.leftWord++[o])++[b]++a.rightWord := by simp
  change wordScalar C (a.leftWord++[o,b]++a.rightWord) (i.insertNth t v) g x y = _
  rw [hw,wordScalar,he]
  rw [show timedOf b (Real.toNNReal t)=.interval j a.letter.side (Real.toNNReal t) from by cases j <;> rfl]
  rw [smoothContextPairValue_expanded]
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem wordScalar_replace_curvatureAfter_interval {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (a : WordSlot)
    (ha : a.letter.kind.intervalCount=1) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (k : Side) (j : IntervalKind) (v : Times n) (g : Fin (n+2)→G) (t : ℝ) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    let C := R.connection τ
    wordScalar C (a.leftWord++[⟨intervalOperatorKind j,a.letter.side⟩,⟨.O,k⟩]++a.rightWord) (i.insertNth t v) g x y =
      smoothContextPairValue C (firstContext a.leftWord (i.insertNth 0 v) g) (lastContext a.leftWord a.rightWord (i.insertNth 0 v) g)
        [.interval j a.letter.side (Real.toNNReal t),.curvature k] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let o : OperatorLetter := ⟨.O,k⟩
  let b : OperatorLetter := ⟨intervalOperatorKind j,a.letter.side⟩
  have hh : wordIntervals (a.leftWord++[b]++(o::a.rightWord))=n+1 := by
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [b]=1 from intervalOperatorKind_count j,
        show wordIntervals (o::a.rightWord)=wordIntervals a.rightWord from by simp [wordIntervals,o,OperatorKind.intervalCount]]
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from ha] at hlen
    exact hlen
  have hi : intervalPosition a.leftWord (o::a.rightWord) b (intervalOperatorKind_count j) hh = i := Fin.ext rfl
  have he := expandedWord_insert_split a.leftWord (o::a.rightWord) b (intervalOperatorKind_count j) hh v g t
  dsimp only at he
  rw [hi] at he
  have hw : a.leftWord++[b,o]++a.rightWord=a.leftWord++[b]++(o::a.rightWord) := by simp
  let p := firstContext a.leftWord (i.insertNth 0 v) g
  let z := incrementFunction g (1+wordIntervals a.leftWord)
  let q := expandAssignedAux (timeFunction (i.insertNth 0 v)) (incrementFunction g) a.rightWord
    (wordIntervals a.leftWord+1) (1+wordIntervals a.leftWord+1)
  have hQ : lastContext a.leftWord (o::a.rightWord) (i.insertNth 0 v) g =
      .translation z :: .letter (.curvature k) :: q := by
    simp only [lastContext,expandAssignedAux_cons,expandedOf_eq,o,OperatorKind.intervalCount,add_zero]
    rfl
  rw [hQ] at he
  change wordScalar (R.connection τ) (a.leftWord++[b,o]++a.rightWord) (i.insertNth t v) g x y = _
  rw [hw,wordScalar,he]
  have hswap := actual_translationCurvature R τ k
    (p++[.letter (.interval j a.letter.side (Real.toNNReal t))]) q z x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩
  rw [show timedOf b (Real.toNNReal t)=.interval j a.letter.side (Real.toNNReal t) from by cases j <;> rfl]
  change expandedPairValue (R.connection τ) (p++[.letter (.interval j a.letter.side (Real.toNNReal t))]++
    (.translation z::.letter (.curvature k)::q)) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ = _
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hswap ⊢
  rw [hswap,smoothContextPairValue_expanded]
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  rfl


end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal

variable {G : Type*} [Group G]

theorem rawSlotBracket_zero_instant {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (s : Side) (a : WordSlot) (ha : a.letter.kind=.O ∨ a.letter.kind=.D ∧ s≠a.letter.side)
    (u : Times m) (g : Fin (m+1)→G) (x y : ChartTestValue G) :
    rawSlotBracket (R.connection τ) s a u g x y=0 := by
  let b : WordSlot := ⟨a.leftWord,a.letter,a.rightWord,1⟩
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let C := R.connection τ
  have he := slotBracketAux_eq_words R τ s [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z b
  rw [assignedPairValue_eq_wordScalar,assignedPairValue_eq_wordScalar] at he
  have hh : slotBracketAux C s [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z b=0 := by
    rcases ha with ha | ⟨ha,hs⟩
    · simp [slotBracketAux,b,timedOf,ha,localExpandedBracket,smoothBracketValue]
    · simp [slotBracketAux,b,timedOf,ha,hs,localExpandedBracket,smoothBracketValue]
  rw [hh] at he
  simpa [b,rawSlotBracket,C] using he.symm

theorem rawSlotBracket_zero_other {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (s : Side) (a : WordSlot) (hs : s≠a.letter.side) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (u : Times (n+1)) (g : Fin (n+2)→G) (x y : ChartTestValue G) :
    rawSlotBracket (R.connection τ) s a u g x y=0 := by
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let v : Times n := fun j=>u (i.succAbove j)
  have ht : i.insertNth (u i) v=u := by
    funext j
    refine i.succAboveCases ?_ (fun j=>?_) j <;> simp [v]
  have he := rawSlotBracket_insert R τ s a ha hlen v g (u i) x y
  change rawSlotBracket (R.connection τ) s a (i.insertNth (u i) v) g x y=_ at he
  rw [ht] at he
  rw [he]
  cases hk : a.letter.kind <;> simp [hk,OperatorKind.intervalCount] at ha
  all_goals simp [timedOf,hk,localExpandedBracket,smoothBracketValue,hs]

theorem rawSlotBracket_K {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : WordSlot) (ha : a.letter.kind=.K)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (u : Times (n+1)) (g : Fin (n+2)→G) (x y : ChartTestValue G) :
    rawSlotBracket (R.connection τ) a.letter.side a u g x y =
      (if a.letter.side=.x then -1 else 1) * wordScalar (R.connection τ) (slotIntervalWord a .L) u g x y := by
  have hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let i := intervalPosition a.leftWord a.rightWord a.letter hc hlen
  let v : Times n := fun j=>u (i.succAbove j)
  have ht : i.insertNth (u i) v=u := by
    funext j
    refine i.succAboveCases ?_ (fun j=>?_) j <;> simp [v]
  have he := rawSlotBracket_insert R τ a.letter.side a hc hlen v g (u i) x y
  have hL := wordScalar_replace_interval (R.connection τ) a hc hlen .L v g (u i) x y
  change rawSlotBracket (R.connection τ) a.letter.side a (i.insertNth (u i) v) g x y=_ at he
  change wordScalar (R.connection τ) (slotIntervalWord a .L) (i.insertNth (u i) v) g x y=_ at hL
  rw [ht] at he hL
  rw [he,hL]
  simp [timedOf,ha,localExpandedBracket,smoothBracketValue,smoothContextPairValue_eq]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal

variable {G : Type*} [Group G]

def slotCurvatureIntervalWord (a : WordSlot) (k : Side) (j : IntervalKind) (before : Bool) : OperatorWord :=
  a.leftWord++(if before then [⟨.O,k⟩,⟨intervalOperatorKind j,a.letter.side⟩]
    else [⟨intervalOperatorKind j,a.letter.side⟩,⟨.O,k⟩])++a.rightWord

theorem slotCurvatureIntervalWord_length (a : WordSlot) (k : Side) (j : IntervalKind) (b : Bool)
    (ha : a.letter.kind.intervalCount=1) :
    wordIntervals (slotCurvatureIntervalWord a k j b) = wordIntervals (a.leftWord++[a.letter]++a.rightWord) := by
  cases b <;> simp only [slotCurvatureIntervalWord,Bool.false_eq_true,ite_false,ite_true,wordIntervals_append,
    show wordIntervals [a.letter]=1 from ha]
  all_goals cases j <;> rfl

theorem rawSlotBracket_L {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : WordSlot) (ha : a.letter.kind=.L)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (u : Times (n+1)) (g : Fin (n+2)→G) (x y : ChartTestValue G) :
    let C := R.connection τ
    rawSlotBracket C a.letter.side a u g x y =
      (if a.letter.side=.x then -1 else 1) *
        (wordScalar C (slotCurvatureIntervalWord a a.letter.side .K true) u g x y -
         wordScalar C (slotCurvatureIntervalWord a a.letter.side .K false) u g x y) := by
  dsimp only
  have hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let i := intervalPosition a.leftWord a.rightWord a.letter hc hlen
  let v : Times n := fun j=>u (i.succAbove j)
  have ht : i.insertNth (u i) v=u := by
    funext j
    refine i.succAboveCases ?_ (fun j=>?_) j <;> simp [v]
  let C := R.connection τ
  let s := a.letter.side
  have he := rawSlotBracket_insert R τ s a hc hlen v g (u i) x y
  have hA := wordScalar_replace_curvatureBefore_interval C a hc hlen s .K v g (u i) x y
  have hB := wordScalar_replace_curvatureAfter_interval R τ a hc hlen s .K v g (u i) x y
  change rawSlotBracket C s a (i.insertNth (u i) v) g x y=_ at he
  change wordScalar C (slotCurvatureIntervalWord a s .K true) (i.insertNth (u i) v) g x y = _ at hA
  change wordScalar C (slotCurvatureIntervalWord a s .K false) (i.insertNth (u i) v) g x y = _ at hB
  rw [ht] at he hA hB
  rw [he,hA,hB]
  simp [timedOf,ha,localExpandedBracket,smoothBracketValue,smoothContextPairValue_eq,s,C]

end Novikov.PathCalculus
