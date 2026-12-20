module

public import Novikov.WordBracketSlots
public import Novikov.PathCutoffIBP

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory Set
open scoped NNReal

variable {G : Type*} [Group G]

theorem firstContext_noDifferential (l : OperatorWord) {n : ℕ} (u : Times (n+1))
    (g : Fin (n+2)→G) (hl : ∀ a∈l,a.kind ≠ .D) :
    ∀ a∈firstContext l u g, a.noDifferential := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · trivial
  · exact expandAssignedAux_noDifferential _ _ l 0 1 hl a ha

theorem lastContext_noDifferential (l r : OperatorWord) {n : ℕ} (u : Times (n+1))
    (g : Fin (n+2)→G) (hr : ∀ a∈r,a.kind ≠ .D) :
    ∀ a∈lastContext l r u g, a.noDifferential := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · trivial
  · exact expandAssignedAux_noDifferential _ _ r _ _ hr a ha

theorem slotBracketAux_insert (C : ChartConnection G) (s : Side) (a : WordSlot)
    (ha : a.letter.kind.intervalCount=1) {n : ℕ} (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (v : Times n) (g : Fin (n+2)→G) (t : ℝ) (x y : ChartTestValue G) (f z : SmoothChart G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    slotBracketAux C s [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a =
      a.sign * localExpandedBracket C s (firstContext a.leftWord (i.insertNth 0 v) g)
        (lastContext a.leftWord a.rightWord (i.insertNth 0 v) g) (.letter (timedOf a.letter (Real.toNNReal t))) x y f z := by
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let U := timeFunction (i.insertNth t v)
  let V := timeFunction (i.insertNth 0 v)
  let γ := incrementFunction g
  have hi : i.val=wordIntervals a.leftWord := rfl
  have hleft : expandAssignedAux U γ a.leftWord 0 1 = expandAssignedAux V γ a.leftWord 0 1 := by
    apply expandAssignedAux_congr
    · intro k h₀ hk
      apply timeFunction_insertNth_other
      rw [hi]
      omega
    · intros; rfl
  have hright : expandAssignedAux U γ a.rightWord (wordIntervals a.leftWord+1) (1+wordIntervals a.leftWord+1) =
      expandAssignedAux V γ a.rightWord (wordIntervals a.leftWord+1) (1+wordIntervals a.leftWord+1) := by
    apply expandAssignedAux_congr
    · intro k hk _
      apply timeFunction_insertNth_other
      rw [hi]
      omega
    · intros; rfl
  have hsame : U (wordIntervals a.leftWord) = Real.toNNReal t := by
    rw [← hi]; exact timeFunction_insertNth_same i t v
  change slotBracketAux C s [.translation (g 0)] [] U γ 0 1 x y f z a = _
  simp only [slotBracketAux,Nat.zero_add,ha,List.singleton_append,List.append_nil,
    afterLetter,hleft,hright,hsame]
  rfl

theorem slot_H_slice_integral (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (a : WordSlot)
    (ha : a.letter.kind = .H) {n : ℕ} (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (hl : ∀ b∈a.leftWord,b.kind≠.D) (hr : ∀ b∈a.rightWord,b.kind≠.D)
    (v : Times n) (hv : v ∈ orthant n) (g : Fin (n+2)→G) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter (by simp [ha,OperatorKind.intervalCount]) hlen
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    let p := firstContext a.leftWord (i.insertNth 0 v) g
    let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
    (∫ t in Ici (0:ℝ), cutoff (totalTime (i.insertNth t v)) *
      (slotBracketAux C .x [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a +
       slotBracketAux C .y [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a)) =
      a.sign * ((∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*smoothContextPairValue C p q
        [.interval .Y a.letter.side (Real.toNNReal t)] x y f z) -
        cutoff (totalTime v)*expandedPairValue C (p++q) x y f z -
        ∫ t in Ici (0:ℝ), deriv cutoff (totalTime v+t)*contextRealIntervalValue C p q a.letter.side .K t x y f z) := by
  dsimp only
  have hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let i := intervalPosition a.leftWord a.rightWord a.letter hi hlen
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let p := firstContext a.leftWord (i.insertNth 0 v) g
  let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
  let s := a.letter.side
  have hp := firstContext_noDifferential a.leftWord (i.insertNth 0 v) g hl
  have hq := lastContext_noDifferential a.leftWord a.rightWord (i.insertNth 0 v) g hr
  have hT : 0 ≤ totalTime v := Finset.sum_nonneg (fun j _ => hv j)
  have he := actual_context_H_integral R τ p q hp hq s (totalTime v) hT x y
  have hleft : (∫ t in Ici (0:ℝ), cutoff (totalTime (i.insertNth t v)) *
      (slotBracketAux C .x [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a +
       slotBracketAux C .y [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a)) =
    a.sign * ∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*
      (localExpandedBracket C .x p q (.letter (.interval .H s (Real.toNNReal t))) x y f z +
       localExpandedBracket C .y p q (.letter (.interval .H s (Real.toNNReal t))) x y f z) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    dsimp only
    have hx := slotBracketAux_insert C .x a hi hlen v g t x y f z
    have hy := slotBracketAux_insert C .y a hi hlen v g t x y f z
    have hkind : timedOf a.letter (Real.toNNReal t) = .interval .H s (Real.toNNReal t) := by simp [timedOf,ha,s]
    change slotBracketAux C .x [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a = _ at hx
    change slotBracketAux C .y [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a = _ at hy
    rw [totalTime_insert,hx,hy,hkind]
    ring
  change _ = _ at he
  rw [hleft,he]

theorem slot_Y_slice_integral (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (a : WordSlot)
    (ha : a.letter.kind = .Y) {n : ℕ} (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (hl : ∀ b∈a.leftWord,b.kind≠.D) (hr : ∀ b∈a.rightWord,b.kind≠.D)
    (v : Times n) (hv : v ∈ orthant n) (g : Fin (n+2)→G) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter (by simp [ha,OperatorKind.intervalCount]) hlen
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    let p := firstContext a.leftWord (i.insertNth 0 v) g
    let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
    (∫ t in Ici (0:ℝ), cutoff (totalTime (i.insertNth t v)) *
      (slotBracketAux C .x [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a +
       slotBracketAux C .y [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a)) =
      a.sign * ((∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*smoothContextPairValue C p q
        [.curvature .x,.interval .H a.letter.side (Real.toNNReal t)] x y f z) -
        (∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*smoothContextPairValue C p q
        [.interval .H a.letter.side (Real.toNNReal t),.curvature .x] x y f z) +
        ((∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*smoothContextPairValue C p q
        [.curvature .y,.interval .H a.letter.side (Real.toNNReal t)] x y f z) -
        (∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*smoothContextPairValue C p q
        [.interval .H a.letter.side (Real.toNNReal t),.curvature .y] x y f z)) +
        (if a.letter.side = .x then -1 else 1) *
        ∫ t in Ici (0:ℝ), deriv cutoff (totalTime v+t)*contextRealIntervalValue C p q a.letter.side .L t x y f z) := by
  dsimp only
  have hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let i := intervalPosition a.leftWord a.rightWord a.letter hi hlen
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let p := firstContext a.leftWord (i.insertNth 0 v) g
  let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
  let s := a.letter.side
  have hp := firstContext_noDifferential a.leftWord (i.insertNth 0 v) g hl
  have hq := lastContext_noDifferential a.leftWord a.rightWord (i.insertNth 0 v) g hr
  have hT : 0 ≤ totalTime v := Finset.sum_nonneg (fun j _ => hv j)
  have he := actual_context_Y_integral R τ p q hp hq s (totalTime v) hT x y
  have hleft : (∫ t in Ici (0:ℝ), cutoff (totalTime (i.insertNth t v)) *
      (slotBracketAux C .x [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a +
       slotBracketAux C .y [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a)) =
    a.sign * ∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*
      (localExpandedBracket C .x p q (.letter (.interval .Y s (Real.toNNReal t))) x y f z +
       localExpandedBracket C .y p q (.letter (.interval .Y s (Real.toNNReal t))) x y f z) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    dsimp only
    have hx := slotBracketAux_insert C .x a hi hlen v g t x y f z
    have hy := slotBracketAux_insert C .y a hi hlen v g t x y f z
    have hkind : timedOf a.letter (Real.toNNReal t) = .interval .Y s (Real.toNNReal t) := by simp [timedOf,ha,s]
    change slotBracketAux C .x [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a = _ at hx
    change slotBracketAux C .y [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z a = _ at hy
    rw [totalTime_insert,hx,hy,hkind]
    ring
  change _ = _ at he
  rw [hleft,he]

end Novikov.PathCalculus
