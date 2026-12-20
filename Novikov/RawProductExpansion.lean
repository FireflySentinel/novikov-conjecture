module

public import Novikov.FaceAssignment
public import Novikov.AffineWordComposition

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Function
open scoped Classical NNReal

variable {G : Type*} [Group G]

def ExpandedOperator.instantaneous : ExpandedOperator G → Prop
  | .letter (.differential _) => True
  | .letter (.curvature _) => True
  | _ => False

omit [Group G] in
theorem expandedLeading_lastTranslation_any (u : ℕ→ℝ≥0) (b : ℕ→G) (w : OperatorWord) (i j : ℕ) :
    ∃ (P o : List (ExpandedOperator G)), (∀ q ∈ o, q.instantaneous) ∧
      ∀ a : G, expandedLeading u (update b (j+wordIntervals w) a) w i j = P++[.translation a]++o := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨[],[],by simp,by intro a; simp [expandedLeading,wordIntervals,expandAssignedAux,timeAssignmentAux,expandWordAux]⟩
  | append_singleton w q ih =>
    obtain ⟨P,o,ho,hEq⟩ := ih
    by_cases hq : q.kind.intervalCount=0
    · refine ⟨P,o++[.letter (timedOf q 0)],?_,?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr|hr
        · exact ho r hr
        · obtain rfl := List.mem_singleton.mp hr
          rcases q with ⟨k,s⟩
          cases k <;> simp_all [OperatorKind.intervalCount,timedOf,ExpandedOperator.instantaneous]
      · intro a
        have he : wordIntervals (w++[q])=wordIntervals w := by
          rw [wordIntervals_append]
          simp [wordIntervals,hq]
        rw [he,expandedLeading_append,hEq]
        have he' : expandAssignedAux u (update b (j+wordIntervals w) a) [q] (i+wordIntervals w) (j+1+wordIntervals w) = [.letter (timedOf q 0)] := by
          rcases q with ⟨k,s⟩
          cases k <;> simp_all [OperatorKind.intervalCount,expandAssignedAux,timeAssignmentAux,expandWordAux,timedOf]
        rw [he']
        simp [List.append_assoc]
    · have hq' : q.kind.intervalCount=1 := by
        rcases q with ⟨k,s⟩
        cases k <;> simp_all [OperatorKind.intervalCount]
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
      refine ⟨P',[],by simp,?_⟩
      intro a
      rw [expandedLeading_append,hd,expandAssignedAux_cons,expandedOf_eq]
      have he' : j+wordIntervals (w++[q])=j+1+wordIntervals w := by
        rw [wordIntervals_append,show wordIntervals [q]=1 from hq']; omega
      rw [← he',update_self]
      simp [P',afterLetter,hq',expandAssignedAux,timeAssignmentAux,expandWordAux,List.append_assoc]

theorem translation_instant_first (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : ExpandedOperator G) (ha : a.instantaneous) (g : G) (f : ChartFamily G) (hf : chartSmooth f) :
    evaluateFirst (R.connection τ) [a,.translation g] f = evaluateFirst (R.connection τ) [.translation g,a] f := by
  cases a with
  | translation _ => exact False.elim ha
  | letter a =>
    cases a with
    | interval k s u => exact False.elim ha
    | differential s => cases s <;> simp [evaluateFirst,applyFirst,applyTimed,TimedOperator.side,TimedOperator.odd,translation_D_chart,parity_translation]
    | curvature s => cases s <;> simp [evaluateFirst,applyFirst,applyTimed,TimedOperator.side,TimedOperator.odd,translation_O_chart R τ g f hf]

theorem translation_instant_second (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : ExpandedOperator G) (ha : a.instantaneous) (g : G) (f : ChartFamily G) (hf : chartSmooth f) :
    evaluateSecond (R.connection τ) [a,.translation g] f = evaluateSecond (R.connection τ) [.translation g,a] f := by
  cases a with
  | translation _ => exact False.elim ha
  | letter a =>
    cases a with
    | interval k s u => exact False.elim ha
    | differential s => cases s <;> simp [evaluateSecond,applySecond,applyTimed,TimedOperator.side,translation_D_chart]
    | curvature s => cases s <;> simp [evaluateSecond,applySecond,applyTimed,TimedOperator.side,translation_O_chart R τ g⁻¹ f hf]

theorem instantWord_move_first (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : List (ExpandedOperator G)) (hw : ∀ a∈w,a.instantaneous) (g : G) (f : ChartFamily G) (hf : chartSmooth f) :
    evaluateFirst (R.connection τ) (w++[.translation g]) f = evaluateFirst (R.connection τ) ([.translation g]++w) f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h := ih (fun b hb => hw b (by simp [hb]))
    let F := evaluateFirst (R.connection τ) w f
    have hF : chartSmooth F := by
      change chartSmooth (evaluateFirst (R.connection τ) w f)
      rw [← smoothFirstWord_eval (R.connection τ) w (⟨f,hf⟩ : SmoothChart G)]
      exact (smoothFirstWord _ _ _).property
    calc
      _ = evaluateFirst (R.connection τ) [a,.translation g] F := by
        rw [List.cons_append,show a::(w++[.translation g])=[a]++(w++[.translation g]) from rfl,
          evaluateFirst_append,h, evaluateFirst_append]
        rfl
      _ = evaluateFirst (R.connection τ) [.translation g,a] F := translation_instant_first R τ a (hw a (by simp)) g F hF
      _ = _ := by rfl

theorem instantWord_move_second (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : List (ExpandedOperator G)) (hw : ∀ a∈w,a.instantaneous) (g : G) (f : ChartFamily G) (hf : chartSmooth f) :
    evaluateSecond (R.connection τ) (w++[.translation g]) f = evaluateSecond (R.connection τ) ([.translation g]++w) f := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have h := ih (fun b hb => hw b (by simp [hb]))
    let F := evaluateSecond (R.connection τ) w f
    have hF : chartSmooth F := by
      change chartSmooth (evaluateSecond (R.connection τ) w f)
      rw [← smoothSecondWord_eval (R.connection τ) w (⟨f,hf⟩ : SmoothChart G)]
      exact (smoothSecondWord _ _ _).property
    calc
      _ = evaluateSecond (R.connection τ) [a,.translation g] F := by
        rw [List.append_assoc,evaluateSecond_append]
        rfl
      _ = evaluateSecond (R.connection τ) [.translation g,a] F := translation_instant_second R τ a (hw a (by simp)) g F hF
      _ = _ := by
        change evaluateSecond (R.connection τ) [a] (evaluateSecond (R.connection τ) [.translation g] (evaluateSecond (R.connection τ) w f)) = _
        rw [← evaluateSecond_append (R.connection τ) w [.translation g],h]
        exact (evaluateSecond_append (R.connection τ) ([.translation g]++w) [a] f).symm.trans
          (congrArg (fun l => evaluateSecond (R.connection τ) l f) (List.append_assoc [.translation g] w [a]))

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function Set IntegratedWords
open scoped Classical NNReal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem evaluate_moveExpandedInstantWord (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (b : G) (l o r : List (ExpandedOperator G)) (ho : ∀ a∈o,a.instantaneous)
    (x y : ChartTestValue G) :
    evaluateFirst (R.connection τ) (l++o++[.translation b]++r) x.form.charts =
      evaluateFirst (R.connection τ) (l++[.translation b]++o++r) x.form.charts ∧
    evaluateSecond (R.connection τ) (l++o++[.translation b]++r) y.form.charts =
      evaluateSecond (R.connection τ) (l++[.translation b]++o++r) y.form.charts := by
  let C := R.connection τ
  let f := evaluateFirst C r x.form.charts
  let k := evaluateSecond C l y.form.charts
  have hf : chartSmooth f := by
    change chartSmooth (evaluateFirst C r x.form.charts)
    rw [← smoothFirstWord_eval C r (⟨x.form.charts,x.form.smooth⟩ : SmoothChart G)]
    exact (smoothFirstWord _ _ _).property
  have hk : chartSmooth k := by
    change chartSmooth (evaluateSecond C l y.form.charts)
    rw [← smoothSecondWord_eval C l (⟨y.form.charts,y.form.smooth⟩ : SmoothChart G)]
    exact (smoothSecondWord _ _ _).property
  have e₁ := congrArg (fun F => evaluateFirst C l F) (instantWord_move_first R τ o ho b f hf)
  have e₂ := congrArg (fun F => evaluateSecond C r F) (instantWord_move_second R τ o ho b k hk)
  have h₁ : evaluateFirst C (l++o++[.translation b]++r) x.form.charts =
      evaluateFirst C (l++[.translation b]++o++r) x.form.charts := by
    simpa only [f,C,evaluateFirst_append,List.append_assoc] using e₁
  have h₂ : evaluateSecond C (l++o++[.translation b]++r) y.form.charts =
      evaluateSecond C (l++[.translation b]++o++r) y.form.charts := by
    simpa only [k,C,evaluateSecond_append,List.append_assoc] using e₂
  exact ⟨h₁,h₂⟩

omit [CompleteSpace A] in
theorem evaluateExpandedCoefficient_moveExpandedInstantWord (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (b : G)
    (l o r : List (ExpandedOperator G)) (ho : ∀ a∈o,a.instantaneous) (g : List G)
    (x y : ChartTestValue G) (h : G) :
    evaluateExpandedCoefficient (R.connection τ) α p (l++o++[.translation b]++r) g x y h =
      evaluateExpandedCoefficient (R.connection τ) α p (l++[.translation b]++o++r) g x y h := by
  obtain ⟨h₁,h₂⟩ := evaluate_moveExpandedInstantWord R τ b l o r ho x y
  unfold evaluateExpandedCoefficient
  rw [h₁,h₂]

theorem evaluateExpandedCoefficient_compressInstantWord (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l o r : List (ExpandedOperator G)) (ho : ∀ a∈o,a.instantaneous) (L T : List G)
    (k h : G) (x y : ChartTestValue G) :
    Summable (fun a : G => evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation a]++o++[.translation (a⁻¹*k)]++r) (L++[a,a⁻¹*k]++T) x y h) ∧
    (∑' a : G, evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation a]++o++[.translation (a⁻¹*k)]++r) (L++[a,a⁻¹*k]++T) x y h) =
      evaluateExpandedCoefficient (R.connection τ) α p (l++[.translation k]++o++r) (L++[k]++T) x y h := by
  have E (a : G) := evaluateExpandedCoefficient_moveExpandedInstantWord R τ α p (a⁻¹*k)
    (l++[.translation a]) o r ho (L++[a,a⁻¹*k]++T) x y h
  have e (a : G) : evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation a]++o++[.translation (a⁻¹*k)]++r) (L++[a,a⁻¹*k]++T) x y h =
      evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation a,.translation (a⁻¹*k)]++(o++r)) (L++[a,a⁻¹*k]++T) x y h := by
    simpa [List.append_assoc] using E a
  simp_rw [e]
  simpa only [List.append_assoc] using evaluateExpandedCoefficient_compress (R.connection τ) α p hp l (o++r) L T k h x y

variable {m n : ℕ} (q : IntegratedWord m) (r : IntegratedWord n) (u : Times (m+n))

abbrev boundaryIndex : Fin (m+n+1) := ⟨m,by omega⟩

def productExpanded (g : Fin (m+n+2)→G) : List (ExpandedOperator G) :=
  expandedLeading (timeFunction u) (incrementFunction g) q.word 0 0 ++
    expandedLeading (timeFunction u) (incrementFunction g) r.word m (m+1)

omit [CompleteSpace A] in
theorem productExpanded_split (g : Fin (m+n+1)→G) :
    ∃ (P o S : List (ExpandedOperator G)), (∀ a∈o,a.instantaneous) ∧
      (expandWord (timeAssignment (concatWord q r).word u) g =
        P++[.translation (g (boundaryIndex (m:=m) (n:=n)))]++o++S) ∧
      ∀ a : G, productExpanded q r u (splitTuple (boundaryIndex (m:=m) (n:=n)) g a) =
        P++[.translation a]++o++[.translation (a⁻¹*g (boundaryIndex (m:=m) (n:=n)))]++S := by
  let i : Fin (m+n+1) := boundaryIndex (m:=m) (n:=n)
  let γ := incrementFunction g
  let U := timeFunction u
  obtain ⟨P,o,ho,hE⟩ := expandedLeading_lastTranslation_any U γ q.word 0 0
  have hE' (a : G) : expandedLeading U (update γ m a) q.word 0 0 = P++[.translation a]++o := by
    simpa [q.length_eq] using hE a
  let S := expandAssignedAux U γ r.word m (m+1)
  refine ⟨P,o,S,ho,?_,?_⟩
  · rw [expandedWord_eq]
    change expandedLeading U γ (q.word++r.word) 0 0 = _
    rw [expandedLeading_append,q.length_eq]
    have he : γ m = g i := by simp [γ,incrementFunction,i,boundaryIndex]
    have hleft : expandedLeading U γ q.word 0 0 = P++[.translation (g i)]++o := by
      rw [← he,← hE']
      simp
    simpa [S,U,γ,i,boundaryIndex,Nat.add_comm, List.append_assoc] using congrArg (· ++ S) hleft
  · intro a
    have hleft : expandedLeading U (incrementFunction (splitTuple i g a)) q.word 0 0 =
        expandedLeading U (update γ m a) q.word 0 0 := by
      unfold expandedLeading
      have h0 := incrementFunction_splitTuple_before i g a 0 (Nat.zero_le _)
      rw [h0]
      congr 1
      apply expandAssignedAux_congr
      · intros; rfl
      · intro k hk hk'
        have hk'' : k < m+1 := by simpa [q.length_eq,Nat.add_comm] using hk'
        exact incrementFunction_splitTuple_before i g a k (by change k ≤ m; omega)
    have hright : expandedLeading U (incrementFunction (splitTuple i g a)) r.word m (m+1) =
        .translation (a⁻¹*g i) :: S := by
      unfold expandedLeading
      rw [show m+1=i.val+1 by rfl,incrementFunction_splitTuple_mid]
      congr 1
      unfold S
      have hshift := expandAssignedAux_shift U (incrementFunction (splitTuple i g a)) r.word m (m+1) 0 1
      rw [show expandAssignedAux U (incrementFunction (splitTuple i g a)) r.word m (i.val+1+1) = _ from by simpa [i,boundaryIndex] using hshift]
      apply expandAssignedAux_congr
      · intro k hk hk'; rfl
      · intro k hk hk'
        exact incrementFunction_splitTuple_after i g a k (by change m < k; omega) (by rw [r.length_eq] at hk'; omega)
    unfold productExpanded
    rw [hleft,hE',hright]
    simp [List.append_assoc,i]

theorem concatWord_groupCompression (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (g : Fin (m+n+1)→G) (x y : ChartTestValue G) (h : G) :
    Summable (fun a : G => evaluateExpandedCoefficient (R.connection τ) α p
      (productExpanded q r u (splitTuple (boundaryIndex (m:=m) (n:=n)) g a)) (List.ofFn (splitTuple (boundaryIndex (m:=m) (n:=n)) g a)) x y h) ∧
    (∑' a : G, evaluateExpandedCoefficient (R.connection τ) α p
      (productExpanded q r u (splitTuple (boundaryIndex (m:=m) (n:=n)) g a)) (List.ofFn (splitTuple (boundaryIndex (m:=m) (n:=n)) g a)) x y h) =
      evaluateTerm (R.connection τ) α p (concatWord q r) u g x y h := by
  obtain ⟨P,o,S,ho,hraw,hprod⟩ := productExpanded_split q r u g
  change _ ∧ _ = evaluateExpandedCoefficient (R.connection τ) α p (expandWord (timeAssignment (concatWord q r).word u) g) (List.ofFn g) x y h
  rw [hraw,ofFn_tuple_split (boundaryIndex (m:=m) (n:=n)) g]
  simp_rw [hprod,ofFn_splitTuple (boundaryIndex (m:=m) (n:=n)) g]
  exact evaluateExpandedCoefficient_compressInstantWord R τ α p hp P o S ho
    (tuplePrefix (boundaryIndex (m:=m) (n:=n)) g) (tupleSuffix (boundaryIndex (m:=m) (n:=n)) g) (g (boundaryIndex (m:=m) (n:=n))) h x y

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function Set IntegratedWords
open scoped Classical NNReal

variable {G : Type*} [Group G] {m n : ℕ}

def concatIncrements (g : Fin (m+1)→G) (h : Fin (n+1)→G) : Fin (m+n+2)→G :=
  fun i => Fin.addCases g h (Fin.cast (by omega : m+n+2=(m+1)+(n+1)) i)

def leftIncrements (g : Fin (m+n+2)→G) : Fin (m+1)→G :=
  fun i => g ⟨i.val,by omega⟩

def rightIncrements (g : Fin (m+n+2)→G) : Fin (n+1)→G :=
  fun i => g ⟨m+1+i.val,by omega⟩

omit [Group G] in
@[simp] theorem leftIncrements_concat (g : Fin (m+1)→G) (h : Fin (n+1)→G) :
    leftIncrements (concatIncrements g h) = g := by
  funext i
  have he : Fin.cast (by omega : m+n+2=(m+1)+(n+1)) (⟨i.val,by omega⟩ : Fin (m+n+2)) =
    Fin.castAdd (n+1) i := by ext; rfl
  simp [leftIncrements,concatIncrements,he]

omit [Group G] in
@[simp] theorem rightIncrements_concat (g : Fin (m+1)→G) (h : Fin (n+1)→G) :
    rightIncrements (concatIncrements g h) = h := by
  funext i
  have he : Fin.cast (by omega : m+n+2=(m+1)+(n+1)) (⟨m+1+i.val,by omega⟩ : Fin (m+n+2)) =
    Fin.natAdd (m+1) i := by ext; rfl
  simp [rightIncrements,concatIncrements,he]

def concatIncrementsEquiv (G : Type*) [Group G] (m n : ℕ) :
    ((Fin (m+1)→G) × (Fin (n+1)→G)) ≃ (Fin (m+n+2)→G) where
  toFun x := concatIncrements x.1 x.2
  invFun x := (leftIncrements x,rightIncrements x)
  left_inv x := Prod.ext (leftIncrements_concat x.1 x.2) (rightIncrements_concat x.1 x.2)
  right_inv x := by
    funext i
    let j := Fin.cast (by omega : m+n+2=(m+1)+(n+1)) i
    change Fin.addCases (leftIncrements x) (rightIncrements x) j = x i
    have hi : Fin.cast (by omega : (m+1)+(n+1)=m+n+2) j = i := by ext; rfl
    rw [← hi]
    induction j using Fin.addCases with
    | left j => rw [Fin.addCases_left]; rfl
    | right j => rw [Fin.addCases_right]; rfl

omit [Group G] in
theorem ofFn_concatIncrements (g : Fin (m+1)→G) (h : Fin (n+1)→G) :
    List.ofFn (concatIncrements g h) = List.ofFn g ++ List.ofFn h := by
  rw [List.ofFn_congr (by omega : m+n+2=(m+1)+(n+1)),List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    change leftIncrements (concatIncrements g h) i = g i
    rw [leftIncrements_concat]
  · apply congrArg List.ofFn
    funext i
    change rightIncrements (concatIncrements g h) i = h i
    rw [rightIncrements_concat]

theorem incrementFunction_concat_left (g : Fin (m+1)→G) (h : Fin (n+1)→G) (k : ℕ) (hk : k < m+1) :
    incrementFunction (concatIncrements g h) k = incrementFunction g k := by
  unfold incrementFunction
  rw [dite_eq_left (by omega : k < m+n+2),dite_eq_left hk]
  change leftIncrements (concatIncrements g h) (⟨k,hk⟩ : Fin (m+1)) = _
  rw [leftIncrements_concat]

theorem incrementFunction_concat_right (g : Fin (m+1)→G) (h : Fin (n+1)→G) (k : ℕ) (hk : k < n+1) :
    incrementFunction (concatIncrements g h) (k+m+1) = incrementFunction h k := by
  unfold incrementFunction
  rw [dite_eq_left (by omega : k+m+1 < m+n+2),dite_eq_left hk]
  have he : (⟨k+m+1,by omega⟩ : Fin (m+n+2)) = ⟨m+1+k,by omega⟩ := Fin.ext (by change k+m+1=m+1+k; omega)
  rw [he]
  change rightIncrements (concatIncrements g h) (⟨k,hk⟩ : Fin (n+1)) = _
  rw [rightIncrements_concat]

theorem timeFunction_concat_left (u : Times (m+n)) (k : ℕ) (hk : k < m) :
    timeFunction u k = timeFunction (frontTimes u) k := by
  unfold timeFunction
  rw [dite_eq_left (by omega : k < m+n),dite_eq_left hk]
  rfl

theorem timeFunction_concat_right (u : Times (m+n)) (k : ℕ) (hk : k < n) :
    timeFunction u (k+m) = timeFunction (backTimes u) k := by
  unfold timeFunction
  rw [dite_eq_left (by omega : k+m < m+n),dite_eq_left hk]
  congr 1
  unfold backTimes
  congr 1
  apply Fin.ext
  simp [Fin.natAdd,Nat.add_comm]

variable (q : IntegratedWord m) (r : IntegratedWord n) (u : Times (m+n))

theorem productExpanded_concatIncrements (g : Fin (m+1)→G) (h : Fin (n+1)→G) :
    productExpanded q r u (concatIncrements g h) =
      expandWord (timeAssignment q.word (frontTimes u)) g ++
        expandWord (timeAssignment r.word (backTimes u)) h := by
  unfold productExpanded expandedLeading
  rw [expandedWord_eq,expandedWord_eq]
  congr 1
  · have he := incrementFunction_concat_left g h 0 (by omega)
    simp only [incrementFunction,show 0 < m+1 by omega,show 0 < m+n+2 by omega,dite_true] at he
    rw [show incrementFunction (concatIncrements g h) 0 = g 0 by simpa [incrementFunction] using he]
    congr 1
    apply expandAssignedAux_congr
    · intro k hk hk'; exact timeFunction_concat_left u k (by simpa [q.length_eq] using hk')
    · intro k hk hk'; exact incrementFunction_concat_left g h k (by rw [q.length_eq] at hk'; omega)
  · have he := incrementFunction_concat_right g h 0 (by omega)
    rw [show incrementFunction (concatIncrements g h) (m+1) = h 0 by simpa [incrementFunction] using he]
    congr 1
    have hshift := expandAssignedAux_shift (timeFunction u) (incrementFunction (concatIncrements g h)) r.word 0 1 m (m+1)
    rw [show expandAssignedAux (timeFunction u) (incrementFunction (concatIncrements g h)) r.word m (m+1+1) = _ from by simpa [Nat.add_comm] using hshift]
    apply expandAssignedAux_congr
    · intro k hk hk'; simpa [Nat.add_comm] using timeFunction_concat_right u k (by simpa [r.length_eq] using hk')
    · intro k hk hk'; exact incrementFunction_concat_right g h k (by rw [r.length_eq] at hk'; omega)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def expandedProductCoefficient (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (g : (Fin (m+1)→G) × (Fin (n+1)→G)) : A :=
  evaluateExpandedCoefficient C α p
    (expandWord (timeAssignment q.word (frontTimes u)) g.1 ++ expandWord (timeAssignment r.word (backTimes u)) g.2)
    (List.ofFn g.1++List.ofFn g.2) x y h

theorem concatWord_tsum_product (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (x y : ChartTestValue G) (h : G)
    (hs : Summable (expandedProductCoefficient q r u (R.connection τ) α p x y h)) :
    (∑' g : Fin (m+n+1)→G, evaluateTerm (R.connection τ) α p (concatWord q r) u g x y h) =
      ∑' g : (Fin (m+1)→G) × (Fin (n+1)→G), expandedProductCoefficient q r u (R.connection τ) α p x y h g := by
  let f (g : Fin (m+n+2)→G) := evaluateExpandedCoefficient (R.connection τ) α p (productExpanded q r u g) (List.ofFn g) x y h
  let e := concatIncrementsEquiv G m n
  have he (g : (Fin (m+1)→G) × (Fin (n+1)→G)) : f (e g) = expandedProductCoefficient q r u (R.connection τ) α p x y h g := by
    change evaluateExpandedCoefficient _ _ _ (productExpanded q r u (concatIncrements g.1 g.2)) (List.ofFn (concatIncrements g.1 g.2)) _ _ _ = _
    rw [productExpanded_concatIncrements,ofFn_concatIncrements]
    rfl
  have hf : Summable f := e.summable_iff.mp (hs.congr fun g => (he g).symm)
  let d := tupleCompressionEquiv G (boundaryIndex (m:=m) (n:=n))
  have hd : Summable (fun z => f (d z)) := d.summable_iff.mpr hf
  calc
    _ = ∑' g : Fin (m+n+1)→G, ∑' a : G, f (d (g,a)) := by
      apply tsum_congr
      intro g
      exact (concatWord_groupCompression q r u R τ α p hp g x y h).2.symm
    _ = ∑' z, f (d z) := hd.tsum_prod.symm
    _ = ∑' g, f (e g) := by rw [d.tsum_eq,e.tsum_eq]
    _ = _ := tsum_congr he

end Novikov.PathCalculus
