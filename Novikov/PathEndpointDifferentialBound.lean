module

public import Novikov.PathInputDifferentialBound
public import Novikov.WordBracketEvaluation
public import Novikov.PathNormalEvaluationBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Gr
open scoped NNReal BigOperators

variable {G : Type*} [Group G]

theorem expandedWord_append_differential {m : ℕ} (w : OperatorWord) (s : Side) (u : Times m) (g : Fin (m+1)→G) :
    expandWord (timeAssignment (w++[⟨.D,s⟩]) u) g =
      expandWord (timeAssignment w u) g ++ [.letter (.differential s)] := by
  rw [expandedWord_eq,expandedWord_eq,expandAssignedAux_append]
  simp only [expandAssignedAux_cons,expandedOf,OperatorKind.intervalCount,timedOf,Nat.add_zero,List.cons_append]
  rfl

theorem expandedWord_prepend_differential {m : ℕ} (w : OperatorWord) (s : Side) (u : Times m) (g : Fin (m+1)→G) :
    expandWord (timeAssignment (⟨.D,s⟩::w) u) g =
      .translation (g 0) :: .letter (.differential s) ::
      expandAssignedAux (timeFunction u) (incrementFunction g) w 0 1 := by
  rw [expandedWord_eq,expandAssignedAux_cons]
  rfl

theorem wordScalar_inputDx {m : ℕ} (C : ChartConnection G) (q : IntegratedWord m)
    (u : Times m) (g : Fin (m+1)→G) (x y : ChartTestValue G) :
    wordScalar C (q.word++[⟨.D,.x⟩]) u g x y =
      evaluatedScalarInputs C q u g x y
        (smoothApply C (.differential .x) ⟨x.form.charts,x.form.smooth⟩) ⟨y.form.charts,y.form.smooth⟩ := by
  rw [wordScalar,expandedWord_append_differential]
  simp only [expandedPairValue,evaluatedScalarInputs,evaluateFirst_append,evaluateSecond_append]
  rfl

theorem wordScalar_inputDy {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G) (x y : ChartTestValue G) :
    |wordScalar (R.connection τ) (⟨.D,.y⟩::q.word) u g x y| =
      |evaluatedScalarInputs (R.connection τ) q u g x y
        ⟨x.form.charts,x.form.smooth⟩ (smoothApply (R.connection τ) (.differential .y) ⟨y.form.charts,y.form.smooth⟩)| := by
  let C := R.connection τ
  let l := expandAssignedAux (timeFunction u) (incrementFunction g) q.word 0 1
  rw [wordScalar,expandedWord_prepend_differential]
  have he := actual_translationBracket R τ .y [] l (g 0) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩
  have hswap :
    expandedPairValue C (.translation (g 0)::.letter (.differential .y)::l) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ =
      expandedPairValue C (.letter (.differential .y)::.translation (g 0)::l) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
    exact he.symm
  rw [hswap]
  change |x.evaluate (parityOperator (evaluateFirst C (.translation (g 0)::l) x.form.charts)) *
      y.evaluate (evaluateSecond C (.translation (g 0)::l) (C.D y.form.charts))| = _
  rw [evaluatedScalarInputs,expandedWord_eq,abs_mul,abs_mul]
  unfold ChartTestValue.evaluate
  simp only [parityOperator_def]
  rw [Gr.bar_apply,abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul]
  rfl

theorem testForm_zeroCoefficientBound (f : TestForm G) : chartZeroCoefficientBound f.charts := by
  obtain ⟨C,hC,h⟩ := f.coordinateBound 0
  exact ⟨C,hC,fun n labels v hv I=>h n labels v hv I [] rfl⟩

theorem timedOperator_rank_one_of_noDifferential (a : TimedOperator) (h : ∀ s,a≠.differential s) :
    a.rank=1 := by
  cases a with
  | differential s => exact False.elim (h s rfl)
  | interval k s u => rfl
  | curvature s => rfl

theorem timedNormal_body {m : ℕ} (w : OperatorWord) (u : Times m) (hd : noDifferentialWord w) :
    TimedNormal (timeAssignment w u) := by
  have he : ∀ a∈timeAssignment w u,a.rank=1 := by
    intro a ha
    apply timedOperator_rank_one_of_noDifferential
    intro s hs
    exact timeAssignmentAux_noDifferential _ w 0 hd a ha s hs
  unfold TimedNormal
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [he _ (List.getElem_mem hi),he _ (List.getElem_mem hj)]

theorem timedNormal_outerDx {m : ℕ} (w : OperatorWord) (u : Times m) (hd : noDifferentialWord w) :
    TimedNormal (timeAssignment (⟨.D,.x⟩::w) u) := by
  change TimedNormal (.differential .x::timeAssignment w u)
  refine List.pairwise_cons.mpr ⟨?_,timedNormal_body w u hd⟩
  intro a ha
  have h := timedOperator_rank_one_of_noDifferential a (fun s hs=>timeAssignmentAux_noDifferential _ w 0 hd a ha s hs)
  rw [h]
  decide

theorem timedNormal_outerDy {m : ℕ} (w : OperatorWord) (u : Times m) (hd : noDifferentialWord w) :
    TimedNormal (timeAssignment (w++[⟨.D,.y⟩]) u) := by
  unfold timeAssignment
  rw [timeAssignmentAux_append]
  change TimedNormal (timeAssignment w u++[.differential .y])
  refine List.pairwise_append.mpr ⟨timedNormal_body w u hd,by simp,?_⟩
  intro a ha b hb
  rw [List.mem_singleton.mp hb]
  have h := timedOperator_rank_one_of_noDifferential a (fun s hs=>timeAssignmentAux_noDifferential _ w 0 hd a ha s hs)
  rw [h]
  decide

def endpointWord {m : ℕ} (q : IntegratedWord m) (s : Side) (left : Bool) : IntegratedWord m where
  word := if left then ⟨.D,s⟩::q.word else q.word++[⟨.D,s⟩]
  length_eq := by
    cases left
    · change wordIntervals (q.word++[⟨.D,s⟩])=m
      rw [wordIntervals_append,show wordIntervals [⟨.D,s⟩]=0 from rfl,add_zero,q.length_eq]
    · change 0+wordIntervals q.word=m
      rw [zero_add,q.length_eq]
  multiplier := q.multiplier

theorem endpointWord_syntax {m c : ℕ} (q : IntegratedWord m) (hq : SyntaxBound c q.word) (s : Side) (left : Bool) :
    SyntaxBound (c+1) (endpointWord q s left).word := by
  have hd : SyntaxBound 1 [⟨.D,s⟩] := by simp [SyntaxBound,wordIntervals,wordExceptions,wordWeight,OperatorKind.intervalCount,OperatorKind.exceptional,OperatorKind.weight]
  cases left
  · exact syntaxBound_append hq hd
  · change SyntaxBound (c+1) ([⟨.D,s⟩]++q.word)
    simpa only [Nat.add_comm 1 c] using syntaxBound_append hd hq

theorem fixedCoefficientMajorant_mono (L M : ℝ) (hL : 0≤L) (hLM : L≤M) (d c c' m : ℕ) (hc : c≤c') :
    fixedCoefficientMajorant L d c m ≤ fixedCoefficientMajorant M d c' m := by
  unfold fixedCoefficientMajorant
  have hbase : (1:ℝ)≤1+(d:ℝ)+m := by linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) m]
  have hM : 0≤M := hL.trans hLM
  gcongr

theorem regular_endpointD_fixedCoefficient_bound (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (x y : ChartTestValue G)
    (T : ℝ) (hT : 0≤T) (c : ℕ) :
    ∃ L : ℝ, 0≤L ∧ ∀ m (q : IntegratedWord m), SyntaxBound c q.word → noDifferentialWord q.word →
      ∀ u∈timeSimplex m T, ∀ g : Fin (m+1)→G, ∀ s left,
      |evaluatedScalar (R.connection τ) (endpointWord q s left) u g x y| ≤ fixedCoefficientMajorant L (x.n+y.n) (9*(c+1)+2) m := by
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let fD := smoothApply C (.differential .x) f
  let zD := smoothApply C (.differential .y) z
  have hf : FiniteChartFamily (f : ChartFamily G) := ⟨x.form.finiteAxes,x.form.finiteDependence⟩
  have hz : FiniteChartFamily (z : ChartFamily G) := ⟨y.form.finiteAxes,y.form.finiteDependence⟩
  have hfD : FiniteChartFamily (fD : ChartFamily G) := FiniteChartFamily.differential R τ f hf
  have hzD : FiniteChartFamily (zD : ChartFamily G) := FiniteChartFamily.differential R τ z hz
  obtain ⟨Lx,hLx,hx⟩ := regular_noDifferential_inputPair_bound R τ x y fD z hfD hz
    (D_testForm_zeroCoefficientBound R τ x.form) (testForm_zeroCoefficientBound y.form) T hT c
  obtain ⟨Ly,hLy,hy⟩ := regular_noDifferential_inputPair_bound R τ x y f zD hf hzD
    (testForm_zeroCoefficientBound x.form) (D_testForm_zeroCoefficientBound R τ y.form) T hT c
  obtain ⟨Ln,hLn,hn⟩ := regular_normal_fixedCoefficient_bound R x y T hT (c+1)
  let L := max Ln (max Lx Ly)
  have hL : 0≤L := hLn.trans (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro m q hq hd u hu g s left
  cases s <;> cases left
  · change |wordScalar C (q.word++[⟨.D,.x⟩]) u g x y| ≤ _
    rw [wordScalar_inputDx]
    exact (hx m q hq hd u hu g).trans (fixedCoefficientMajorant_mono Lx L (by linarith)
      ((le_max_left _ _).trans (le_max_right _ _)) _ _ _ _ (by omega))
  · apply (hn τ m (endpointWord q .x true) (endpointWord_syntax q hq .x true) u hu (timedNormal_outerDx q.word u hd) g).trans
    exact fixedCoefficientMajorant_mono Ln L hLn (le_max_left _ _) _ _ _ _ le_rfl
  · apply (hn τ m (endpointWord q .y false) (endpointWord_syntax q hq .y false) u hu (timedNormal_outerDy q.word u hd) g).trans
    exact fixedCoefficientMajorant_mono Ln L hLn (le_max_left _ _) _ _ _ _ le_rfl
  · change |wordScalar C (⟨.D,.y⟩::q.word) u g x y| ≤ _
    rw [wordScalar_inputDy R τ]
    exact (hy m q hq hd u hu g).trans (fixedCoefficientMajorant_mono Ly L (by linarith)
      ((le_max_right _ _).trans (le_max_right _ _)) _ _ _ _ (by omega))

end Novikov.PathCalculus
