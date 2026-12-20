module

public import Novikov.PathWordEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr
open scoped NNReal

theorem bar_ins_local (j : ℤ) (f : Gr ℝ) : Gr.bar (Gr.ins j f) = -Gr.ins j (Gr.bar f) := by
  ext I
  by_cases h : j ∈ I
  · simp [Gr.bar_apply,Gr.ins_apply,h]
  · simp only [Gr.bar_apply,Gr.ins_apply,Gr.neg_apply,h,ite_false,Finset.card_insert_of_notMem h,pow_succ,smul_smul]
    simp [mul_comm,mul_left_comm]

theorem bar_interior_local (S : Finset ℤ) (f : Gr ℝ) : Gr.bar (Gr.interior S f) = -Gr.interior S (Gr.bar f) := by
  unfold Gr.interior
  simp [map_sum,bar_ins_local,Finset.sum_neg_distrib]

theorem bar_smul_local (c : ℝ) (f : Gr ℝ) : Gr.bar (c • f) = c • Gr.bar f := by
  ext I; simp [Gr.bar_apply,Gr.smul_apply]; ring

theorem motionHorizontal_bar (S : Finset ℤ) (j : ℤ) (f : LocalForm) (v : ℤ→ℝ) :
    Gr.bar (motionHorizontal S j f v) = motionHorizontal S j (fun v => Gr.bar (f v)) v := by
  simp [motionHorizontal,horizontal,omitAxis_bar]

theorem motionVertical_bar (S : Finset ℤ) (j : ℤ) (f : LocalForm) (v : ℤ→ℝ) :
    Gr.bar (motionVertical S j f v) = -motionVertical S j (fun v => Gr.bar (f v)) v := by
  have hn (a : Gr ℝ) : Gr.omitAxis j (-a) = -Gr.omitAxis j a := by ext I; by_cases h : j ∈ I <;> simp [Gr.omitAxis_apply,h]
  unfold motionVertical horizontal
  rw [← omitAxis_bar,map_neg,bar_interior_local,neg_neg,hn,neg_neg]

theorem motionPullback_bar (S : Finset ℤ) (j : ℤ) (f : LocalForm) (v : ℤ→ℝ) :
    Gr.bar (motionPullback S j f v) = motionPullback S j (fun v => Gr.bar (f v)) v := by
  simp [motionPullback,map_add,map_mul,motionHorizontal_bar,motionVertical_bar,neg_mul,mul_neg]

theorem weightedPullback_bar (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (f : LocalForm) (v : ℤ→ℝ) :
    Gr.bar (weightedPullback S j c f v) = weightedPullback S j c (fun v => Gr.bar (f v)) v := by
  simp [weightedPullback,bar_smul_local,motionPullback_bar]

theorem weightedK_bar (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (f : LocalForm) (v : ℤ→ℝ) :
    Gr.bar (weightedK S j c f v) = weightedK S j c (fun v => Gr.bar (f v)) v := by
  unfold weightedK horizontal
  rw [← omitAxis_bar,weightedPullback_bar]

theorem weightedH_bar (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (f : LocalForm) (v : ℤ→ℝ) :
    Gr.bar (weightedH S j c f v) = -weightedH S j c (fun v => Gr.bar (f v)) v := by
  simp [weightedH,vertical,bar_ins_local,weightedPullback_bar]

theorem weightedY_bar (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (f : LocalForm) (v : ℤ→ℝ) :
    Gr.bar (weightedY S j c f v) = weightedY S j c (fun v => Gr.bar (f v)) v := by
  simp [weightedY,map_mul,weightedH_bar,curvatureIntegral]

theorem weightedL_bar (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (f : LocalForm) (v : ℤ→ℝ) :
    Gr.bar (weightedL S j c f v) = -weightedL S j c (fun v => Gr.bar (f v)) v := by
  simp [weightedL,map_mul,weightedK_bar,curvatureIntegral]

variable {G : Type*} [Group G]

theorem parity_K (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) :
    parityOperator (C.K u f) = C.K u (parityOperator f) := by
  funext n labels v; simp [parityOperator_def,ChartConnection.K,evalAtTime,weightedK_bar]

theorem parity_H (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) :
    parityOperator (C.H u f) = fun n labels v => -(C.H u (parityOperator f) n labels v) := by
  funext n labels v; simp [parityOperator_def,ChartConnection.H,evalAtTime,weightedH_bar]

theorem parity_Y (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) :
    parityOperator (C.Y u f) = C.Y u (parityOperator f) := by
  funext n labels v; simp [parityOperator_def,ChartConnection.Y,evalAtTime,weightedY_bar]

theorem parity_L (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) :
    parityOperator (C.L u f) = fun n labels v => -(C.L u (parityOperator f) n labels v) := by
  funext n labels v; simp [parityOperator_def,ChartConnection.L,evalAtTime,weightedL_bar]

theorem parity_O (C : ChartConnection G) (f : ChartFamily G) :
    parityOperator (C.O f) = C.O (parityOperator f) := by
  funext n labels v
  simp only [parityOperator_def]
  unfold ChartConnection.O ChartConnection.form
  rw [map_mul,Gr.bar_d _ ((Gr.GCD.oneForm (C.smooth n labels)).of_le (by simp))]
  simp [Gr.d_neg]


theorem parity_D_chart (C : ChartConnection G) (f : ChartFamily G) (hf : chartSmooth f) :
    parityOperator (C.D f) = fun n labels v => -(C.D (parityOperator f) n labels v) := by
  funext n labels v
  simp only [parityOperator_def]
  unfold ChartConnection.D covariant
  rw [map_add,Gr.bar_d _ ((hf n labels).of_le (by simp)),map_mul]
  simp [ChartConnection.form,Gr.bar_oneForm,neg_mul,add_comm]

theorem ChartConnection.D_smooth (C : ChartConnection G) (f : ChartFamily G) (hf : chartSmooth f) : chartSmooth (C.D f) := by
  intro n labels
  unfold ChartConnection.D covariant
  exact (hf n labels).d (by simp) |>.add ((Gr.GCD.oneForm (C.smooth n labels)).mul (hf n labels))

theorem ChartConnection.D_O_commute (C : ChartConnection G) (f : ChartFamily G) (hf : chartSmooth f) : C.D (C.O f) = C.O (C.D f) := by
  rw [← C.D_square f hf,← C.D_square (C.D f) (C.D_smooth f hf)]

theorem translation_D_chart (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (g : G) (f : ChartFamily G) :
    (R.connection τ).D (translationOperator g f) = translationOperator g ((R.connection τ).D f) := by
  funext n labels v
  unfold ChartConnection.D translationOperator covariant ChartConnection.form
  have he : (R.connection τ).coeff n labels v = (R.connection τ).coeff n (fun k => g⁻¹ * labels k) v := by funext i; exact (R.invariant τ g⁻¹ n labels v i).symm
  rw [he]

def chartPairValue (x y : ChartTestValue G) (a b : ChartFamily G → ChartFamily G) : ℝ :=
  x.evaluate (a x.form.charts) * y.evaluate (b y.form.charts)

theorem chartTestValue_eval_neg (q : ChartTestValue G) (f : ChartFamily G) :
    q.evaluate (fun n labels v => -f n labels v) = -q.evaluate f := by simp [ChartTestValue.evaluate,Gr.neg_apply]

theorem crossDx (C : ChartConnection G) (x y : ChartTestValue G) (b : ChartFamily G → ChartFamily G) :
    chartPairValue x y (C.D ∘ parityOperator) b + chartPairValue x y (parityOperator ∘ C.D) b = 0 := by
  unfold chartPairValue
  simp only [Function.comp_apply]
  rw [parity_D_chart C _ x.form.smooth,chartTestValue_eval_neg,neg_mul,add_neg_cancel]

theorem crossDy_odd (x y : ChartTestValue G) (C : ChartConnection G) (a : ChartFamily G → ChartFamily G)
    (ha : parityOperator (a x.form.charts) = fun n labels v => -(a (parityOperator x.form.charts) n labels v)) :
    chartPairValue x y (parityOperator ∘ a) C.D + chartPairValue x y (a ∘ parityOperator) C.D = 0 := by
  unfold chartPairValue
  simp only [Function.comp_apply,ha,chartTestValue_eval_neg,neg_mul,neg_add_cancel]

theorem crossDy_even (x y : ChartTestValue G) (C : ChartConnection G) (a : ChartFamily G → ChartFamily G)
    (ha : parityOperator (a x.form.charts) = a (parityOperator x.form.charts)) :
    chartPairValue x y (parityOperator ∘ a) C.D - chartPairValue x y (a ∘ parityOperator) C.D = 0 := by
  unfold chartPairValue
  simp [Function.comp_apply,ha]

def timedPairValue (C : ChartConnection G) (w : TimedWord) (x y : ChartTestValue G) (f g : ChartFamily G) : ℝ :=
  x.evaluate (evaluateFirst C (w.map ExpandedOperator.letter) f) *
    y.evaluate (evaluateSecond C (w.map ExpandedOperator.letter) g)

def timeDerivativePairValue (C : ChartConnection G) (s : Side) (k : IntervalKind) (u : ℝ≥0)
    (x y : ChartTestValue G) (f g : ChartFamily G) : ℝ :=
  let A := if k = .K then C.timeDerivativeK u else C.timeDerivativeL u
  match s with
  | .x => x.evaluate (A f) * y.evaluate g
  | .y => x.evaluate (if k = .K then f else parityOperator f) * y.evaluate (A g)

def localBracketValue (C : ChartConnection G) (s : Side) (a : TimedOperator)
    (x y : ChartTestValue G) (f g : ChartFamily G) : ℝ :=
  match a with
  | .interval k t u =>
    if s = t then
      let v := fun w => timedPairValue C w x y f g
      match k with
      | .H => timeDerivativePairValue C t .K u x y f g + v [.interval .Y t u]
      | .Y => v [.curvature t, .interval .H t u] - v [.interval .H t u, .curvature t] +
          (if s = .x then 1 else -1) * timeDerivativePairValue C t .L u x y f g
      | .K => (if s = .x then -1 else 1) * v [.interval .L t u]
      | .L => (if s = .x then -1 else 1) *
          (v [.curvature t, .interval .K t u] - v [.interval .K t u, .curvature t])
    else 0
  | .differential t => if s = t then 2 * timedPairValue C [.curvature t] x y f g else 0
  | .curvature _ => 0

theorem chartTestValue_eval_add (q : ChartTestValue G) (f g : ChartFamily G) :
    q.evaluate (f + g) = q.evaluate f + q.evaluate g := by
  simp [ChartTestValue.evaluate, Gr.add_apply]

theorem chartTestValue_eval_sub (q : ChartTestValue G) (f g : ChartFamily G) :
    q.evaluate (f - g) = q.evaluate f - q.evaluate g := by
  simp [ChartTestValue.evaluate, Gr.sub_apply]

theorem chartTestValue_eval_neg' (q : ChartTestValue G) (f : ChartFamily G) :
    q.evaluate (-f) = -q.evaluate f := by
  exact chartTestValue_eval_neg q f

theorem actual_localBracket (C : ChartConnection G) (s : Side) (a : TimedOperator)
    (x y : ChartTestValue G) (f g : ChartFamily G) (hf : chartSmooth f) (hg : chartSmooth g) :
    timedPairValue C [.differential s,a] x y f g -
      (if a.odd then -1 else 1) * timedPairValue C [a,.differential s] x y f g =
      localBracketValue C s a x y f g := by
  have hDH (q : ChartTestValue G) (u : ℝ≥0) (F : ChartFamily G) (hF : chartSmooth F) :=
    congrArg q.evaluate (C.DH_commutator u F hF)
  have hDY (q : ChartTestValue G) (u : ℝ≥0) (F : ChartFamily G) (hF : chartSmooth F) :=
    congrArg q.evaluate (C.DY_commutator u F hF)
  have hDK (q : ChartTestValue G) (u : ℝ≥0) (F : ChartFamily G) (hF : chartSmooth F) :=
    congrArg q.evaluate (C.DK_commutator u F hF)
  have hDL (q : ChartTestValue G) (u : ℝ≥0) (F : ChartFamily G) (hF : chartSmooth F) :=
    congrArg q.evaluate (C.DL_commutator u F hF)
  simp only [chartTestValue_eval_add, chartTestValue_eval_sub, chartTestValue_eval_neg'] at hDH hDY hDK hDL
  cases s <;> cases a with
  | differential t =>
    cases t <;>
      simp [timedPairValue, localBracketValue, evaluateFirst, evaluateSecond, applyFirst,
        applySecond, applyTimed, TimedOperator.side, TimedOperator.odd, parity_D_chart C f hf,
        chartTestValue_eval_neg, C.D_square f hf, C.D_square g hg]
    all_goals ring
  | curvature t =>
    cases t <;>
      simp [timedPairValue, localBracketValue, evaluateFirst, evaluateSecond, applyFirst,
        applySecond, applyTimed, TimedOperator.side, TimedOperator.odd, C.D_O_commute f hf,
        C.D_O_commute g hg, parity_O]
  | interval k t u =>
    cases t <;> cases k <;>
      simp [timedPairValue, localBracketValue, timeDerivativePairValue, evaluateFirst,
        evaluateSecond, applyFirst, applySecond, applyTimed, TimedOperator.side, TimedOperator.odd,
        parity_D_chart C f hf, parity_H, parity_K, parity_Y, parity_L, chartTestValue_eval_neg] <;>
      first
      | rw [← add_mul, hDH x u f hf]
        ring
      | rw [← sub_mul, hDY x u f hf]
        ring
      | rw [← sub_mul, hDK x u f hf]
        ring
      | rw [← add_mul, hDL x u f hf]
        ring
      | rw [← mul_add, add_comm _ (y.evaluate (C.D (C.H u g))), hDH y u g hg]
        ring
      | rw [← mul_sub, ← neg_sub, hDY y u g hg]
        ring
      | rw [← mul_sub, ← neg_sub, hDK y u g hg]
        ring
      | rw [← mul_add, add_comm _ (y.evaluate (C.D (C.L u g))),hDL y u g hg]
        ring

end Novikov.PathCalculus
