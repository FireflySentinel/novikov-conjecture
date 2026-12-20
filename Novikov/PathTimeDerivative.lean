module

public import Novikov.PathContinuity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal ContDiff

def LocalHasDerivAt (f : ℝ→LocalForm) (f' : LocalForm) (t : ℝ) : Prop :=
  ∀ v I, HasDerivAt (fun u => f u v I) (f' v I) t

theorem LocalHasDerivAt.add {f g : ℝ→LocalForm} {f' g' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (hg : LocalHasDerivAt g g' t) :
    LocalHasDerivAt (fun u v => f u v+g u v) (fun v => f' v+g' v) t := fun v I => (hf v I).add (hg v I)

theorem LocalHasDerivAt.neg {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) : LocalHasDerivAt (fun u v => -f u v) (fun v => -f' v) t :=
  fun v I => (hf v I).neg

theorem LocalHasDerivAt.leftMul {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (a : LocalForm) :
    LocalHasDerivAt (fun u v => a v*f u v) (fun v => a v*f' v) t := by
  intro v I
  simp only [Gr.mul_apply]
  convert (HasDerivAt.sum (u := I.powerset) (fun J _ =>
    ((hf v (I \ J)).const_mul (a v J)).const_smul ((-1 : ℤ) ^ Gr.inv J (I \ J)))) using 1
  funext u
  simp [Finset.sum_apply]

theorem LocalHasDerivAt.smul {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (a : (ℤ→ℝ)→ℝ) :
    LocalHasDerivAt (fun u v => a v • f u v) (fun v => a v • f' v) t := fun v I => (hf v I).const_mul (a v)

theorem LocalHasDerivAt.horizontal {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (j : ℤ) :
    LocalHasDerivAt (fun u => horizontal j (f u)) (horizontal j f') t := by
  intro v I
  simp only [Novikov.PathCalculus.horizontal,Gr.omitAxis_apply]
  split_ifs
  · exact hasDerivAt_const _ _
  · exact hf v I

theorem LocalHasDerivAt.vertical {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (j : ℤ) :
    LocalHasDerivAt (fun u => vertical j (f u)) (vertical j f') t := by
  intro v I
  simp only [Novikov.PathCalculus.vertical,Gr.ins_apply]
  split_ifs
  · exact hasDerivAt_const _ _
  · exact (hf v (insert j I)).const_smul ((-1:ℤ)^((insert j I).filter (· < j)).card)

theorem LocalHasDerivAt.interior {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (S : Finset ℤ) :
    LocalHasDerivAt (fun u v => Gr.interior S (f u v)) (fun v => Gr.interior S (f' v)) t := by
  intro v I
  simp only [Gr.interior_apply,Gr.sum_apply]
  convert (HasDerivAt.sum (u := S) fun i _ => hf.vertical i v I) using 1
  funext u
  simp [Finset.sum_apply,Novikov.PathCalculus.vertical]
  rfl

theorem LocalHasDerivAt.moveCuts {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (S : Finset ℤ) (j : ℤ) :
    LocalHasDerivAt (fun u v => f u (Novikov.PathCalculus.moveCuts S j v)) (fun v => f' (Novikov.PathCalculus.moveCuts S j v)) t :=
  fun v I => hf (Novikov.PathCalculus.moveCuts S j v) I

theorem LocalHasDerivAt.motionPullback {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (S : Finset ℤ) (j : ℤ) :
    LocalHasDerivAt (fun u => motionPullback S j (f u)) (motionPullback S j f') t :=
  ((hf.moveCuts S j).horizontal j).add
    ((((hf.moveCuts S j).interior (insert j S)).neg.horizontal j).leftMul (fun _ => Gr.dv j))

theorem LocalHasDerivAt.weightedPullback {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) :
    LocalHasDerivAt (fun u => weightedPullback S j c (f u)) (weightedPullback S j c f') t :=
  (hf.motionPullback S j).smul _

theorem LocalHasDerivAt.evalAtTime {f : ℝ→LocalForm} {f' : LocalForm} {t : ℝ}
    (hf : LocalHasDerivAt f f' t) (j : ℤ) (u : ℝ) :
    LocalHasDerivAt (fun v => evalAtTime j u (f v)) (evalAtTime j u f') t :=
  fun v I => hf (Function.update v j u) I

variable {G : Type*} [Group G]

def ChartHasDerivAt (f : ℝ→ChartFamily G) (f' : ChartFamily G) (t : ℝ) : Prop :=
  ∀ n labels, LocalHasDerivAt (fun u => f u n labels) (f' n labels) t

theorem ChartHasDerivAt.translation {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (g : G) :
    ChartHasDerivAt (fun u => translationOperator g (f u)) (translationOperator g f') t := fun n _labels => hf n _

omit [Group G] in
theorem ChartHasDerivAt.parity {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) :
    ChartHasDerivAt (fun u => parityOperator (f u)) (parityOperator f') t :=
  fun n labels v I => (hf n labels v I).const_smul ((-1:ℤ)^I.card)

theorem ChartHasDerivAt.O (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) : ChartHasDerivAt (fun u => C.O (f u)) (C.O f') t :=
  fun n labels => (hf n labels).leftMul (Gr.d (C.form n labels))

theorem ChartHasDerivAt.interval (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (k : IntervalKind) (u : ℝ) :
    ChartHasDerivAt (fun v => applyRealInterval C k u (f v)) (applyRealInterval C k u f') t := by
  intro n labels
  have hp := (hf (n+1) (Fin.snoc labels 1)).weightedPullback (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1))
  let a := curvatureIntegral n (pulledConnectionCoeff (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)))
  cases k
  · exact (hp.vertical _).evalAtTime _ _
  · exact (((hp.vertical _).leftMul a).neg).evalAtTime _ _
  · exact (hp.horizontal _).evalAtTime _ _
  · exact ((hp.horizontal _).leftMul a).evalAtTime _ _

def ExpandedOperator.noDifferential : ExpandedOperator G → Prop
  | .letter (.differential _) => False
  | _ => True

theorem ChartHasDerivAt.applyFirst (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (a : ExpandedOperator G) (ha : a.noDifferential) :
    ChartHasDerivAt (fun u => applyFirst C a (f u)) (applyFirst C a f') t := by
  cases a with
  | translation g => exact hf.translation g
  | letter a =>
    cases a with
    | differential s => exact False.elim ha
    | curvature s => cases s; exact hf.O C; exact hf
    | interval k s u =>
      cases s
      · simpa [Novikov.PathCalculus.applyFirst,TimedOperator.side,applyRealInterval_eq C k .x u] using hf.interval C k u
      · cases k <;> first | exact hf.parity | exact hf

theorem ChartHasDerivAt.applySecond (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (a : ExpandedOperator G) (ha : a.noDifferential) :
    ChartHasDerivAt (fun u => applySecond C a (f u)) (applySecond C a f') t := by
  cases a with
  | translation g => exact hf.translation g⁻¹
  | letter a =>
    cases a with
    | differential s => exact False.elim ha
    | curvature s => cases s; exact hf; exact hf.O C
    | interval k s u =>
      cases s
      · exact hf
      · simpa [Novikov.PathCalculus.applySecond,TimedOperator.side,applyRealInterval_eq C k .y u] using hf.interval C k u

theorem ChartHasDerivAt.firstWord (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (w : List (ExpandedOperator G)) (hw : ∀ a ∈ w, a.noDifferential) :
    ChartHasDerivAt (fun u => evaluateFirst C w (f u)) (evaluateFirst C w f') t := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact ((ih (fun b hb => hw b (by simp [hb]))).applyFirst C a (hw a (by simp)))

theorem ChartHasDerivAt.secondWord (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (w : List (ExpandedOperator G)) (hw : ∀ a ∈ w, a.noDifferential) :
    ChartHasDerivAt (fun u => evaluateSecond C w (f u)) (evaluateSecond C w f') t := by
  induction w generalizing f f' with
  | nil => exact hf
  | cons a w ih => exact ih (hf.applySecond C a (hw a (by simp))) (fun b hb => hw b (by simp [hb]))

theorem timeDerivativeK_actual (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    ChartHasDerivAt (fun v => applyRealInterval C .K v f) (C.timeDerivativeK u f) u := by
  intro n labels v I
  let F := weightedK (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1))
  have hF : Gr.GCD ∞ F := gcd_horizontal _ (weightedPullback_smooth _ _ _ (C.smooth (n+1) _) (hf (n+1) _))
  exact (hF I).hasDerivAt_update (by simp) _ v u

theorem timeDerivativeL_actual (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    ChartHasDerivAt (fun v => applyRealInterval C .L v f) (C.timeDerivativeL u f) u := by
  intro n labels v I
  let F := weightedL (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1))
  have hF : Gr.GCD ∞ F :=
    (curvatureIntegral_smooth _ _ (pulledConnectionCoeff_smooth _ _ _ (C.smooth (n+1) _))).mul
      (gcd_horizontal _ (weightedPullback_smooth _ _ _ (C.smooth (n+1) _) (hf (n+1) _)))
  exact (hF I).hasDerivAt_update (by simp) _ v u

theorem smoothTimeDerivative_actual (C : ChartConnection G) (k : IntervalKind) (hk : k = .K ∨ k = .L)
    (u : ℝ≥0) (f : SmoothChart G) :
    ChartHasDerivAt (fun v => applyRealInterval C k v f) (smoothTimeDerivative C k u f) u := by
  rcases hk with rfl | rfl
  · exact timeDerivativeK_actual C u f f.property
  · exact timeDerivativeL_actual C u f f.property

def contextRealIntervalValue (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (u : ℝ) (x y : ChartTestValue G) (f g : SmoothChart G) : ℝ :=
  let F := evaluateFirst C q f
  let G := evaluateSecond C p g
  match s with
  | .x => x.evaluate (evaluateFirst C p (applyRealInterval C k u F)) *
      y.evaluate (evaluateSecond C q G)
  | .y => x.evaluate (evaluateFirst C p (if k = .K then F else parityOperator F)) *
      y.evaluate (evaluateSecond C q (applyRealInterval C k u G))

theorem contextRealIntervalValue_eq (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (hk : k = .K ∨ k = .L) (u : ℝ≥0) (x y : ChartTestValue G) (f g : SmoothChart G) :
    contextRealIntervalValue C p q s k u x y f g = smoothContextPairValue C p q [.interval k s u] x y f g := by
  unfold contextRealIntervalValue smoothContextPairValue
  simp only [evaluateFirst_append,evaluateSecond_append,List.map_cons,List.map_nil]
  cases s <;> rcases hk with rfl | rfl
  · simp [applyRealInterval_eq C .K .x u,evaluateFirst,evaluateSecond,applyFirst,applySecond,TimedOperator.side]
  · simp [applyRealInterval_eq C .L .x u,evaluateFirst,evaluateSecond,applyFirst,applySecond,TimedOperator.side]
  · simp [applyRealInterval_eq C .K .y u,evaluateFirst,evaluateSecond,applyFirst,applySecond,TimedOperator.side,TimedOperator.odd]
  · simp [applyRealInterval_eq C .L .y u,evaluateFirst,evaluateSecond,applyFirst,applySecond,TimedOperator.side,TimedOperator.odd]

theorem actual_contextTimeDerivative (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (hp : ∀ a ∈ p, a.noDifferential) (hq : ∀ a ∈ q, a.noDifferential)
    (s : Side) (k : IntervalKind) (hk : k = .K ∨ k = .L) (u : ℝ≥0) (x y : ChartTestValue G) (f g : SmoothChart G) :
    HasDerivAt (fun v => contextRealIntervalValue C p q s k v x y f g)
      (smoothTimeDerivativePair C s k u ((smoothProbe x).comp (smoothFirstWord C p)) ((smoothProbe y).comp (smoothSecondWord C q))
        (smoothFirstWord C q f) (smoothSecondWord C p g)) u := by
  cases s
  · have hf := (smoothTimeDerivative_actual C k hk u (smoothFirstWord C q f)).firstWord C p hp
    have hx := hf x.n x.labels (cutCoordinates x.v) x.monomial
    have hx' := hx.mul_const (y.evaluate (evaluateSecond C q (evaluateSecond C p g)))
    simpa [contextRealIntervalValue,smoothTimeDerivativePair,smoothProbe,smoothFirstWord_eval,smoothSecondWord_eval,ChartTestValue.evaluate] using hx'
  · have hg := (smoothTimeDerivative_actual C k hk u (smoothSecondWord C p g)).secondWord C q hq
    have hy := hg y.n y.labels (cutCoordinates y.v) y.monomial
    have hy' := hy.const_mul (x.evaluate (evaluateFirst C p (if k = .K then evaluateFirst C q f else parityOperator (evaluateFirst C q f))))
    rcases hk with rfl | rfl <;> simpa [contextRealIntervalValue,smoothTimeDerivativePair,smoothProbe,smoothFirstWord_eval,smoothSecondWord_eval,smoothParity,ChartTestValue.evaluate] using hy'

theorem actual_contextL_zero (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (x y : ChartTestValue G) (f g : SmoothChart G) :
    smoothContextPairValue C p q [.interval .L s 0] x y f g = 0 := by
  have hL (s : Side) (F : SmoothChart G) : smoothApply C (.interval .L s 0) F = 0 :=
    Subtype.ext (C.L_zero F)
  rw [smoothContextPairValue_eq]
  cases s <;> simp [smoothPairValue,smoothFirstWord,smoothSecondWord,smoothFirst,smoothSecond,
    TimedOperator.side,TimedOperator.odd,hL]

end Novikov.PathCalculus
