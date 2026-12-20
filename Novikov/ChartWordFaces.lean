module

public import Novikov.ChartFaceCurvature
public import Novikov.ExpandedCommutator

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr
open scoped NNReal

variable {G : Type*} [Group G]

def ValidChartEqual (f g : ChartFamily G) : Prop :=
  ∀ n labels (v : Fin n→ℝ), validCutCoordinates v →
    f n labels (cutCoordinates v) = g n labels (cutCoordinates v)

omit [Group G] in
theorem ValidChartEqual.refl (f : ChartFamily G) : ValidChartEqual f f := by
  intro n labels v hv; rfl

theorem ValidChartEqual.translation {f g : ChartFamily G} (h : ValidChartEqual f g) (a : G) :
    ValidChartEqual (translationOperator a f) (translationOperator a g) :=
  fun n _labels v hv => h n _ v hv

omit [Group G] in
theorem ValidChartEqual.parity {f g : ChartFamily G} (h : ValidChartEqual f g) :
    ValidChartEqual (parityOperator f) (parityOperator g) :=
  fun n labels v hv => congrArg Gr.bar (h n labels v hv)

theorem ValidChartEqual.O (C : ChartConnection G) {f g : ChartFamily G} (h : ValidChartEqual f g) :
    ValidChartEqual (C.O f) (C.O g) :=
  fun n labels v hv => congrArg (fun F : Gr ℝ => Gr.d (C.form n labels) (cutCoordinates v) * F) (h n labels v hv)

theorem ValidChartEqual.interval (C : ChartConnection G) {f g : ChartFamily G} (h : ValidChartEqual f g)
    (k : IntervalKind) (u : ℝ≥0) :
    ValidChartEqual (applyRealInterval C k u f) (applyRealInterval C k u g) := by
  intro n labels v hv
  have hm : motionPullback (chartAxes n) n (f (n+1) (Fin.snoc labels 1)) (relativeCoordinates v u) =
      motionPullback (chartAxes n) n (g (n+1) (Fin.snoc labels 1)) (relativeCoordinates v u) := by
    rw [motionPullback_eval,motionPullback_eval,relative_moveCuts v hv u,
      h (n+1) (Fin.snoc labels 1) (appendCuts v u) (appendCuts_valid v hv u)]
  simp only [relativeCoordinates] at hm
  cases k <;> simp [applyRealInterval,evalAtTime,weightedY,weightedL,weightedH,weightedK,vertical,horizontal,weightedPullback,hm]

theorem ValidChartEqual.applyTimed (C : ChartConnection G) {f g : ChartFamily G} (h : ValidChartEqual f g)
    (a : TimedOperator) (ha : (ExpandedOperator.letter a : ExpandedOperator G).noDifferential) :
    ValidChartEqual (applyTimed C a f) (applyTimed C a g) := by
  cases a with
  | differential s => exact False.elim ha
  | curvature s => exact h.O C
  | interval k s u => simpa only [← applyRealInterval_eq C k s u] using h.interval C k u

theorem ValidChartEqual.applyFirst (C : ChartConnection G) {f g : ChartFamily G} (h : ValidChartEqual f g)
    (a : ExpandedOperator G) (ha : a.noDifferential) :
    ValidChartEqual (applyFirst C a f) (applyFirst C a g) := by
  cases a with
  | translation b => exact h.translation b
  | letter a =>
    simp only [Novikov.PathCalculus.applyFirst]
    split_ifs
    · exact h.applyTimed C a ha
    · exact h.parity
    · exact h

theorem ValidChartEqual.applySecond (C : ChartConnection G) {f g : ChartFamily G} (h : ValidChartEqual f g)
    (a : ExpandedOperator G) (ha : a.noDifferential) :
    ValidChartEqual (applySecond C a f) (applySecond C a g) := by
  cases a with
  | translation b => exact h.translation b⁻¹
  | letter a =>
    simp only [Novikov.PathCalculus.applySecond]
    split_ifs
    · exact h.applyTimed C a ha
    · exact h

theorem ValidChartEqual.firstWord (C : ChartConnection G) {f g : ChartFamily G} (h : ValidChartEqual f g)
    (w : List (ExpandedOperator G)) (hw : ∀ a∈w, a.noDifferential) :
    ValidChartEqual (evaluateFirst C w f) (evaluateFirst C w g) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact (ih (fun b hb => hw b (by simp [hb]))).applyFirst C a (hw a (by simp))

theorem ValidChartEqual.secondWord (C : ChartConnection G) {f g : ChartFamily G} (h : ValidChartEqual f g)
    (w : List (ExpandedOperator G)) (hw : ∀ a∈w, a.noDifferential) :
    ValidChartEqual (evaluateSecond C w f) (evaluateSecond C w g) := by
  induction w generalizing f g with
  | nil => exact h
  | cons a w ih => exact ih (h.applySecond C a (hw a (by simp))) (fun b hb => hw b (by simp [hb]))

theorem faceCompatible_applyTimed (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f)
    (a : TimedOperator) (ha : (ExpandedOperator.letter a : ExpandedOperator G).noDifferential) :
    FaceCompatible (applyTimed (R.connection τ) a f) ∧ ValidAxisSupport (applyTimed (R.connection τ) a f) := by
  cases a with
  | differential s => exact False.elim ha
  | curvature s => exact ⟨hf.O R τ,hAxes.O R τ⟩
  | interval k s u =>
    cases k
    · exact ⟨hf.H R τ hAxes u,hAxes.H (R.connection τ) u⟩
    · exact ⟨hf.Y R τ hAxes u,hAxes.Y R τ u⟩
    · exact ⟨hf.K R τ hAxes u,hAxes.K (R.connection τ) u⟩
    · exact ⟨hf.L R τ hAxes u,hAxes.L R τ u⟩

theorem faceCompatible_applyFirst (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f)
    (a : ExpandedOperator G) (ha : a.noDifferential) :
    FaceCompatible (applyFirst (R.connection τ) a f) ∧ ValidAxisSupport (applyFirst (R.connection τ) a f) := by
  cases a with
  | translation b => exact ⟨hf.translation b,hAxes.translation b⟩
  | letter a =>
    simp only [applyFirst]
    split_ifs
    · exact faceCompatible_applyTimed R τ hf hAxes a ha
    · exact ⟨hf.parity,hAxes.parity⟩
    · exact ⟨hf,hAxes⟩

theorem faceCompatible_applySecond (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f)
    (a : ExpandedOperator G) (ha : a.noDifferential) :
    FaceCompatible (applySecond (R.connection τ) a f) ∧ ValidAxisSupport (applySecond (R.connection τ) a f) := by
  cases a with
  | translation b => exact ⟨hf.translation b⁻¹,hAxes.translation b⁻¹⟩
  | letter a =>
    simp only [applySecond]
    split_ifs
    · exact faceCompatible_applyTimed R τ hf hAxes a ha
    · exact ⟨hf,hAxes⟩

theorem faceCompatible_firstWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f)
    (w : List (ExpandedOperator G)) (hw : ∀ a∈w, a.noDifferential) :
    FaceCompatible (evaluateFirst (R.connection τ) w f) ∧ ValidAxisSupport (evaluateFirst (R.connection τ) w f) := by
  induction w with
  | nil => exact ⟨hf,hAxes⟩
  | cons a w ih =>
    obtain ⟨h₁,h₂⟩ := ih fun b hb => hw b (by simp [hb])
    exact faceCompatible_applyFirst R τ h₁ h₂ a (hw a (by simp))

theorem faceCompatible_secondWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f)
    (w : List (ExpandedOperator G)) (hw : ∀ a∈w, a.noDifferential) :
    FaceCompatible (evaluateSecond (R.connection τ) w f) ∧ ValidAxisSupport (evaluateSecond (R.connection τ) w f) := by
  induction w generalizing f with
  | nil => exact ⟨hf,hAxes⟩
  | cons a w ih =>
    obtain ⟨h₁,h₂⟩ := faceCompatible_applySecond R τ hf hAxes a (hw a (by simp))
    exact ih h₁ h₂ (fun b hb => hw b (by simp [hb]))

theorem K_zero_valid (C : ChartConnection G) {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f) :
    ValidChartEqual (C.K 0 f) f := by
  intro n labels v hv
  unfold ChartConnection.K evalAtTime weightedK weightedPullback horizontal transportWeight logarithmicTransport timeIntegral
  simp only [NNReal.coe_zero,Function.update_self,intervalIntegral.integral_same,Real.exp_zero,one_smul]
  change horizontal (n:ℤ) (motionPullback (chartAxes n) n (f (n+1) (Fin.snoc labels 1))) (Function.update (cutCoordinates v) n 0) = _
  rw [horizontal_motionPullback]
  unfold motionHorizontal horizontal
  simp only [Function.comp_apply]
  rw [moveCuts_zero,← cutCoordinates_snoc_zero]
  have h := hf n (.terminal) labels 1 v hv
  change absoluteHorizontalHom n (f (n+1) (Fin.snoc labels 1) (cutCoordinates (Fin.snoc v 0))) = _ at h
  rw [absoluteHorizontal_omit_supported n _ (hAxes (n+1) (Fin.snoc labels 1) (Fin.snoc v 0) (zeroLastPlot_valid labels 1 hv))] at h
  exact h

theorem actual_contextK_zero (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (p q : List (ExpandedOperator G)) (hp : ∀ a∈p, a.noDifferential) (hq : ∀ a∈q, a.noDifferential)
    (x y : ChartTestValue G) :
    smoothContextPairValue (R.connection τ) p q [.interval .K s 0] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ =
      smoothContextPairValue (R.connection τ) p q [] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let C := R.connection τ
  have h₁ := faceCompatible_firstWord R τ x.form.faceCompatible (ValidAxisSupport.of_finiteAxes x.form.finiteAxes) q hq
  have h₂ := faceCompatible_secondWord R τ y.form.faceCompatible (ValidAxisSupport.of_finiteAxes y.form.finiteAxes) p hp
  have hx := (K_zero_valid C h₁.1 h₁.2).firstWord C p hp
  have hy := (K_zero_valid C h₂.1 h₂.2).secondWord C q hq
  unfold smoothContextPairValue
  simp only [List.map_cons,List.map_nil,List.append_nil,evaluateFirst_append,evaluateSecond_append]
  cases s
  · have he : x.evaluate (evaluateFirst C p (C.K 0 (evaluateFirst C q x.form.charts))) =
        x.evaluate (evaluateFirst C p (evaluateFirst C q x.form.charts)) :=
      congrArg (fun F : Gr ℝ => F x.monomial) (hx x.n x.labels x.v x.valid)
    simpa [C,evaluateFirst,evaluateSecond,applyFirst,applySecond,applyTimed,TimedOperator.side,TimedOperator.odd] using
      congrArg (fun a : ℝ => a * y.evaluate (evaluateSecond C q (evaluateSecond C p y.form.charts))) he
  · have he : y.evaluate (evaluateSecond C q (C.K 0 (evaluateSecond C p y.form.charts))) =
        y.evaluate (evaluateSecond C q (evaluateSecond C p y.form.charts)) :=
      congrArg (fun F : Gr ℝ => F y.monomial) (hy y.n y.labels y.v y.valid)
    simpa [C,evaluateFirst,evaluateSecond,applyFirst,applySecond,applyTimed,TimedOperator.side,TimedOperator.odd] using
      congrArg (fun b : ℝ => x.evaluate (evaluateFirst C p (evaluateFirst C q x.form.charts)) * b) he

end Novikov.PathCalculus
