module

public import Novikov.ChartWordFaces
public import Novikov.TimeFaces
public import Novikov.PathCompression

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.Formal Novikov.Formal.Ser Novikov.IntegratedWords Gr Set MeasureTheory
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem JointChartSmooth.applyFirst (C : ChartConnection G) (a : ExpandedOperator G)
    {f : ℝ→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => applyFirst C a (f z)) := by
  cases a with
  | translation g => exact hf.translation g
  | letter a =>
    cases a with
    | differential s => cases s <;> exact (by first | exact hf.D C | exact hf.parity)
    | curvature s => cases s <;> exact (by first | exact hf.O C | exact hf)
    | interval k s u =>
      cases s
      · have h := hf.interval C k (u := fun _ => (u:ℝ)) contDiff_const
        simp only [applyRealInterval_eq C k .x u] at h
        convert h using 1
        funext z
        simp [Novikov.PathCalculus.applyFirst,TimedOperator.side]
      · cases k <;> exact (by first | exact hf.parity | exact hf)

theorem JointChartSmooth.applySecond (C : ChartConnection G) (a : ExpandedOperator G)
    {f : ℝ→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => applySecond C a (f z)) := by
  cases a with
  | translation g => exact hf.translation g⁻¹
  | letter a =>
    cases a with
    | differential s => cases s <;> exact (by first | exact hf | exact hf.D C)
    | curvature s => cases s <;> exact (by first | exact hf | exact hf.O C)
    | interval k s u =>
      cases s
      · exact hf
      · have h := hf.interval C k (u := fun _ => (u:ℝ)) contDiff_const
        simp only [applyRealInterval_eq C k .y u] at h
        convert h using 1
        funext z
        simp [Novikov.PathCalculus.applySecond,TimedOperator.side]

theorem JointChartSmooth.firstWord (C : ChartConnection G) (p : List (ExpandedOperator G))
    {f : ℝ→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => evaluateFirst C p (f z)) := by
  induction p with
  | nil => exact hf
  | cons a p ih => exact ih.applyFirst C a

theorem JointChartSmooth.secondWord (C : ChartConnection G) (p : List (ExpandedOperator G))
    {f : ℝ→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => evaluateSecond C p (f z)) := by
  induction p generalizing f with
  | nil => exact hf
  | cons a p ih => exact ih (hf.applySecond C a)

theorem contextRealIntervalValue_smooth (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (x y : ChartTestValue G) (f g : SmoothChart G) :
    ContDiff ℝ ∞ (fun t => contextRealIntervalValue C p q s k t x y f g) := by
  have hF := JointChartSmooth.fixed (smoothFirstWord C q f).property (X:=ℝ)
  have hG := JointChartSmooth.fixed (smoothSecondWord C p g).property (X:=ℝ)
  have hF' := (hF.interval C k contDiff_id).firstWord C p
  have hG' := (hG.interval C k contDiff_id).secondWord C q
  have hx := (hF' x.n x.labels x.monomial).parameter (cutCoordinates x.v)
  have hy := (hG' y.n y.labels y.monomial).parameter (cutCoordinates y.v)
  have hx' : ContDiff ℝ ∞ (fun t : ℝ => x.evaluate (evaluateFirst C p (applyRealInterval C k t (evaluateFirst C q f)))) := by
    simp only [id_eq,smoothFirstWord_eval] at hx
    exact hx
  have hy' : ContDiff ℝ ∞ (fun t : ℝ => y.evaluate (evaluateSecond C q (applyRealInterval C k t (evaluateSecond C p g)))) := by
    simp only [id_eq,smoothSecondWord_eval] at hy
    exact hy
  cases s
  · change ContDiff ℝ ∞ (fun t => x.evaluate (evaluateFirst C p (applyRealInterval C k t (evaluateFirst C q f))) * y.evaluate (evaluateSecond C q (evaluateSecond C p g)))
    exact hx'.mul contDiff_const
  · change ContDiff ℝ ∞ (fun t => x.evaluate (evaluateFirst C p (if k = .K then evaluateFirst C q f else parityOperator (evaluateFirst C q f))) * y.evaluate (evaluateSecond C q (applyRealInterval C k t (evaluateSecond C p g))))
    exact contDiff_const.mul hy'

def contextTimeDerivativeValue (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (u : ℝ≥0) (x y : ChartTestValue G) : ℝ :=
  smoothTimeDerivativePair C s k u ((smoothProbe x).comp (smoothFirstWord C p)) ((smoothProbe y).comp (smoothSecondWord C q))
    (smoothFirstWord C q ⟨x.form.charts,x.form.smooth⟩) (smoothSecondWord C p ⟨y.form.charts,y.form.smooth⟩)

theorem actual_contextCutoffIBP (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p q : List (ExpandedOperator G)) (hp : ∀ a∈p, a.noDifferential) (hq : ∀ a∈q, a.noDifferential)
    (s : Side) (k : IntervalKind) (hk : k = .K ∨ k = .L)
    (T : ℝ) (hT : 0≤T) (x y : ChartTestValue G) :
    (∫ t in Ici (0:ℝ), cutoff (T+t) * contextTimeDerivativeValue (R.connection τ) p q s k (Real.toNNReal t) x y) =
      -(cutoff T * (if k = .K then expandedPairValue (R.connection τ) (p++q) x y
        ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ else 0)) -
      ∫ t in Ici (0:ℝ), deriv cutoff (T+t) * contextRealIntervalValue (R.connection τ) p q s k t x y
         ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let F := fun t => contextRealIntervalValue C p q s k t x y f g
  let φ := fun t : ℝ => cutoff (T+t)
  have hφ : ContDiff ℝ ∞ φ := cutoff_smooth.comp (contDiff_const.add contDiff_id)
  have hder (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : derivWithin φ (Ici 0) t = deriv cutoff (T+t) := by
    have hh := ((cutoff_smooth.differentiable (by simp) (T+t)).hasDerivAt.comp t (hasDerivAt_const t T |>.add (hasDerivAt_id t)))
    have hd : HasDerivAt φ (deriv cutoff (T+t)) t := by
      simp only [zero_add,mul_one] at hh
      exact hh
    exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffWithinAt_Ici t).mono (Ici_subset_Ici.mpr ht))
  have hF : ContDiff ℝ ∞ F := contextRealIntervalValue_smooth C p q s k x y f g
  have hFB : φ 7=0 := cutoff_zero (by linarith)
  have hφtail (t : ℝ) (ht : 7<t) : φ t=0 := cutoff_zero (by linarith)
  have hdφtail (t : ℝ) (ht : 7<t) : derivWithin φ (Ici 0) t=0 := by rw [hder t (by change 0≤t; linarith)]; exact cutoff_deriv_zero_of_gt (by linarith)
  have hIBP := halfLine_integration_by_parts φ F 7 (by norm_num) ((hφ.of_le (by simp)).contDiffOn)
      (hF.of_le (by simp)) hFB hφtail hdφtail
  have hActual : (∫ t in Ici (0:ℝ), φ t • deriv F t) =
       ∫ t in Ici (0:ℝ), cutoff (T+t)*contextTimeDerivativeValue C p q s k (Real.toNNReal t) x y := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    have he := actual_contextTimeDerivative C p q hp hq s k hk (Real.toNNReal t) x y f g
    rw [Real.coe_toNNReal _ ht] at he
    change φ t • deriv F t = _
    change HasDerivAt F _ t at he
    rw [he.deriv]
    rfl
  rw [hActual] at hIBP
  have hzero : F 0 = if k = .K then expandedPairValue C (p++q) x y f g else 0 := by
    have he := contextRealIntervalValue_eq C p q s k hk (0:ℝ≥0) x y f g
    change F 0 = _ at he
    rw [he]
    rcases hk with rfl|rfl
    · rw [ite_eq_left rfl,actual_contextK_zero R τ s p q hp hq x y]
      simp [smoothContextPairValue,expandedPairValue,C,f,g]
    · simp only [reduceCtorEq,ite_false]
      exact actual_contextL_zero C p q s x y f g
  have hright : (∫ t in Ici (0:ℝ), derivWithin φ (Ici 0) t • F t) = ∫ t in Ici (0:ℝ), deriv cutoff (T+t) * F t := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change derivWithin φ (Ici 0) t * F t = _
    rw [hder t ht]
  rw [hzero,hright] at hIBP
  simpa only [φ,add_zero,smul_eq_mul,F,C,f,g] using hIBP

def contextRealLetterValue (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (u : ℝ) (x y : ChartTestValue G) (f g : SmoothChart G) : ℝ :=
  let F := evaluateFirst C q f
  let G := evaluateSecond C p g
  match s with
  | .x => x.evaluate (evaluateFirst C p (applyRealInterval C k u F)) * y.evaluate (evaluateSecond C q G)
  | .y => x.evaluate (evaluateFirst C p (if k = .H ∨ k = .L then parityOperator F else F)) *
      y.evaluate (evaluateSecond C q (applyRealInterval C k u G))

theorem contextRealLetterValue_eq (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (u : ℝ≥0) (x y : ChartTestValue G) (f g : SmoothChart G) :
    contextRealLetterValue C p q s k u x y f g = smoothContextPairValue C p q [.interval k s u] x y f g := by
  unfold contextRealLetterValue smoothContextPairValue
  simp only [evaluateFirst_append,evaluateSecond_append,List.map_cons,List.map_nil]
  cases s
  · dsimp only
    cases k <;> rw [applyRealInterval_eq C _ .x u] <;>
      simp [evaluateFirst,evaluateSecond,applyFirst,applySecond,TimedOperator.side]
  · dsimp only
    cases k <;> rw [applyRealInterval_eq C _ .y u] <;>
      simp [evaluateFirst,evaluateSecond,applyFirst,applySecond,TimedOperator.side,TimedOperator.odd]

theorem contextRealLetterValue_smooth (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (x y : ChartTestValue G) (f g : SmoothChart G) :
    ContDiff ℝ ∞ (fun t => contextRealLetterValue C p q s k t x y f g) := by
  have hF := JointChartSmooth.fixed (smoothFirstWord C q f).property (X:=ℝ)
  have hG := JointChartSmooth.fixed (smoothSecondWord C p g).property (X:=ℝ)
  have hF' := (hF.interval C k contDiff_id).firstWord C p
  have hG' := (hG.interval C k contDiff_id).secondWord C q
  have hx := (hF' x.n x.labels x.monomial).parameter (cutCoordinates x.v)
  have hy := (hG' y.n y.labels y.monomial).parameter (cutCoordinates y.v)
  have hx' : ContDiff ℝ ∞ (fun t : ℝ => x.evaluate (evaluateFirst C p (applyRealInterval C k t (evaluateFirst C q f)))) := by
    simp only [id_eq,smoothFirstWord_eval] at hx
    exact hx
  have hy' : ContDiff ℝ ∞ (fun t : ℝ => y.evaluate (evaluateSecond C q (applyRealInterval C k t (evaluateSecond C p g)))) := by
    simp only [id_eq,smoothSecondWord_eval] at hy
    exact hy
  cases s
  · change ContDiff ℝ ∞ (fun t => x.evaluate (evaluateFirst C p (applyRealInterval C k t (evaluateFirst C q f))) * y.evaluate (evaluateSecond C q (evaluateSecond C p g)))
    exact hx'.mul contDiff_const
  · change ContDiff ℝ ∞ (fun t => x.evaluate (evaluateFirst C p (if k = .H ∨ k = .L then parityOperator (evaluateFirst C q f) else evaluateFirst C q f)) * y.evaluate (evaluateSecond C q (applyRealInterval C k t (evaluateSecond C p g))))
    exact contDiff_const.mul hy'

theorem cutoff_mul_integrableOn_halfline (T : ℝ) (hT : 0≤T) (F : ℝ→ℝ) (hF : Continuous F) :
    IntegrableOn (fun t => cutoff (T+t)*F t) (Ici (0:ℝ)) := by
  let f := fun t => cutoff (T+t)*F t
  have hf : Continuous f := (cutoff_smooth.continuous.comp (continuous_const.add continuous_id)).mul hF
  have hi : IntegrableOn f (Icc (0:ℝ) 7) := hf.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=7))
  have hind := (integrable_indicator_iff measurableSet_Icc).2 hi
  apply IntegrableOn.congr_fun hind.integrableOn _ measurableSet_Ici
  intro t ht
  by_cases hh : t ∈ Icc (0:ℝ) 7
  · simp [hh,f]
  · have ht' : 7<t := lt_of_not_ge fun h => hh ⟨ht,h⟩
    simp [hh,f,cutoff_zero (by linarith : 7≤T+t)]

theorem actual_contextTimeDerivative_integrable (C : ChartConnection G)
    (p q : List (ExpandedOperator G)) (hp : ∀ a∈p, a.noDifferential) (hq : ∀ a∈q, a.noDifferential)
    (s : Side) (k : IntervalKind) (hk : k = .K ∨ k = .L) (T : ℝ) (hT : 0≤T)
    (x y : ChartTestValue G) :
    IntegrableOn (fun t => cutoff (T+t) * contextTimeDerivativeValue C p q s k (Real.toNNReal t) x y) (Ici (0:ℝ)) := by
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let F := fun t => contextRealIntervalValue C p q s k t x y f g
  have hF := contextRealIntervalValue_smooth C p q s k x y f g
  refine IntegrableOn.congr_fun (cutoff_mul_integrableOn_halfline T hT (deriv F) (hF.continuous_deriv (by simp))) ?_ measurableSet_Ici
  intro t ht
  have he := actual_contextTimeDerivative C p q hp hq s k hk (Real.toNNReal t) x y f g
  rw [Real.coe_toNNReal _ ht] at he
  change HasDerivAt F _ t at he
  change cutoff (T+t)*deriv F t = _
  rw [he.deriv]
  rfl

theorem actual_contextLetter_integrable (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (T : ℝ) (hT : 0≤T) (x y : ChartTestValue G) (f g : SmoothChart G) :
    IntegrableOn (fun t => cutoff (T+t)*smoothContextPairValue C p q [.interval k s (Real.toNNReal t)] x y f g)
      (Ici (0:ℝ)) := by
  refine IntegrableOn.congr_fun (cutoff_mul_integrableOn_halfline T hT _
    (contextRealLetterValue_smooth C p q s k x y f g).continuous) ?_ measurableSet_Ici
  intro t ht
  have he := contextRealLetterValue_eq C p q s k (Real.toNNReal t) x y f g
  rw [Real.coe_toNNReal _ ht] at he
  change cutoff (T+t)*contextRealLetterValue C p q s k t x y f g = _
  rw [he]

theorem actual_context_H_integral (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p q : List (ExpandedOperator G)) (hp : ∀ a∈p, a.noDifferential) (hq : ∀ a∈q, a.noDifferential)
    (s : Side) (T : ℝ) (hT : 0≤T) (x y : ChartTestValue G) :
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    (∫ t in Ici (0:ℝ), cutoff (T+t) *
        (localExpandedBracket C .x p q (.letter (.interval .H s (Real.toNNReal t))) x y f g +
         localExpandedBracket C .y p q (.letter (.interval .H s (Real.toNNReal t))) x y f g)) =
      (∫ t in Ici (0:ℝ), cutoff (T+t) * smoothContextPairValue C p q [.interval .Y s (Real.toNNReal t)] x y f g) -
      cutoff T*expandedPairValue C (p++q) x y f g -
      ∫ t in Ici (0:ℝ), deriv cutoff (T+t) * contextRealIntervalValue C p q s .K t x y f g := by
  dsimp only
  simp_rw [actual_totalBracket_H,mul_add]
  change (∫ t in Ici (0:ℝ), cutoff (T+t)*contextTimeDerivativeValue (R.connection τ) p q s .K (Real.toNNReal t) x y +
    cutoff (T+t)*smoothContextPairValue (R.connection τ) p q [.interval .Y s (Real.toNNReal t)] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩) = _
  rw [integral_add (actual_contextTimeDerivative_integrable _ p q hp hq s .K (Or.inl rfl) T hT x y)
    (actual_contextLetter_integrable _ p q s .Y T hT x y _ _)]
  rw [actual_contextCutoffIBP R τ p q hp hq s .K (Or.inl rfl) T hT x y]
  simp
  ring

theorem actual_contextCurvature_before_integrable (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s k : Side) (T : ℝ) (hT : 0≤T) (x y : ChartTestValue G) (f g : SmoothChart G) :
    IntegrableOn (fun t => cutoff (T+t)*smoothContextPairValue C p q
      [.curvature k,.interval .H s (Real.toNNReal t)] x y f g) (Ici (0:ℝ)) := by
  convert actual_contextLetter_integrable C (p++[.letter (.curvature k)]) q s .H T hT x y f g using 1
  funext t
  simp only [smoothContextPairValue,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]

theorem actual_contextCurvature_after_integrable (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s k : Side) (T : ℝ) (hT : 0≤T) (x y : ChartTestValue G) (f g : SmoothChart G) :
    IntegrableOn (fun t => cutoff (T+t)*smoothContextPairValue C p q
      [.interval .H s (Real.toNNReal t),.curvature k] x y f g) (Ici (0:ℝ)) := by
  simpa [smoothContextPairValue,List.append_assoc] using
    actual_contextLetter_integrable C p (.letter (.curvature k)::q) s .H T hT x y f g

theorem actual_context_Y_integral (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p q : List (ExpandedOperator G)) (hp : ∀ a∈p, a.noDifferential) (hq : ∀ a∈q, a.noDifferential)
    (s : Side) (T : ℝ) (hT : 0≤T) (x y : ChartTestValue G) :
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    (∫ t in Ici (0:ℝ), cutoff (T+t) *
        (localExpandedBracket C .x p q (.letter (.interval .Y s (Real.toNNReal t))) x y f g +
         localExpandedBracket C .y p q (.letter (.interval .Y s (Real.toNNReal t))) x y f g)) =
      (∫ t in Ici (0:ℝ), cutoff (T+t)*smoothContextPairValue C p q [.curvature .x,.interval .H s (Real.toNNReal t)] x y f g) -
      (∫ t in Ici (0:ℝ), cutoff (T+t)*smoothContextPairValue C p q [.interval .H s (Real.toNNReal t),.curvature .x] x y f g) +
      ((∫ t in Ici (0:ℝ), cutoff (T+t)*smoothContextPairValue C p q [.curvature .y,.interval .H s (Real.toNNReal t)] x y f g) -
       (∫ t in Ici (0:ℝ), cutoff (T+t)*smoothContextPairValue C p q [.interval .H s (Real.toNNReal t),.curvature .y] x y f g)) +
      (if s = .x then -1 else 1) *
      ∫ t in Ici (0:ℝ), deriv cutoff (T+t) * contextRealIntervalValue C p q s .L t x y f g := by
  dsimp only
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let A := fun t => cutoff (T+t)*smoothContextPairValue C p q [.curvature .x,.interval .H s (Real.toNNReal t)] x y f g
  let B := fun t => cutoff (T+t)*smoothContextPairValue C p q [.interval .H s (Real.toNNReal t),.curvature .x] x y f g
  let A' := fun t => cutoff (T+t)*smoothContextPairValue C p q [.curvature .y,.interval .H s (Real.toNNReal t)] x y f g
  let B' := fun t => cutoff (T+t)*smoothContextPairValue C p q [.interval .H s (Real.toNNReal t),.curvature .y] x y f g
  let F := fun t => cutoff (T+t)*contextTimeDerivativeValue C p q s .L (Real.toNNReal t) x y
  let c : ℝ := if s = .x then 1 else -1
  have hA : IntegrableOn A (Ici (0:ℝ)) := actual_contextCurvature_before_integrable C p q s .x T hT x y f g
  have hB : IntegrableOn B (Ici (0:ℝ)) := actual_contextCurvature_after_integrable C p q s .x T hT x y f g
  have hA' : IntegrableOn A' (Ici (0:ℝ)) := actual_contextCurvature_before_integrable C p q s .y T hT x y f g
  have hB' : IntegrableOn B' (Ici (0:ℝ)) := actual_contextCurvature_after_integrable C p q s .y T hT x y f g
  have hF : IntegrableOn F (Ici (0:ℝ)) := actual_contextTimeDerivative_integrable C p q hp hq s .L (Or.inr rfl) T hT x y
  have hIBP := actual_contextCutoffIBP R τ p q hp hq s .L (Or.inr rfl) T hT x y
  have he : (∫ t in Ici (0:ℝ), cutoff (T+t) *
        (localExpandedBracket C .x p q (.letter (.interval .Y s (Real.toNNReal t))) x y f g +
         localExpandedBracket C .y p q (.letter (.interval .Y s (Real.toNNReal t))) x y f g)) =
      ∫ t in Ici (0:ℝ), ((A t-B t)+(A' t-B' t))+c*F t := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change cutoff (T+t)*(localExpandedBracket C .x p q (.letter (.interval .Y (s) (Real.toNNReal t))) x y f g +
      localExpandedBracket C .y p q (.letter (.interval .Y s (Real.toNNReal t))) x y f g) = _
    rw [actual_totalBracket_Y]
    simp only [A,B,A',B',F,c,contextTimeDerivativeValue,f,g]
    ring
  rw [he]
  change (∫ t in Ici (0:ℝ), (A t-B t)+(A' t-B' t)+c*F t) =
    (∫ t in Ici (0:ℝ), A t)-(∫ t in Ici (0:ℝ), B t)+
    ((∫ t in Ici (0:ℝ), A' t)-(∫ t in Ici (0:ℝ), B' t)) +
    (if s = .x then -1 else 1) * ∫ t in Ici (0:ℝ), deriv cutoff (T+t)*contextRealIntervalValue C p q s .L t x y f g
  have hsum := integral_add ((hA.sub hB).add (hA'.sub hB')) (hF.const_mul c)
  change (∫ t in Ici (0:ℝ), A t-B t+(A' t-B' t)+c*F t) =
    (∫ t in Ici (0:ℝ), A t-B t+(A' t-B' t))+(∫ t in Ici (0:ℝ),c*F t) at hsum
  have hsum' := integral_add (hA.sub hB) (hA'.sub hB')
  change (∫ t in Ici (0:ℝ), A t-B t+(A' t-B' t)) =
    (∫ t in Ici (0:ℝ), A t-B t)+(∫ t in Ici (0:ℝ),A' t-B' t) at hsum'
  rw [hsum,hsum',integral_sub hA hB,integral_sub hA' hB',integral_const_mul]
  change (∫ t in Ici (0:ℝ), F t) = _ at hIBP
  rw [hIBP]
  cases s <;> simp [c] <;> ring

end Novikov.PathCalculus
