module

public import Novikov.PathGeneralIBP
public import Novikov.SlotEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

def realWordScalar {m : ℕ} (C : ChartConnection G) (w : OperatorWord) (b : Fin (m+1)→G)
    (x y : ChartTestValue G) (u : Times m) : ℝ :=
  let W := expandedParamWord w b
  x.evaluate (evaluateParamFirst C W u x.form.charts)*y.evaluate (evaluateParamSecond C W u y.form.charts)

theorem realWordScalar_smooth {m : ℕ} (C : ChartConnection G) (w : OperatorWord) (b : Fin (m+1)→G)
    (x y : ChartTestValue G) : ContDiff ℝ ∞ (realWordScalar C w b x y) := by
  let W := expandedParamWord w b
  have hx := evaluateParamFirst_smooth C W (expandedParamWord_smooth w b) (JointChartSmooth.fixed x.form.smooth)
  have hy := evaluateParamSecond_smooth C W (expandedParamWord_smooth w b) (JointChartSmooth.fixed y.form.smooth)
  exact ((hx x.n x.labels x.monomial).parameter (cutCoordinates x.v)).mul
    ((hy y.n y.labels y.monomial).parameter (cutCoordinates y.v))

theorem realWordScalar_eq {m : ℕ} (C : ChartConnection G) (w : OperatorWord) (b : Fin (m+1)→G)
    (x y : ChartTestValue G) (u : Times m) (hu : u∈orthant m) :
    realWordScalar C w b x y u=wordScalar C w u b x y := by
  unfold realWordScalar wordScalar expandedPairValue
  dsimp only
  rw [evaluateParamFirst_eq C _ _ (expandedParamWord_nonneg w b u hu),
    evaluateParamSecond_eq C _ _ (expandedParamWord_nonneg w b u hu),expandedParamWord_specialize]

theorem timeMultiplier_integrable {m : ℕ} (φ F : Times m→ℝ)
    (hφ : ContinuousOn φ (orthant m)) (hF : ContinuousOn F (orthant m)) (T : ℝ)
    (hSup : ∀ u∈orthant m,T<totalTime u→φ u=0) :
    IntegrableOn (fun u=>φ u*F u) (orthant m) := by
  let H := fun u=>φ u*F u
  have hH : ContinuousOn H (orthant m) := hφ.mul hF
  have hi : IntegrableOn H (timeSimplex m T) := (hH.mono inter_subset_left).integrableOn_compact (timeSimplex_isCompact m T)
  apply IntegrableOn.congr_fun (hi.integrable_indicator (measurableSet_timeSimplex m T)).integrableOn _ (orthant_measurable m)
  intro u hu
  by_cases ht : totalTime u≤T
  · exact indicator_of_mem (show u∈timeSimplex m T from ⟨hu,ht⟩) H
  · rw [indicator_of_notMem (show u∉timeSimplex m T from fun hh=>ht hh.2)]
    simp [hSup u hu (lt_of_not_ge ht)]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem slicePartial_continuous {n : ℕ} (i : Fin (n+1)) (F : Times (n+1)→ℝ)
    (hF : ContDiff ℝ ∞ F) : Continuous (slicePartial i F) := by
  have he : slicePartial i F = fun u=>fderiv ℝ F u (Pi.single i 1) := by
    funext u
    unfold slicePartial
    have h : (fun t : ℝ=>(i.insertNth t (fun j=>u (i.succAbove j)) : Times (n+1)))=fun t : ℝ=>Function.update u i t := by
      funext t j
      refine i.succAboveCases ?_ (fun j=>?_ ) j
      · simp
      · simp [Fin.succAbove_ne]
    have he : (fun t : ℝ=>F (i.insertNth t (fun j=>u (i.succAbove j))))=F ∘ (fun t : ℝ=>Function.update u i t) := congrArg (fun g=>F ∘ g) h
    rw [he]
    have hh : HasFDerivAt F (fderiv ℝ F u) (Function.update u i (u i)) := by rw [Function.update_eq_self]; exact (hF.differentiable (by simp) u).hasFDerivAt
    exact (hh.comp_hasDerivAt (u i) (_root_.hasDerivAt_update u i _)).deriv
  rw [he]
  exact ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem slotPartial_realWordScalar {n : ℕ} (C : ChartConnection G) (a : WordSlot)
    (ha : a.letter.kind.intervalCount=1) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (k : IntervalKind) (hk : k=.K ∨ k=.L) (v : Times n) (hv : v∈orthant n)
    (g : Fin (n+2)→G) (t : ℝ) (ht : 0≤t) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    let w := slotIntervalWord a k
    slicePartial i (realWordScalar C w g x y) (i.insertNth t v) =
      contextTimeDerivativeValue C (firstContext a.leftWord (i.insertNth 0 v) g)
        (lastContext a.leftWord a.rightWord (i.insertNth 0 v) g) a.letter.side k (Real.toNNReal t) x y := by
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let w := slotIntervalWord a k
  let p := firstContext a.leftWord (i.insertNth 0 v) g
  let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
  let F := fun t=>realWordScalar C w g x y (i.insertNth t v)
  let H := fun t=>contextRealIntervalValue C p q a.letter.side k t x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩
  have hf : ContDiff ℝ ∞ F := (realWordScalar_smooth C w g x y).comp (insertNth_smooth i v)
  have he (r : ℝ) (hr : r∈Ici 0) : F r=H r := by
    have hu : i.insertNth r v∈orthant (n+1) := by
      intro j; refine i.succAboveCases ?_ (fun j=>?_) j
      · simpa using hr
      · simpa using hv j
    unfold F H
    rw [realWordScalar_eq _ _ _ _ _ _ hu]
    have hw := wordScalar_replace_interval C a ha hlen k v g r x y
    change wordScalar C w (i.insertNth r v) g x y=_ at hw
    rw [hw]
    have hh := contextRealIntervalValue_eq C p q a.letter.side k hk (Real.toNNReal r) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩
    rw [Real.coe_toNNReal _ hr] at hh
    exact hh.symm
  have hD := actual_contextTimeDerivative_all C p q a.letter.side k hk (Real.toNNReal t) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩
  rw [Real.coe_toNNReal _ ht] at hD
  change HasDerivAt H _ t at hD
  have hD' := hD.hasDerivWithinAt.congr he (he t ht)
  have huniq := (uniqueDiffWithinAt_Ici t).mono (Ici_subset_Ici.mpr ht)
  change slicePartial i _ _=_
  rw [slicePartial_insert]
  change deriv F t=_
  rw [← (hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin huniq,hD'.derivWithin huniq]
  rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem wordScalar_multiplier_partial_IBP {n : ℕ} (C : ChartConnection G) (w : OperatorWord)
    (i : Fin (n+1)) (g : Fin (n+2)→G) (x y : ChartTestValue G)
    (φ : Times (n+1)→ℝ) (hφ : ContDiffOn ℝ ∞ φ (orthant (n+1))) (T : ℝ)
    (hSup : ∀ u∈orthant (n+1),T<totalTime u→φ u=0) :
    (∫ u in orthant (n+1),φ u*slicePartial i (realWordScalar C w g x y) u)=
      -(∫ v in orthant n,φ (i.insertNth 0 v)*wordScalar C w (i.insertNth 0 v) g x y) -
      ∫ u in orthant (n+1),coordDeriv i φ u*wordScalar C w u g x y := by
  let F := realWordScalar C w g x y
  have hF : ContDiff ℝ ∞ F := realWordScalar_smooth C w g x y
  have hD := (coordDeriv_smooth φ hφ i).continuousOn
  have hDS := coordDeriv_support φ T hSup i
  have hL := timeMultiplier_integrable φ (slicePartial i F) hφ.continuousOn (slicePartial_continuous i F hF).continuousOn T hSup
  have hR := timeMultiplier_integrable (coordDeriv i φ) F hD hF.continuous.continuousOn T hDS
  have hFace : IntegrableOn (fun v=>φ (i.insertNth 0 v)*F (i.insertNth 0 v)) (orthant n) := by
    refine timeMultiplier_integrable (fun v=>φ (i.insertNth 0 v)) (fun v=>F (i.insertNth 0 v))
      (hφ.continuousOn.comp (faceMap_smooth i).continuous.continuousOn (faceMap_orthant i))
      ((hF.continuous.comp (faceMap_smooth i).continuous).continuousOn) T ?_
    intro v hv ht; exact hSup _ (faceMap_orthant i v hv) (by rw [totalTime_insert]; linarith)
  have he := multiplier_multidim_integration_by_parts i φ F hφ (hF.of_le (by simp)) T hSup hL hR hFace
  simp only [smul_eq_mul] at he
  change _ = _ at he
  rw [he]
  congr 1
  · congr 1
    apply setIntegral_congr_fun (orthant_measurable n)
    intro v hv
    change φ (i.insertNth 0 v)*realWordScalar C w g x y (i.insertNth 0 v)=_
    rw [realWordScalar_eq _ _ _ _ _ _ (faceMap_orthant i v hv)]
  · apply setIntegral_congr_fun (orthant_measurable _)
    intro u hu
    change coordDeriv i φ u*realWordScalar C w g x y u=_
    rw [realWordScalar_eq _ _ _ _ _ _ hu]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

def rawSlotBracket {m : ℕ} (C : ChartConnection G) (s : Side) (a : WordSlot) (u : Times m)
    (g : Fin (m+1)→G) (x y : ChartTestValue G) : ℝ :=
  wordScalar C (a.leftWord++[⟨.D,s⟩,a.letter]++a.rightWord) u g x y -
    Novikov.IntegratedWords.paritySign a.letter * wordScalar C (a.leftWord++[a.letter,⟨.D,s⟩]++a.rightWord) u g x y

theorem rawSlotBracket_insert {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (a : WordSlot) (ha : a.letter.kind.intervalCount=1) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (v : Times n) (g : Fin (n+2)→G) (t : ℝ) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    rawSlotBracket (R.connection τ) s a (i.insertNth t v) g x y =
      localExpandedBracket (R.connection τ) s (firstContext a.leftWord (i.insertNth 0 v) g)
        (lastContext a.leftWord a.rightWord (i.insertNth 0 v) g) (.letter (timedOf a.letter (Real.toNNReal t))) x y
        ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let b : WordSlot := ⟨a.leftWord,a.letter,a.rightWord,1⟩
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let C := R.connection τ
  have he := slotBracketAux_insert C s b ha hlen v g t x y f z
  have hh := slotBracketAux_eq_words R τ s [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z b
  change slotBracketAux C s [.translation (g 0)] [] (timeFunction (i.insertNth t v)) (incrementFunction g) 0 1 x y f z b = _ at he
  rw [hh,assignedPairValue_eq_wordScalar,assignedPairValue_eq_wordScalar] at he
  simpa [b,rawSlotBracket,C,f,z] using he

theorem localExpandedBracket_other (C : ChartConnection G) (s t : Side) (h : s≠t)
    (k : IntervalKind) (u : ℝ≥0) (p q : List (ExpandedOperator G)) (x y : ChartTestValue G) (f z : SmoothChart G) :
    localExpandedBracket C s p q (.letter (.interval k t u)) x y f z=0 := by
  simp [localExpandedBracket,smoothBracketValue,h]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem rawSlotBracket_H_insert {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : WordSlot) (ha : a.letter.kind=.H) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (v : Times n) (hv : v∈orthant n) (g : Fin (n+2)→G) (t : ℝ) (ht : 0≤t) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter (by simp [ha,OperatorKind.intervalCount]) hlen
    let C := R.connection τ
    rawSlotBracket C a.letter.side a (i.insertNth t v) g x y =
      wordScalar C (slotIntervalWord a .Y) (i.insertNth t v) g x y +
      slicePartial i (realWordScalar C (slotIntervalWord a .K) g x y) (i.insertNth t v) := by
  have hcount : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  dsimp only
  rw [rawSlotBracket_insert R τ a.letter.side a hcount hlen v g t x y]
  let i := intervalPosition a.leftWord a.rightWord a.letter hcount hlen
  let C := R.connection τ
  let p := firstContext a.leftWord (i.insertNth 0 v) g
  let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
  let s := a.letter.side
  have hY := wordScalar_replace_interval C a hcount hlen .Y v g t x y
  have hK := slotPartial_realWordScalar C a hcount hlen .K (Or.inl rfl) v hv g t ht x y
  change wordScalar C (slotIntervalWord a .Y) (i.insertNth t v) g x y = _ at hY
  change localExpandedBracket C s p q (.letter (timedOf a.letter (Real.toNNReal t))) x y _ _ = _
  rw [hY,hK,show timedOf a.letter (Real.toNNReal t)=.interval .H s (Real.toNNReal t) by simp [timedOf,ha,s]]
  simp [localExpandedBracket,smoothBracketValue,smoothContextPairValue_eq,contextTimeDerivativeValue,C,p,q,s,add_comm,i]

theorem rawSlotBracket_Y_insert {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : WordSlot) (ha : a.letter.kind=.Y) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (v : Times n) (hv : v∈orthant n) (g : Fin (n+2)→G) (t : ℝ) (ht : 0≤t) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter (by simp [ha,OperatorKind.intervalCount]) hlen
    let C := R.connection τ
    rawSlotBracket C a.letter.side a (i.insertNth t v) g x y =
      wordScalar C (slotCurvatureWord a a.letter.side true) (i.insertNth t v) g x y -
      wordScalar C (slotCurvatureWord a a.letter.side false) (i.insertNth t v) g x y +
      (if a.letter.side=.x then 1 else -1)*slicePartial i (realWordScalar C (slotIntervalWord a .L) g x y) (i.insertNth t v) := by
  have hcount : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  dsimp only
  rw [rawSlotBracket_insert R τ a.letter.side a hcount hlen v g t x y]
  let i := intervalPosition a.leftWord a.rightWord a.letter hcount hlen
  let C := R.connection τ
  let p := firstContext a.leftWord (i.insertNth 0 v) g
  let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
  let s := a.letter.side
  have hA := wordScalar_replace_curvatureBefore C a hcount hlen s v g t x y
  have hB := wordScalar_replace_curvatureAfter R τ a hcount hlen s v g t x y
  have hL := slotPartial_realWordScalar C a hcount hlen .L (Or.inr rfl) v hv g t ht x y
  change wordScalar C (slotCurvatureWord a s true) (i.insertNth t v) g x y = _ at hA
  change wordScalar C (slotCurvatureWord a s false) (i.insertNth t v) g x y = _ at hB
  change localExpandedBracket C s p q (.letter (timedOf a.letter (Real.toNNReal t))) x y _ _ = _
  rw [hA,hB,hL,show timedOf a.letter (Real.toNNReal t)=.interval .Y s (Real.toNNReal t) by simp [timedOf,ha,s]]
  simp [localExpandedBracket,smoothBracketValue,smoothContextPairValue_eq,contextTimeDerivativeValue,C,p,q,s,i]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem rawSlotBracket_H_integral {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : WordSlot) (ha : a.letter.kind=.H) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) (φ : Times (n+1)→ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (orthant (n+1))) (T : ℝ) (hSup : ∀ u∈orthant (n+1),T<totalTime u→φ u=0) :
    let i := intervalPosition a.leftWord a.rightWord a.letter (by simp [ha,OperatorKind.intervalCount]) hlen
    let C := R.connection τ
    (∫ u in orthant (n+1), φ u*rawSlotBracket C a.letter.side a u g x y) =
      (∫ u in orthant (n+1), φ u*wordScalar C (slotIntervalWord a .Y) u g x y) -
      (∫ v in orthant n, φ (i.insertNth 0 v)*wordScalar C (slotIntervalWord a .K) (i.insertNth 0 v) g x y) -
      ∫ u in orthant (n+1), coordDeriv i φ u*wordScalar C (slotIntervalWord a .K) u g x y := by
  let i := intervalPosition a.leftWord a.rightWord a.letter (by simp [ha,OperatorKind.intervalCount]) hlen
  let C := R.connection τ
  let F := realWordScalar C (slotIntervalWord a .K) g x y
  let Y := fun u=>wordScalar C (slotIntervalWord a .Y) u g x y
  have hiY := timeMultiplier_integrable φ Y hφ.continuousOn (wordScalar_continuousOn _ _ _ _ _) T hSup
  have hiF := timeMultiplier_integrable φ (slicePartial i F) hφ.continuousOn (slicePartial_continuous i F (realWordScalar_smooth _ _ _ _ _)).continuousOn T hSup
  have he : (∫ u in orthant (n+1), φ u*rawSlotBracket C a.letter.side a u g x y) =
      ∫ u in orthant (n+1), φ u*Y u+φ u*slicePartial i F u := by
    apply setIntegral_congr_fun (orthant_measurable _)
    intro u hu
    let v : Times n := fun j=>u (i.succAbove j)
    have hv : v∈orthant n := fun j=>hu _
    have ht : i.insertNth (u i) v=u := by
      funext j
      refine i.succAboveCases ?_ (fun j=>?_) j <;> simp [v]
    have hh := rawSlotBracket_H_insert R τ a ha hlen v hv g (u i) (hu i) x y
    change rawSlotBracket C a.letter.side a (i.insertNth (u i) v) g x y = _ at hh
    rw [ht] at hh
    change φ u*rawSlotBracket C a.letter.side a u g x y=_
    rw [hh]
    change φ u*(Y u+slicePartial i F u)=_
    ring
  dsimp only
  rw [he,integral_add hiY hiF,wordScalar_multiplier_partial_IBP C (slotIntervalWord a .K) i g x y φ hφ T hSup]
  ring

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem rawSlotBracket_Y_integral {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : WordSlot) (ha : a.letter.kind=.Y) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) (φ : Times (n+1)→ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (orthant (n+1))) (T : ℝ) (hSup : ∀ u∈orthant (n+1),T<totalTime u→φ u=0) :
    let i := intervalPosition a.leftWord a.rightWord a.letter (by simp [ha,OperatorKind.intervalCount]) hlen
    let C := R.connection τ
    (∫ u in orthant (n+1), φ u*rawSlotBracket C a.letter.side a u g x y) =
      (∫ u in orthant (n+1), φ u*wordScalar C (slotCurvatureWord a a.letter.side true) u g x y) -
      (∫ u in orthant (n+1), φ u*wordScalar C (slotCurvatureWord a a.letter.side false) u g x y) -
      (if a.letter.side=.x then 1 else -1) * ∫ u in orthant (n+1), coordDeriv i φ u*wordScalar C (slotIntervalWord a .L) u g x y := by
  have hcount : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let i := intervalPosition a.leftWord a.rightWord a.letter hcount hlen
  let C := R.connection τ
  let s := a.letter.side
  let σ : ℝ := if s=.x then 1 else -1
  let F := realWordScalar C (slotIntervalWord a .L) g x y
  let A := fun u=>wordScalar C (slotCurvatureWord a s true) u g x y
  let B := fun u=>wordScalar C (slotCurvatureWord a s false) u g x y
  have hiA := timeMultiplier_integrable φ A hφ.continuousOn (wordScalar_continuousOn _ _ _ _ _) T hSup
  have hiB := timeMultiplier_integrable φ B hφ.continuousOn (wordScalar_continuousOn _ _ _ _ _) T hSup
  have hiF := timeMultiplier_integrable φ (slicePartial i F) hφ.continuousOn (slicePartial_continuous i F (realWordScalar_smooth _ _ _ _ _)).continuousOn T hSup
  have he : (∫ u in orthant (n+1), φ u*rawSlotBracket C s a u g x y) =
      ∫ u in orthant (n+1), (φ u*A u-φ u*B u)+σ*(φ u*slicePartial i F u) := by
    apply setIntegral_congr_fun (orthant_measurable _)
    intro u hu
    let v : Times n := fun j=>u (i.succAbove j)
    have hv : v∈orthant n := fun j=>hu _
    have ht : i.insertNth (u i) v=u := by
      funext j
      refine i.succAboveCases ?_ (fun j=>?_) j <;> simp [v]
    have hh := rawSlotBracket_Y_insert R τ a ha hlen v hv g (u i) (hu i) x y
    change rawSlotBracket C s a (i.insertNth (u i) v) g x y = _ at hh
    rw [ht] at hh
    change φ u*rawSlotBracket C s a u g x y=_
    rw [hh]
    change φ u*(A u-B u+σ*slicePartial i F u)=_
    ring
  have hface : (∫ v in orthant n,φ (i.insertNth 0 v)*wordScalar C (slotIntervalWord a .L) (i.insertNth 0 v) g x y)=0 := by
    calc
      _ = ∫ v in orthant n,(0:ℝ) := by
        apply setIntegral_congr_fun (orthant_measurable n)
        intro v hv
        have hh := wordScalar_replace_interval C a hcount hlen .L v g 0 x y
        change wordScalar C (slotIntervalWord a .L) (i.insertNth 0 v) g x y=_ at hh
        change _*wordScalar C (slotIntervalWord a .L) (i.insertNth 0 v) g x y=0
        rw [hh,Real.toNNReal_zero,actual_contextL_zero]
        simp
      _ = _ := by simp
  dsimp only
  change (∫ u in orthant (n+1), φ u*rawSlotBracket C s a u g x y) = _
  rw [he]
  have hsum := integral_add (hiA.sub hiB) (hiF.const_mul σ)
  change (∫ u in orthant (n+1), φ u*A u-φ u*B u+σ*(φ u*slicePartial i F u)) = _ at hsum
  rw [hsum]
  change ((∫ u in orthant (n+1), φ u*A u-φ u*B u) + (∫ u in orthant (n+1), σ*(φ u*slicePartial i F u))) = _
  rw [integral_sub hiA hiB,integral_const_mul,
    wordScalar_multiplier_partial_IBP C (slotIntervalWord a .L) i g x y φ hφ T hSup,hface]
  change _ = (∫ u in orthant (n+1), φ u*A u)-(∫ u in orthant (n+1), φ u*B u)-σ*_
  ring

end Novikov.PathCalculus
