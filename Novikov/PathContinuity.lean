module

public import Novikov.PathLinear

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def JointCD (f : X → (ℤ → ℝ) → ℝ) : Prop :=
  ∀ (S : Finset ℤ) (v : ℤ → ℝ), ContDiff ℝ ∞ (fun z : X × (S → ℝ) => f z.1 (updateFinset v S z.2))

theorem JointCD.fixed {f : (ℤ→ℝ)→ℝ} (hf : Gr.CD ∞ f) : JointCD (fun (_ : X) => f) :=
  fun S v => (hf S v).comp contDiff_snd

theorem JointCD.add {f g : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (hg : JointCD g) :
    JointCD (fun z v => f z v+g z v) := fun S v => (hf S v).add (hg S v)

theorem JointCD.sub {f g : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (hg : JointCD g) :
    JointCD (fun z v => f z v-g z v) := fun S v => (hf S v).sub (hg S v)

theorem JointCD.neg {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) :
    JointCD (fun z v => -f z v) := fun S v => (hf S v).neg

theorem JointCD.mul {f g : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (hg : JointCD g) :
    JointCD (fun z v => f z v*g z v) := fun S v => (hf S v).mul (hg S v)

theorem JointCD.sum {ι : Type*} {s : Finset ι} {f : ι→X→(ℤ→ℝ)→ℝ}
    (hf : ∀ i ∈ s, JointCD (f i)) : JointCD (fun z v => ∑ i ∈ s, f i z v) :=
  fun S v => ContDiff.sum fun i hi => hf i hi S v

theorem JointCD.const (c : ℝ) : JointCD (fun (_ : X) (_ : ℤ→ℝ) => c) := fun _ _ => contDiff_const

theorem JointCD.zsmul {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (c : ℤ) :
    JointCD (fun z v => c • f z v) := by
  intro S v
  exact (hf S v).const_smul c

theorem JointCD.compCoordinates {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f)
    (S T : Finset ℤ) (v : ℤ→ℝ) (γ : X × (S→ℝ) → ℤ → ℝ)
    (hγ : ∀ z i, i ∉ T → γ z i = v i)
    (hc : ∀ i ∈ T, ContDiff ℝ ∞ (fun z => γ z i)) :
    ContDiff ℝ ∞ (fun z => f z.1 (γ z)) := by
  have h : (fun z => f z.1 (γ z)) =
      (fun z : X × (T→ℝ) => f z.1 (updateFinset v T z.2)) ∘
        (fun z => (z.1,fun i : T => γ z i)) := by
    funext z
    congr 1
    funext i
    by_cases hi : i ∈ T
    · simp [updateFinset,hi]
    · simp [updateFinset,hi,hγ z i hi]
  rw [h]
  exact (hf T v).comp (contDiff_fst.prodMk (contDiff_pi.2 fun i => hc i i.property))

theorem JointCD.update {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (j : ℤ) {u : X→ℝ}
    (hu : ContDiff ℝ ∞ u) : JointCD (fun z v => f z (Function.update v j (u z))) := by
  intro S v
  apply hf.compCoordinates S (insert j S) v
  · intro z i hi
    have h : i ≠ j ∧ i ∉ S := by simpa using hi
    simp [Function.update_of_ne h.1,updateFinset,h.2]
  · intro i hi
    by_cases h : i=j
    · subst i; simp only [Function.update_self]; exact hu.comp contDiff_fst
    · simp only [Function.update_of_ne h]
      exact (Gr.contDiff_updateFinset_apply S v i).comp contDiff_snd

theorem JointCD.moveCuts {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (T : Finset ℤ) (j : ℤ) :
    JointCD (fun z v => f z (moveCuts T j v)) := by
  intro S v
  apply hf.compCoordinates S (insert j (T ∪ S)) v
  · intro z i hi
    have h : i ≠ j ∧ i ∉ T ∧ i ∉ S := by simpa using hi
    simp [Novikov.PathCalculus.moveCuts,h.1,h.2.1,updateFinset,h.2.2]
  · intro i hi
    simp only [Novikov.PathCalculus.moveCuts]
    split_ifs
    · exact ((Gr.contDiff_updateFinset_apply S v j).comp contDiff_snd).neg
    · exact ((Gr.contDiff_updateFinset_apply S v i).comp contDiff_snd).sub ((Gr.contDiff_updateFinset_apply S v j).comp contDiff_snd)
    · exact (Gr.contDiff_updateFinset_apply S v i).comp contDiff_snd

theorem JointCD.pd_eq_fderiv {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) {T : Finset ℤ} {j : ℤ}
    (hj : j ∈ T) (v : ℤ→ℝ) (p : X) (x : T→ℝ) :
    Gr.pd j (f p) (updateFinset v T x) =
      fderiv ℝ (fun z : X × (T→ℝ) => f z.1 (updateFinset v T z.2)) (p,x) (0,Pi.single ⟨j,hj⟩ 1) := by
  have h₁ := ((hf T v).differentiable (by simp)) (p,x)
  have h₂ : HasDerivAt (fun t => (p,Function.update x ⟨j,hj⟩ t))
      (0,Pi.single ⟨j,hj⟩ 1) (x ⟨j,hj⟩) := by
    exact (hasDerivAt_const _ p).prodMk (_root_.hasDerivAt_update x ⟨j,hj⟩ _)
  have h₃ : HasFDerivAt (fun z : X × (T→ℝ) => f z.1 (updateFinset v T z.2))
      (fderiv ℝ (fun z : X × (T→ℝ) => f z.1 (updateFinset v T z.2)) (p,x))
      (p,Function.update x ⟨j,hj⟩ (x ⟨j,hj⟩)) := by
    rw [Function.update_eq_self]; exact h₁.hasFDerivAt
  have h₄ := (h₃.comp_hasDerivAt _ h₂).deriv
  rw [← h₄,Gr.pd]
  have he : updateFinset v T x j = x ⟨j,hj⟩ := by simp [updateFinset,hj]
  rw [he]
  congr 1
  funext t
  simp only [Function.comp,Gr.updateFinset_update]

theorem JointCD.pd {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (j : ℤ) :
    JointCD (fun z => Gr.pd j (f z)) := by
  intro S v
  let T := insert j S
  have hj : j ∈ T := Finset.mem_insert_self j S
  have hST : S ⊆ T := Finset.subset_insert j S
  have h : (fun z : X × (S→ℝ) => Gr.pd j (f z.1) (updateFinset v S z.2)) =
      (fun z : X × (T→ℝ) =>
        fderiv ℝ (fun z : X × (T→ℝ) => f z.1 (updateFinset v T z.2)) z (0,Pi.single ⟨j,hj⟩ 1)) ∘
      (fun z : X × (S→ℝ) => (z.1,fun i : T => updateFinset v S z.2 i)) := by
    funext z
    simp only [Function.comp]
    rw [← hf.pd_eq_fderiv hj]
    congr 1
    funext i
    by_cases hi : i ∈ T
    · simp [updateFinset,hi]
    · have hiS : i ∉ S := fun h => hi (hST h)
      simp [updateFinset,hi,hiS]
  rw [h]
  exact (((hf T v).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).comp
    (contDiff_fst.prodMk (contDiff_pi.2 fun i => (Gr.contDiff_updateFinset_apply S v i).comp contDiff_snd))

theorem JointCD.parameter {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (v : ℤ→ℝ) : ContDiff ℝ ∞ (fun z => f z v) := by
  simpa [Function.comp_def,updateFinset] using (hf ∅ v).comp (contDiff_id.prodMk (contDiff_const (c := fun _ : (∅ : Finset ℤ) => 0)))

def JointGCD (f : X→LocalForm) : Prop := ∀ I, JointCD (fun z v => f z v I)

theorem JointGCD.fixed {f : LocalForm} (hf : Gr.GCD ∞ f) : JointGCD (fun (_ : X) => f) :=
  fun I => JointCD.fixed (hf I)

theorem JointGCD.add {f g : X→LocalForm} (hf : JointGCD f) (hg : JointGCD g) :
    JointGCD (fun z v => f z v + g z v) := fun I => (hf I).add (hg I)

theorem JointGCD.neg {f : X→LocalForm} (hf : JointGCD f) : JointGCD (fun z v => -f z v) :=
  fun I => (hf I).neg

theorem JointGCD.mul {f g : X→LocalForm} (hf : JointGCD f) (hg : JointGCD g) :
    JointGCD (fun z v => f z v * g z v) := by
  intro I
  simp only [Gr.mul_apply]
  exact JointCD.sum fun J _ => ((hf J).mul (hg _)).zsmul _

theorem JointGCD.smul {c : X→(ℤ→ℝ)→ℝ} {f : X→LocalForm} (hc : JointCD c) (hf : JointGCD f) :
    JointGCD (fun z v => c z v • f z v) := fun I => hc.mul (hf I)

theorem JointGCD.horizontal {f : X→LocalForm} (hf : JointGCD f) (j : ℤ) :
    JointGCD (fun z => horizontal j (f z)) := by
  intro I
  simp only [Novikov.PathCalculus.horizontal,Gr.omitAxis_apply]
  split_ifs
  · exact JointCD.const _
  · exact hf I

theorem JointGCD.vertical {f : X→LocalForm} (hf : JointGCD f) (j : ℤ) :
    JointGCD (fun z => vertical j (f z)) := by
  intro I
  simp only [Novikov.PathCalculus.vertical,Gr.ins_apply]
  split_ifs
  · exact JointCD.const _
  · exact (hf _).zsmul _

theorem JointGCD.interior {f : X→LocalForm} (hf : JointGCD f) (S : Finset ℤ) :
    JointGCD (fun z v => Gr.interior S (f z v)) := by
  intro I
  simp only [Gr.interior_apply,Gr.sum_apply]
  exact JointCD.sum fun i _ => hf.vertical i I

theorem JointGCD.bar {f : X→LocalForm} (hf : JointGCD f) :
    JointGCD (fun z v => Gr.bar (f z v)) := fun I => (hf I).zsmul _

theorem JointGCD.d {f : X→LocalForm} (hf : JointGCD f) : JointGCD (fun z => Gr.d (f z)) := by
  intro I
  simp only [Gr.d_apply]
  exact JointCD.sum fun i _ => ((hf (I.erase i)).pd i).zsmul _

theorem JointGCD.moveCuts {f : X→LocalForm} (hf : JointGCD f) (S : Finset ℤ) (j : ℤ) :
    JointGCD (fun z v => f z (moveCuts S j v)) := fun I => (hf I).moveCuts S j

theorem JointGCD.motionPullback {f : X→LocalForm} (hf : JointGCD f) (S : Finset ℤ) (j : ℤ) :
    JointGCD (fun z => motionPullback S j (f z)) := by
  apply JointGCD.add
  · exact (hf.moveCuts S j).horizontal j
  · apply JointGCD.mul (JointGCD.fixed (Gr.GCD.const (Gr.dv j)))
    exact (((hf.moveCuts S j).interior (insert j S)).neg).horizontal j

theorem JointGCD.weightedPullback {f : X→LocalForm} (hf : JointGCD f) (S : Finset ℤ) (j : ℤ)
    (c : (ℤ→ℝ)→ℤ→ℝ) (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) :
    JointGCD (fun z => weightedPullback S j c (f z)) := by
  apply JointGCD.smul _ (hf.motionPullback S j)
  apply JointCD.fixed
  change Gr.CD ∞ (fun v => Real.exp (timeIntegral j (fun w => pulledConnectionCoeff S j c w j) v))
  exact Gr.CD.comp Real.contDiff_exp (cd_timeIntegral j (pulledConnectionCoeff_smooth S j c hc j))

theorem JointGCD.evalAtTime {f : X→LocalForm} (hf : JointGCD f) (j : ℤ) {u : X→ℝ}
    (hu : ContDiff ℝ ∞ u) : JointGCD (fun z => evalAtTime j (u z) (f z)) := fun I => (hf I).update j hu

variable {G : Type*} [Group G]

def JointChartSmooth (f : X→ChartFamily G) : Prop := ∀ n labels, JointGCD (fun z => f z n labels)

omit [Group G] in
theorem JointChartSmooth.fixed {f : ChartFamily G} (hf : chartSmooth f) : JointChartSmooth (fun (_ : X) => f) :=
  fun n labels => JointGCD.fixed (hf n labels)

theorem JointChartSmooth.D (C : ChartConnection G) {f : X→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => C.D (f z)) := by
  intro n labels
  exact (hf n labels).d.add ((JointGCD.fixed (Gr.GCD.oneForm (C.smooth n labels))).mul (hf n labels))

theorem JointChartSmooth.O (C : ChartConnection G) {f : X→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => C.O (f z)) := fun n labels =>
  (JointGCD.fixed ((Gr.GCD.oneForm (C.smooth n labels)).d (by simp))).mul (hf n labels)

omit [Group G] in
theorem JointChartSmooth.parity {f : X→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => parityOperator (f z)) := fun n labels => (hf n labels).bar

theorem JointChartSmooth.translation {f : X→ChartFamily G} (hf : JointChartSmooth f) (g : G) :
    JointChartSmooth (fun z => translationOperator g (f z)) := fun n _labels => hf n _

def applyRealInterval (C : ChartConnection G) (k : IntervalKind) (u : ℝ) (f : ChartFamily G) : ChartFamily G :=
  fun n labels =>
    let S := chartAxes n
    let j := (n:ℤ)
    let c := C.coeff (n+1) (Fin.snoc labels 1)
    let F := f (n+1) (Fin.snoc labels 1)
    evalAtTime j u (match k with
      | .K => weightedK S j c F
      | .H => weightedH S j c F
      | .Y => weightedY S j c F
      | .L => weightedL S j c F)

theorem applyRealInterval_eq (C : ChartConnection G) (k : IntervalKind) (s : Side) (u : ℝ≥0) (f : ChartFamily G) :
    applyRealInterval C k u f = applyTimed C (.interval k s u) f := by cases k <;> rfl

theorem JointChartSmooth.interval (C : ChartConnection G) {f : X→ChartFamily G} (hf : JointChartSmooth f)
    (k : IntervalKind) {u : X→ℝ} (hu : ContDiff ℝ ∞ u) :
    JointChartSmooth (fun z => applyRealInterval C k (u z) (f z)) := by
  intro n labels
  have hp := (hf (n+1) (Fin.snoc labels 1)).weightedPullback (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)) (C.smooth (n+1) (Fin.snoc labels 1))
  have hc : JointGCD (fun (_ : X) => curvatureIntegral n
      (pulledConnectionCoeff (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)))) :=
    JointGCD.fixed (curvatureIntegral_smooth _ _ (pulledConnectionCoeff_smooth _ _ _ (C.smooth (n+1) _)))
  cases k
  · exact (hp.vertical _).evalAtTime _ hu
  · exact ((hc.mul (hp.vertical _)).neg).evalAtTime _ hu
  · exact (hp.horizontal _).evalAtTime _ hu
  · exact (hc.mul (hp.horizontal _)).evalAtTime _ hu

inductive ParamOperator (X G : Type*) where
  | translation (g : G)
  | interval (k : IntervalKind) (s : Side) (u : X → ℝ)
  | differential (s : Side)
  | curvature (s : Side)

def ParamOperator.smooth : ParamOperator X G → Prop
  | .interval _ _ u => ContDiff ℝ ∞ u
  | _ => True

def ParamOperator.nonneg (z : X) : ParamOperator X G → Prop
  | .interval _ _ u => 0 ≤ u z
  | _ => True

def ParamOperator.specialize (z : X) : ParamOperator X G → ExpandedOperator G
  | .translation g => .translation g
  | .interval k s u => .letter (.interval k s (Real.toNNReal (u z)))
  | .curvature s => .letter (.curvature s)
  | .differential s => .letter (.differential s)

def applyParamFirst (C : ChartConnection G) (a : ParamOperator X G) (z : X) : ChartFamily G → ChartFamily G :=
  match a with
  | .translation g => translationOperator g
  | .interval k s u => if s = .x then applyRealInterval C k (u z) else if k = .H ∨ k = .L then parityOperator else id
  | .differential s => if s = .x then C.D else parityOperator
  | .curvature s => if s = .x then C.O else id

def applyParamSecond (C : ChartConnection G) (a : ParamOperator X G) (z : X) : ChartFamily G → ChartFamily G :=
  match a with
  | .translation g => translationOperator g⁻¹
  | .interval k s u => if s = .y then applyRealInterval C k (u z) else id
  | .differential s => if s = .y then C.D else id
  | .curvature s => if s = .y then C.O else id

theorem applyParamFirst_smooth (C : ChartConnection G) (a : ParamOperator X G) (ha : a.smooth)
    {f : X→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => applyParamFirst C a z (f z)) := by
  cases a with
  | translation g => exact hf.translation g
  | differential s => cases s; exact hf.D C; exact hf.parity
  | curvature s => cases s; exact hf.O C; exact hf
  | interval k s u =>
    cases s
    · exact hf.interval C k ha
    · cases k; exact hf.parity; exact hf; exact hf; exact hf.parity

theorem applyParamSecond_smooth (C : ChartConnection G) (a : ParamOperator X G) (ha : a.smooth)
    {f : X→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun z => applyParamSecond C a z (f z)) := by
  cases a with
  | translation g => exact hf.translation g⁻¹
  | differential s => cases s; exact hf; exact hf.D C
  | curvature s => cases s; exact hf; exact hf.O C
  | interval k s u => cases s; exact hf; exact hf.interval C k ha

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem applyParamFirst_eq (C : ChartConnection G) (a : ParamOperator X G) (z : X) (hz : a.nonneg z) (f : ChartFamily G) :
    applyParamFirst C a z f = applyFirst C (a.specialize z) f := by
  cases a with
  | translation g => simp only [applyParamFirst,ParamOperator.specialize,applyFirst]
  | differential s => cases s <;> simp [applyParamFirst,ParamOperator.specialize,applyFirst,TimedOperator.side,TimedOperator.odd,applyTimed]
  | curvature s => cases s <;> simp [applyParamFirst,ParamOperator.specialize,applyFirst,TimedOperator.side,TimedOperator.odd,applyTimed]
  | interval k s u =>
    change 0 ≤ u z at hz
    cases s
    · simp [applyParamFirst,ParamOperator.specialize,applyFirst,TimedOperator.side]
      rw [← applyRealInterval_eq C k .x (Real.toNNReal (u z)) f,Real.coe_toNNReal _ hz]
    · cases k <;> simp [applyParamFirst,ParamOperator.specialize,applyFirst,TimedOperator.side,TimedOperator.odd]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem applyParamSecond_eq (C : ChartConnection G) (a : ParamOperator X G) (z : X) (hz : a.nonneg z) (f : ChartFamily G) :
    applyParamSecond C a z f = applySecond C (a.specialize z) f := by
  cases a with
  | translation g => simp only [applyParamSecond,ParamOperator.specialize,applySecond]
  | differential s => cases s <;> simp [applyParamSecond,ParamOperator.specialize,applySecond,TimedOperator.side,applyTimed]
  | curvature s => cases s <;> simp [applyParamSecond,ParamOperator.specialize,applySecond,TimedOperator.side,applyTimed]
  | interval k s u =>
    change 0 ≤ u z at hz
    cases s
    · simp [applyParamSecond,ParamOperator.specialize,applySecond,TimedOperator.side]
    · simp [applyParamSecond,ParamOperator.specialize,applySecond,TimedOperator.side]
      rw [← applyRealInterval_eq C k .y (Real.toNNReal (u z)) f,Real.coe_toNNReal _ hz]

def evaluateParamFirst (C : ChartConnection G) (w : List (ParamOperator X G)) (z : X) (f : ChartFamily G) : ChartFamily G :=
  w.foldr (fun a F => applyParamFirst C a z F) f

def evaluateParamSecond (C : ChartConnection G) (w : List (ParamOperator X G)) (z : X) (f : ChartFamily G) : ChartFamily G :=
  w.foldl (fun F a => applyParamSecond C a z F) f

theorem evaluateParamFirst_smooth (C : ChartConnection G) (w : List (ParamOperator X G)) (hw : ∀ a ∈ w, a.smooth)
    {f : X→ChartFamily G} (hf : JointChartSmooth f) : JointChartSmooth (fun z => evaluateParamFirst C w z (f z)) := by
  induction w with
  | nil => exact hf
  | cons a w ih =>
    exact applyParamFirst_smooth C a (hw a (by simp)) (ih (fun b hb => hw b (by simp [hb])))

theorem evaluateParamSecond_smooth (C : ChartConnection G) (w : List (ParamOperator X G)) (hw : ∀ a ∈ w, a.smooth)
    {f : X→ChartFamily G} (hf : JointChartSmooth f) : JointChartSmooth (fun z => evaluateParamSecond C w z (f z)) := by
  induction w generalizing f with
  | nil => exact hf
  | cons a w ih =>
    exact ih (fun b hb => hw b (by simp [hb])) (applyParamSecond_smooth C a (hw a (by simp)) hf)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem evaluateParamFirst_eq (C : ChartConnection G) (w : List (ParamOperator X G)) (z : X)
    (hw : ∀ a ∈ w, a.nonneg z) (f : ChartFamily G) :
    evaluateParamFirst C w z f = evaluateFirst C (w.map (ParamOperator.specialize z)) f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change applyParamFirst C a z (evaluateParamFirst C w z f) =
      applyFirst C (a.specialize z) (evaluateFirst C (w.map (ParamOperator.specialize z)) f)
    rw [ih (fun b hb => hw b (by simp [hb])),applyParamFirst_eq C a z (hw a (by simp))]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem evaluateParamSecond_eq (C : ChartConnection G) (w : List (ParamOperator X G)) (z : X)
    (hw : ∀ a ∈ w, a.nonneg z) (f : ChartFamily G) :
    evaluateParamSecond C w z f = evaluateSecond C (w.map (ParamOperator.specialize z)) f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    change evaluateParamSecond C w z (applyParamSecond C a z f) =
      evaluateSecond C (w.map (ParamOperator.specialize z)) (applySecond C (a.specialize z) f)
    rw [ih (fun b hb => hw b (by simp [hb])),applyParamSecond_eq C a z (hw a (by simp))]

def expandParamAux (u : ℕ → X→ℝ) (g : ℕ→G) : OperatorWord → ℕ → ℕ → List (ParamOperator X G)
  | [], _, _ => []
  | a::w, i, j =>
    match a.kind with
    | .H => .interval .H a.side (u i) :: .translation (g j) :: expandParamAux u g w (i+1) (j+1)
    | .Y => .interval .Y a.side (u i) :: .translation (g j) :: expandParamAux u g w (i+1) (j+1)
    | .K => .interval .K a.side (u i) :: .translation (g j) :: expandParamAux u g w (i+1) (j+1)
    | .L => .interval .L a.side (u i) :: .translation (g j) :: expandParamAux u g w (i+1) (j+1)
    | .D => .differential a.side :: expandParamAux u g w i j
    | .O => .curvature a.side :: expandParamAux u g w i j

omit [Group G] in
theorem expandParamAux_smooth (u : ℕ→X→ℝ) (g : ℕ→G) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (w : OperatorWord) (i j : ℕ) : ∀ a ∈ expandParamAux u g w i j, a.smooth := by
  induction w generalizing i j with
  | nil => simp [expandParamAux]
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    cases k <;> intro a ha <;> simp only [expandParamAux,List.mem_cons] at ha
    all_goals
      rcases ha with rfl | ha
      · first | exact hu i | trivial
      · first
        | exact ih _ _ a ha
        | rcases ha with rfl | ha
          · trivial
          · exact ih _ _ a ha

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [Group G] in
theorem expandParamAux_nonneg (u : ℕ→X→ℝ) (g : ℕ→G) (z : X) (hu : ∀ i, 0 ≤ u i z)
    (w : OperatorWord) (i j : ℕ) : ∀ a ∈ expandParamAux u g w i j, a.nonneg z := by
  induction w generalizing i j with
  | nil => simp [expandParamAux]
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    cases k <;> intro a ha <;> simp only [expandParamAux,List.mem_cons] at ha
    all_goals
      rcases ha with rfl | ha
      · first | exact hu i | trivial
      · first
        | exact ih _ _ a ha
        | rcases ha with rfl | ha
          · trivial
          · exact ih _ _ a ha

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [Group G] in
theorem expandParamAux_specialize (u : ℕ→X→ℝ) (g : ℕ→G) (z : X) (w : OperatorWord) (i j : ℕ) :
    (expandParamAux u g w i j).map (ParamOperator.specialize z) =
    expandWordAux g (timeAssignmentAux (fun i => Real.toNNReal (u i z)) w i) j := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    cases k <;> simp [expandParamAux,ParamOperator.specialize,timeAssignmentAux,expandWordAux,ih]

def expandedParamWord {m : ℕ} (w : OperatorWord) (g : Fin (m+1)→G) :
    List (ParamOperator (IntegratedWords.Times m) G) :=
  .translation (g 0) :: expandParamAux (fun i u => if h : i < m then u ⟨i,h⟩ else 0)
    (fun j => if h : j < m+1 then g ⟨j,h⟩ else 1) w 0 1

theorem expandedParamWord_smooth {m : ℕ} (w : OperatorWord) (g : Fin (m+1)→G) :
    ∀ a ∈ expandedParamWord w g, a.smooth := by
  have h (i : ℕ) : ContDiff ℝ ∞ (fun u : IntegratedWords.Times m => if hi : i < m then u ⟨i,hi⟩ else 0) := by
    split_ifs
    · exact contDiff_apply ℝ (fun _ : Fin m => ℝ) _
    · exact contDiff_const
  simpa [expandedParamWord,ParamOperator.smooth] using
    expandParamAux_smooth (fun i (u : IntegratedWords.Times m) => if hi : i < m then u ⟨i,hi⟩ else 0)
      (fun j => if hj : j < m+1 then g ⟨j,hj⟩ else 1) h w 0 1

theorem expandedParamWord_nonneg {m : ℕ} (w : OperatorWord) (g : Fin (m+1)→G)
    (u : IntegratedWords.Times m) (hu : u ∈ IntegratedWords.orthant m) :
    ∀ a ∈ expandedParamWord w g, a.nonneg u := by
  have h (i : ℕ) : 0 ≤ (if hi : i < m then u ⟨i,hi⟩ else 0) := by split_ifs; exact hu _; exact le_rfl
  simpa [expandedParamWord,ParamOperator.nonneg] using
    expandParamAux_nonneg (fun i (u : IntegratedWords.Times m) => if hi : i < m then u ⟨i,hi⟩ else 0)
      (fun j => if hj : j < m+1 then g ⟨j,hj⟩ else 1) u h w 0 1

theorem expandedParamWord_specialize {m : ℕ} (w : OperatorWord) (g : Fin (m+1)→G) (u : IntegratedWords.Times m) :
    (expandedParamWord w g).map (ParamOperator.specialize u) = expandWord (timeAssignment w u) g := by
  simp only [expandedParamWord,List.map_cons,ParamOperator.specialize,expandWord,timeAssignment,expandParamAux_specialize]
  congr 3
  funext i
  split_ifs <;> simp

theorem evaluateTerm_continuousOn {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWords.IntegratedWord m) (g : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) :
    ContinuousOn (fun u : IntegratedWords.Times m => evaluateTerm C α p q u g x y h) (IntegratedWords.orthant m) := by
  let w := expandedParamWord q.word g
  have hx := evaluateParamFirst_smooth C w (expandedParamWord_smooth q.word g) (JointChartSmooth.fixed x.form.smooth)
  have hy := evaluateParamSecond_smooth C w (expandedParamWord_smooth q.word g) (JointChartSmooth.fixed y.form.smooth)
  have hx' : ContDiff ℝ ∞ (fun u => x.evaluate (evaluateParamFirst C w u x.form.charts)) :=
    (hx x.n x.labels x.monomial).parameter (cutCoordinates x.v)
  have hy' : ContDiff ℝ ∞ (fun u => y.evaluate (evaluateParamSecond C w u y.form.charts)) :=
    (hy y.n y.labels y.monomial).parameter (cutCoordinates y.v)
  have hcont : Continuous (fun u : IntegratedWords.Times m => ((x.evaluate (evaluateParamFirst C w u x.form.charts) *
      y.evaluate (evaluateParamSecond C w u y.form.charts) : ℝ) : ℂ) • coefficientAt α p (List.ofFn g) h) :=
    (Complex.continuous_ofReal.comp (hx'.mul hy').continuous).smul continuous_const
  refine hcont.continuousOn.congr ?_
  intro u hu
  have hw := expandedParamWord_nonneg q.word g u hu
  unfold evaluateTerm
  dsimp only
  rw [evaluateParamFirst_eq C w u hw,evaluateParamSecond_eq C w u hw,expandedParamWord_specialize]

end Novikov.PathCalculus
