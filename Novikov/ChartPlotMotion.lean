module

public import Novikov.ChartPlotCalculus
public import Novikov.AffineChartPullback
public import Novikov.PathLinear

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function Set MeasureTheory
open scoped ContDiff NNReal Topology BigOperators

variable {G : Type*} [Group G]

def oldCutsLinear (n : ℕ) : (Fin (n+1)→ℝ) →L[ℝ] (Fin n→ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

def ChartPlot.motionCuts {r : ℕ} (p : ChartPlot G r) (z : Fin (r+1)→ℝ) : Fin (p.cuts+1)→ℝ :=
  Fin.snoc (fun i => p.cutMap (oldCutsLinear r z) i - z (Fin.last r)) (-z (Fin.last r))

def ChartPlot.motion {r : ℕ} (p : ChartPlot G r) : ChartPlot G (r+1) where
  cuts := p.cuts+1
  labels := Fin.snoc p.labels 1
  cutMap := p.motionCuts
  smooth := contDiff_pi.mpr (fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [ChartPlot.motionCuts,Fin.snoc_last]
      exact (contDiff_apply ℝ (fun _ : Fin (r+1) => ℝ) _).neg
    · simp only [ChartPlot.motionCuts,Fin.snoc_castSucc]
      exact ((contDiff_apply ℝ (fun _ : Fin p.cuts => ℝ) j).comp
        (p.smooth.comp (oldCutsLinear r).contDiff)).sub (contDiff_apply ℝ (fun _ : Fin (r+1) => ℝ) _))

theorem ChartPlot.motion_cutMap {r : ℕ} (p : ChartPlot G r) (z : Fin r→ℝ) (u : ℝ≥0) :
    p.motion.cutMap (Fin.snoc z (u:ℝ)) = appendCuts (p.cutMap z) u := by
  have h : oldCutsLinear r (Fin.snoc z (u:ℝ)) = z := by funext i; simp [oldCutsLinear]
  simp [ChartPlot.motion,ChartPlot.motionCuts,h,appendCuts]

omit [Group G] in
theorem ChartPlot.motion_hasFDerivAt {r : ℕ} (p : ChartPlot G r) (z : Fin r→ℝ) (t : ℝ) :
    HasFDerivAt p.motionCuts
      (ContinuousLinearMap.pi (Fin.lastCases (-ContinuousLinearMap.proj (Fin.last r)) fun i =>
        (ContinuousLinearMap.proj i).comp ((fderiv ℝ p.cutMap z).comp (oldCutsLinear r)) -
          ContinuousLinearMap.proj (Fin.last r))) (Fin.snoc z t) := by
  apply hasFDerivAt_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [ChartPlot.motionCuts] using
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+1) => ℝ) (Fin.last r)).hasFDerivAt.fun_neg
  · have hBase : oldCutsLinear r (Fin.snoc z t) = z := by funext i; simp [oldCutsLinear]
    have hp : HasFDerivAt p.cutMap (fderiv ℝ p.cutMap z) (oldCutsLinear r (Fin.snoc z t)) := by
      rw [hBase]
      exact (p.smooth.differentiable (by simp) z).hasFDerivAt
    have hd := hp.comp (Fin.snoc z t) ((oldCutsLinear r).hasFDerivAt)
    have h := ((ContinuousLinearMap.proj j).hasFDerivAt.comp (Fin.snoc z t) hd).fun_sub
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+1) => ℝ) (Fin.last r)).hasFDerivAt
    simpa [ChartPlot.motionCuts,Function.comp_apply] using h

theorem ChartPlot.motion_fderiv_horizontal {r : ℕ} (p : ChartPlot G r) (z w : Fin r→ℝ) (t : ℝ) :
    fderiv ℝ p.motion.cutMap (Fin.snoc z t) (Fin.snoc w 0) =
      appendZeroLinear p.cuts (fderiv ℝ p.cutMap z w) := by
  change fderiv ℝ p.motionCuts (Fin.snoc z t) _ = _
  rw [(p.motion_hasFDerivAt z t).fderiv,appendZeroLinear_apply]
  have h : oldCutsLinear r (Fin.snoc w 0) = w := by funext j; simp [oldCutsLinear]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [h]

theorem ChartPlot.motion_fderiv_vertical {r : ℕ} (p : ChartPlot G r) (z : Fin r→ℝ) (t : ℝ) :
    fderiv ℝ p.motion.cutMap (Fin.snoc z t) (Fin.snoc (fun _ => 0) 1) = fun _ => -1 := by
  change fderiv ℝ p.motionCuts (Fin.snoc z t) _ = _
  rw [(p.motion_hasFDerivAt z t).fderiv]
  have h : oldCutsLinear r (Fin.snoc (fun _ => 0) 1) = 0 := by funext j; simp [oldCutsLinear]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [h]

theorem ChartPlot.motion_horizontal {r k : ℕ} (p : ChartPlot G r) (f : ChartFamily G)
    (z : Fin r → ℝ) (hz : p.validAt z) (u : ℝ≥0) (v : Fin k→Fin r→ℝ) :
    p.motion.pullbackValue f (Fin.snoc z (u:ℝ)) (fun i => Fin.snoc (v i) 0) =
      evaluateDifferentialForm
        (motionHorizontal (chartAxes p.cuts) (p.cuts:ℤ) (f (p.cuts+1) (Fin.snoc p.labels 1))
          (relativeCoordinates (p.cutMap z) u))
        (fun i => fderiv ℝ p.cutMap z (v i)) := by
  simp only [ChartPlot.pullbackValue,ChartPlot.motion_cutMap,ChartPlot.motion_fderiv_horizontal,
    motionHorizontal,horizontal,Function.comp_apply,relative_moveCuts _ hz]
  let F := f (p.cuts+1) (Fin.snoc p.labels 1) (cutCoordinates (appendCuts (p.cutMap z) u))
  let v' := fun i => fderiv ℝ p.cutMap z (v i)
  change evaluateDifferentialForm F (fun i => appendZeroLinear p.cuts (v' i)) =
    evaluateDifferentialForm (Gr.omitAxis (p.cuts:ℤ) F) v'
  rw [← chartAlternatingForm_apply F,← chartAlternatingForm_apply (Gr.omitAxis (p.cuts:ℤ) F),
    chartAlternatingForm_omit_new_axis,chartAlternatingForm_horizontal (n:=p.cuts)]
  rfl

theorem ChartPlot.motion_vertical {r k : ℕ} (p : ChartPlot G r) (f : ChartFamily G)
    (z : Fin r → ℝ) (hz : p.validAt z) (u : ℝ≥0) (v : Fin k→Fin r→ℝ) :
    p.motion.pullbackValue f (Fin.snoc z (u:ℝ))
        (Fin.cons (Fin.snoc (fun _ => 0) 1) (fun i => Fin.snoc (v i) 0)) =
      evaluateDifferentialForm
        (motionVertical (chartAxes p.cuts) (p.cuts:ℤ) (f (p.cuts+1) (Fin.snoc p.labels 1))
          (relativeCoordinates (p.cutMap z) u))
        (fun i => fderiv ℝ p.cutMap z (v i)) := by
  simp only [ChartPlot.pullbackValue,ChartPlot.motion_cutMap,motionVertical,horizontal,
    relative_moveCuts _ hz]
  let F := f (p.cuts+1) (Fin.snoc p.labels 1) (cutCoordinates (appendCuts (p.cutMap z) u))
  change evaluateDifferentialForm F _ =
    evaluateDifferentialForm (Gr.omitAxis (p.cuts:ℤ) (-Gr.interior (insert (p.cuts:ℤ) (chartAxes p.cuts)) F)) _
  rw [← chartAlternatingForm_apply F,← chartAlternatingForm_apply (Gr.omitAxis _ _),
    chartAlternatingForm_omit_new_axis,chartAlternatingForm_horizontal (n:=p.cuts),
    show insert (p.cuts:ℤ) (chartAxes p.cuts) = chartAxes (p.cuts+1) by
      ext i; simp only [chartAxes,Finset.mem_insert,Finset.mem_Ico]; omega,
    ← neg_one_smul ℝ,chartAlternatingForm_smul,chartAlternatingForm_interior]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← map_smul,ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero,p.motion_fderiv_vertical]
    change (fun _ : Fin (p.cuts+1) => (-1:ℝ)) = (-1:ℝ) • (fun _ => (1:ℝ))
    funext i
    rw [Pi.smul_apply,smul_eq_mul,mul_one]
  · simpa using p.motion_fderiv_horizontal z (v j) (u:ℝ)

theorem ChartPlot.motion_pullback_continuous {r k : ℕ} (p : ChartPlot G r)
    {f : ChartFamily G} (hf : chartSmooth f) (z : Fin r→ℝ) (v : Fin k→Fin (r+1)→ℝ) :
    Continuous (fun u : ℝ≥0 => p.motion.pullbackValue f (Fin.snoc z (u:ℝ)) v) := by
  have h (i : Fin k) : Continuous (fun u : ℝ≥0 => fderiv ℝ p.motion.cutMap (Fin.snoc z (u:ℝ)) (v i)) := by
    change Continuous (fun u : ℝ≥0 => fderiv ℝ p.motionCuts (Fin.snoc z (u:ℝ)) (v i))
    simp_rw [(p.motion_hasFDerivAt z _).fderiv]
    exact continuous_const
  have hcuts : Continuous (fun u : ℝ≥0 => appendCuts (p.cutMap z) u) := by
    refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
    · simp only [appendCuts,Fin.snoc_last]
      exact NNReal.continuous_coe.neg
    · simp only [appendCuts,Fin.snoc_castSucc]
      exact continuous_const.sub NNReal.continuous_coe
  simp only [ChartPlot.pullbackValue,ChartPlot.motion_cutMap,← chartAlternatingForm_apply]
  have hA := (chartAlternatingForm_smooth (n:=p.cuts+1) (k:=k) (hf (p.cuts+1) (Fin.snoc p.labels 1))).continuous.comp hcuts
  exact continuous_eval.comp (hA.prodMk (continuous_pi h))

theorem ChartPlot.motion_compatible_values {r k : ℕ} {a b : ℝ} {f : ChartFamily G}
    (hf : chartCompatibleOn a b f) (hfs : chartSmooth f)
    (p q : ChartPlot G r) (U : Set (Fin r→ℝ)) (hU : IsOpen U)
    (hv : ∀ w ∈ U, p.validAt w ∧ q.validAt w)
    (he : ∀ w ∈ U, ∀ (hp : p.validAt w) (hq : q.validAt w) (t : UnitTime), a ≤ (t:ℝ) →
      (p.valueAt w hp).value t = (q.valueAt w hq).value t)
    (z : Fin r→ℝ) (hz : z∈U) (u : ℝ≥0) (vectors : Fin k→Fin (r+1)→ℝ) :
    p.motion.pullbackValue f (Fin.snoc z (u:ℝ)) vectors =
      q.motion.pullbackValue f (Fin.snoc z (u:ℝ)) vectors := by
  let S := {w : Fin (r+1)→ℝ | oldCutsLinear r w ∈ U ∧ 0 < w (Fin.last r)}
  have hS : IsOpen S := (hU.preimage (oldCutsLinear r).continuous).inter (isOpen_lt continuous_const (continuous_apply _))
  have hbase (w : Fin (r+1)→ℝ) : Fin.snoc (oldCutsLinear r w) (w (Fin.last r)) = w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [oldCutsLinear]
  have hcut (p : ChartPlot G r) (w : Fin (r+1)→ℝ) (hw : w∈S) :
      p.motion.cutMap w = appendCuts (p.cutMap (oldCutsLinear r w)) ⟨w (Fin.last r),hw.2.le⟩ := by
    nth_rw 1 [← hbase w]
    exact p.motion_cutMap (oldCutsLinear r w) ⟨w (Fin.last r),hw.2.le⟩
  have hvalid (w : Fin (r+1)→ℝ) (hw : w∈S) : p.motion.validAt w ∧ q.motion.validAt w := by
    change validCutCoordinates (p.motion.cutMap w) ∧ validCutCoordinates (q.motion.cutMap w)
    rw [hcut p w hw,hcut q w hw]
    exact ⟨appendCuts_valid _ (hv _ hw.1).1 _,appendCuts_valid _ (hv _ hw.1).2 _⟩
  have hagree (w : Fin (r+1)→ℝ) (hw : w∈S) (hp : p.motion.validAt w) (hq : q.motion.validAt w)
      (t : UnitTime) (hat : a ≤ (t:ℝ)) (_hbt : (t:ℝ)<b) :
      (p.motion.valueAt w hp).value t = (q.motion.valueAt w hq).value t := by
    let s : ℝ≥0 := ⟨w (Fin.last r),hw.2.le⟩
    let v := oldCutsLinear r w
    have eq (c : ChartPlot G r) (hc : c.validAt v) (hd : c.motion.validAt w) :
        c.motion.valueAt w hd = (c.valueAt v hc).append 1 s := by
      unfold ChartPlot.valueAt
      rw [← Chart.append_path]
      apply congrArg Chart.path
      exact chart_eq_of_coordinates rfl (hcut c w hw)
    rw [eq p (hv _ hw.1).1 hp,eq q (hv _ hw.1).2 hq]
    simp only [Path.append]
    split_ifs with ht
    · exact he _ hw.1 (hv _ hw.1).1 (hv _ hw.1).2
        ⟨(t:ℝ)+s,t.property.1.trans (le_add_of_nonneg_right s.property),ht⟩ (by linarith [s.property])
    · rfl
  let F (s : ℝ≥0) := p.motion.pullbackValue f (Fin.snoc z (s:ℝ)) vectors
  let H (s : ℝ≥0) := q.motion.pullbackValue f (Fin.snoc z (s:ℝ)) vectors
  have hEq : Ioi (0:ℝ≥0) ⊆ {s | F s = H s} := by
    intro s hs
    have hm : (Fin.snoc z (s:ℝ)) ∈ S := by
      refine ⟨?_,?_⟩
      · have h : oldCutsLinear r (Fin.snoc z (s:ℝ)) = z := by funext i; simp [oldCutsLinear]
        rwa [h]
      · rw [Fin.snoc_last]
        exact_mod_cast (show (0:ℝ≥0) < s from hs)
    exact hf (r+1) p.motion q.motion S hS hvalid hagree _ hm k vectors
  exact closure_minimal hEq
    (isClosed_eq (p.motion_pullback_continuous hfs z vectors) (q.motion_pullback_continuous hfs z vectors))
    (by rw [closure_Ioi]; exact u.property)

theorem evaluateDifferentialForm_zeroDegree {n : ℕ} (f : Gr ℝ) (v : Fin 0→Fin n→ℝ) :
    evaluateDifferentialForm f v = f ∅ := by
  unfold evaluateDifferentialForm
  rw [Finset.sum_eq_single ∅]
  · rw [dite_eq_left (Finset.card_empty : (∅ : Finset ℤ).card = 0)]
    change f ∅ * Matrix.det (Matrix.of fun i j : Fin 0 =>
      cutCoordinates (v j) ((∅ : Finset ℤ).orderEmbOfFin Finset.card_empty i)) = f ∅
    rw [Matrix.det_fin_zero,mul_one]
  · intro I _ hI
    exact dite_eq_right (fun he => hI (Finset.card_eq_zero.mp he))
  · simp

theorem evaluateDifferentialForm_smul {n k : ℕ} (a : ℝ) (f : Gr ℝ) (v : Fin k→Fin n→ℝ) :
    evaluateDifferentialForm (a • f) v = a * evaluateDifferentialForm f v := by
  simp only [← chartAlternatingForm_apply,chartAlternatingForm_smul,ContinuousAlternatingMap.smul_apply,smul_eq_mul]

theorem evaluateDifferentialForm_neg {n k : ℕ} (f : Gr ℝ) (v : Fin k→Fin n→ℝ) :
    evaluateDifferentialForm (-f) v = -evaluateDifferentialForm f v := by
  rw [← neg_one_smul ℝ f,evaluateDifferentialForm_smul,neg_one_mul]

theorem evaluateDifferentialForm_integral {n k : ℕ} (F : ℝ→Gr ℝ) (u : ℝ)
    (hF : ∀ I, IntervalIntegrable (fun s => F s I) volume 0 u) (v : Fin k→Fin n→ℝ) :
    evaluateDifferentialForm (integralCoefficients u F) v =
      ∫ s in (0:ℝ)..u, evaluateDifferentialForm (F s) v := by
  unfold evaluateDifferentialForm
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI : I.card = k
    · simp only [dite_eq_left hI,integralCoefficients_apply,intervalIntegral.integral_mul_const]
    · simp [hI]
  · intro I _
    by_cases hI : I.card = k
    · simp only [dite_eq_left hI]
      exact (hF I).mul_const _
    · simp [hI]

def connectionTransport (C : ChartConnection G) (n : ℕ) (labels : Fin (n+1)→G)
    (v : Fin n→ℝ) (u : ℝ≥0) : ℝ :=
  transportWeight n (pulledConnectionCoeff (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)))
    (relativeCoordinates v u)

theorem ChartPlot.connectionTransport_agrees {r : ℕ} {a b : ℝ} (C : ChartConnection G)
    (hC : chartCompatibleOn a b C.form) (p q : ChartPlot G r) (U : Set (Fin r→ℝ)) (hU : IsOpen U)
    (hv : ∀ w ∈ U, p.validAt w ∧ q.validAt w)
    (he : ∀ w ∈ U, ∀ (hp : p.validAt w) (hq : q.validAt w) (t : UnitTime), a ≤ (t:ℝ) →
      (p.valueAt w hp).value t = (q.valueAt w hq).value t)
    (z : Fin r→ℝ) (hz : z∈U) (u : ℝ≥0) :
    connectionTransport C p.cuts p.labels (p.cutMap z) u =
      connectionTransport C q.cuts q.labels (q.cutMap z) u := by
  simp only [connectionTransport,transportWeight,logarithmicTransport,timeIntegral,relativeCoordinates,
    Function.update_self,Function.update_idem]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht₀ : 0 ≤ t := by
    rcases Set.mem_uIcc.mp ht with h|h
    · exact h.1
    · exact u.property.trans h.1
  let s : ℝ≥0 := ⟨t,ht₀⟩
  have h := ChartPlot.motion_compatible_values hC (fun n labels => Gr.GCD.oneForm (C.smooth n labels))
    p q U hU hv he z hz s (Fin.cons (Fin.snoc (fun _ => 0) 1) (fun (_ : Fin 0) => Fin.snoc (fun _ => 0) 0))
  rw [p.motion_vertical C.form z (hv z hz).1,q.motion_vertical C.form z (hv z hz).2,
    evaluateDifferentialForm_zeroDegree,evaluateDifferentialForm_zeroDegree] at h
  have hV (n : ℕ) (labels : Fin (n+1)→G) (w : ℤ→ℝ) :
      motionVertical (chartAxes n) (n:ℤ) (C.form (n+1) (Fin.snoc labels 1)) w ∅ =
        pulledConnectionCoeff (chartAxes n) (n:ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) w n := by
    rw [← vertical_motionPullback]
    change Gr.ins (n:ℤ) (motionPullback (chartAxes n) (n:ℤ)
      (fun w => Gr.oneForm (C.coeff (n+1) (Fin.snoc labels 1) w)) w) ∅ = _
    rw [motion_pullback_oneForm,Gr.ins_apply]
    simp [Finset.filter_singleton]
  rw [hV,hV] at h
  exact h

def connectionIntegral (C : ChartConnection G) (u : ℝ≥0) : ChartFamily G :=
  fun n labels => evalAtTime (n:ℤ) (u:ℝ)
    (curvatureIntegral (n:ℤ) (pulledConnectionCoeff (chartAxes n) (n:ℤ) (C.coeff (n+1) (Fin.snoc labels 1))))

theorem chartCompatibleOn_connectionIntegral {a b : ℝ} (C : ChartConnection G)
    (hC : chartCompatibleOn a b C.form) (u : ℝ≥0) :
    chartCompatibleOn a 0 (connectionIntegral C u) := by
  intro r p q U hU hv he z hz k vectors
  let Ω : ChartFamily G := fun n labels => Gr.d (C.form n labels)
  have hs : chartSmooth C.form := fun n l => Gr.GCD.oneForm (C.smooth n l)
  have hΩ : chartCompatibleOn a b Ω := chartCompatibleOn_exteriorDerivative hC hs
  have he' w hw hp hq (t : UnitTime) ht := he w hw hp hq t ht t.property.2
  unfold ChartPlot.pullbackValue connectionIntegral evalAtTime
  change evaluateDifferentialForm (curvatureIntegral _ _ (relativeCoordinates (p.cutMap z) u)) _ =
    evaluateDifferentialForm (curvatureIntegral _ _ (relativeCoordinates (q.cutMap z) u)) _
  rw [curvatureIntegral_eq_relative C,curvatureIntegral_eq_relative C,
    evaluateDifferentialForm_integral _ _ (curvatureRelative_integrable C _ _ _),
    evaluateDifferentialForm_integral _ _ (curvatureRelative_integrable C _ _ _)]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht₀ : 0 ≤ t := by
    rcases Set.mem_uIcc.mp ht with h|h
    · exact h.1
    · exact u.property.trans h.1
  let s : ℝ≥0 := ⟨t,ht₀⟩
  have h := ChartPlot.motion_compatible_values hΩ (fun n l => (hs n l).d (by simp)) p q U hU hv he' z hz s
    (Fin.cons (Fin.snoc (fun _ => 0) 1) (fun i => Fin.snoc (vectors i) 0))
  rwa [p.motion_vertical Ω z (hv z hz).1,q.motion_vertical Ω z (hv z hz).2] at h

theorem chartCompatibleOn_weightedK {a b : ℝ} (C : ChartConnection G)
    {f : ChartFamily G} (hC : chartCompatibleOn a b C.form) (hf : chartCompatibleOn a 0 f)
    (hs : chartSmooth f) (u : ℝ≥0) : chartCompatibleOn a 0 (C.K u f) := by
  intro r p q U hU hv he z hz k vectors
  have he' w hw hp hq (t : UnitTime) ht := he w hw hp hq t ht t.property.2
  have hF := ChartPlot.motion_compatible_values hf hs p q U hU hv he' z hz u (fun i => Fin.snoc (vectors i) 0)
  rw [p.motion_horizontal f z (hv z hz).1,q.motion_horizontal f z (hv z hz).2] at hF
  have hT := ChartPlot.connectionTransport_agrees C hC p q U hU hv he' z hz u
  have hK (p : ChartPlot G r) :
      C.K u f p.cuts p.labels (cutCoordinates (p.cutMap z)) =
        connectionTransport C p.cuts p.labels (p.cutMap z) u •
        motionHorizontal (chartAxes p.cuts) p.cuts (f (p.cuts+1) (Fin.snoc p.labels 1))
          (relativeCoordinates (p.cutMap z) u) := by
    unfold ChartConnection.K evalAtTime weightedK weightedPullback connectionTransport relativeCoordinates
    rw [← horizontal_motionPullback]
    ext I
    by_cases hi : (p.cuts:ℤ)∈I <;> simp [horizontal,Gr.omitAxis_apply,hi]
  unfold ChartPlot.pullbackValue
  rw [hK,hK,evaluateDifferentialForm_smul,evaluateDifferentialForm_smul,hT,hF]

theorem chartCompatibleOn_weightedH {a b : ℝ} (C : ChartConnection G)
    {f : ChartFamily G} (hC : chartCompatibleOn a b C.form) (hf : chartCompatibleOn a 0 f)
    (hs : chartSmooth f) (u : ℝ≥0) : chartCompatibleOn a 0 (C.H u f) := by
  intro r p q U hU hv he z hz k vectors
  have he' w hw hp hq (t : UnitTime) ht := he w hw hp hq t ht t.property.2
  have hF := ChartPlot.motion_compatible_values hf hs p q U hU hv he' z hz u
    (Fin.cons (Fin.snoc (fun _ => 0) 1) (fun i => Fin.snoc (vectors i) 0))
  rw [p.motion_vertical f z (hv z hz).1,q.motion_vertical f z (hv z hz).2] at hF
  have hT := ChartPlot.connectionTransport_agrees C hC p q U hU hv he' z hz u
  have hH (p : ChartPlot G r) :
      C.H u f p.cuts p.labels (cutCoordinates (p.cutMap z)) =
        connectionTransport C p.cuts p.labels (p.cutMap z) u •
        motionVertical (chartAxes p.cuts) p.cuts (f (p.cuts+1) (Fin.snoc p.labels 1))
          (relativeCoordinates (p.cutMap z) u) := by
    unfold ChartConnection.H evalAtTime weightedH weightedPullback connectionTransport relativeCoordinates
    rw [← vertical_motionPullback]
    ext I
    by_cases hi : (p.cuts:ℤ)∈I <;> simp [vertical,Gr.ins_apply,hi]
    ring
  unfold ChartPlot.pullbackValue
  rw [hH,hH,evaluateDifferentialForm_smul,evaluateDifferentialForm_smul,hT,hF]

theorem chartCompatibleOn_weightedL {a b : ℝ} (C : ChartConnection G)
    {f : ChartFamily G} (hC : chartCompatibleOn a b C.form) (hf : chartCompatibleOn a 0 f)
    (hs : chartSmooth f) (u : ℝ≥0) : chartCompatibleOn a 0 (C.L u f) :=
  chartCompatibleOn_mul_oneForm (chartCompatibleOn_connectionIntegral C hC u)
    (chartCompatibleOn_weightedK C hC hf hs u)

theorem chartCompatibleOn_weightedY {a b : ℝ} (C : ChartConnection G)
    {f : ChartFamily G} (hC : chartCompatibleOn a b C.form) (hf : chartCompatibleOn a 0 f)
    (hs : chartSmooth f) (u : ℝ≥0) : chartCompatibleOn a 0 (C.Y u f) := by
  have h := chartCompatibleOn_mul_oneForm (chartCompatibleOn_connectionIntegral C hC u)
    (chartCompatibleOn_weightedH C hC hf hs u)
  intro r p q U hU hv he z hz k vectors
  have he' := h r p q U hU hv he z hz k vectors
  unfold ChartPlot.pullbackValue ChartConnection.Y evalAtTime weightedY
  simp only [evaluateDifferentialForm_neg]
  exact congrArg Neg.neg he'

end Novikov.PathCalculus
