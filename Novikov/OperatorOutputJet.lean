module

public import Novikov.OperatorDomination
public import Novikov.PathGeneralDerivativeBound
public import Novikov.RowDifferential
public import Novikov.ChartDuplicate
public import Novikov.OperatorAlgebra
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory Set Bost Filter Function
open scoped Classical ContDiff Topology

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] {α : IsometricAction ℂ G A}
  {a : RawSeries} (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : CrossedProduct α)
  (x y : ChartTestValue G) (h : G)

def WordPoint.output (f : TestForm G) (z : WordPoint G a) : ChartFamily G :=
  evaluateFirst (R.connection τ) (expandWord (timeAssignment z.1.term.word z.2) z.1.2.2) f.charts

theorem WordPoint.output_smooth (f : TestForm G) (z : WordPoint G a) : chartSmooth (z.output R τ f) := by
  unfold output
  rw [← smoothFirstWord_eval _ _ (⟨f.charts,f.smooth⟩ : SmoothChart G)]
  exact (smoothFirstWord _ _ _).property

def WordPoint.factor (z : WordPoint G a) : A :=
  ((z.1.term.multiplier z.2 : ℝ) : ℂ) •
   ((y.evaluate (evaluateSecond (R.connection τ)
     (expandWord (timeAssignment z.1.term.word z.2) z.1.2.2) y.form.charts) : ℝ) : ℂ) •
     coefficientAt α p (List.ofFn z.1.2.2) h

def outputJet (q : List ℤ) (v : Fin x.n → ℝ) (z : WordPoint G a) : A :=
  (localDerivs q ((z.output R τ x.form) x.n x.labels) (cutCoordinates v) x.monomial) •
    z.factor R τ p y h

def ChartTestValue.atCuts (v : Fin x.n → ℝ) (hv : validCutCoordinates v) : ChartTestValue G :=
  {x with v := v, valid := hv}

theorem outputJet_eq (q : List ℤ) (v : Fin x.n→ℝ) (hv : validCutCoordinates v) (z : WordPoint G a) :
    outputJet R τ p x y h q v z =
      ((z.1.term.multiplier z.2:ℝ):ℂ) • evaluateDerivativeTerm (R.connection τ) α p z.1.term z.2
        z.1.2.2 (x.atCuts v hv) y q [] h := by
  unfold outputJet WordPoint.output WordPoint.factor evaluateDerivativeTerm evaluatedDerivativeScalar
  dsimp only [ChartTestValue.atCuts,localDerivs,ChartTestValue.evaluate]
  rw [← Complex.coe_smul,Complex.ofReal_mul,mul_smul,smul_comm]

theorem outputJet_empty (z : WordPoint G a) :
    outputJet R τ p x y h [] x.v z =
      ((z.1.term.multiplier z.2:ℝ):ℂ) • evaluateTerm (R.connection τ) α p z.1.term z.2 z.1.2.2 x y h :=
  outputJet_eq R τ p x y h [] x.v x.valid z

theorem outputJet_measurable [Countable G] (ha : IsAdmissible a)
    (q : List ℤ) (v : Fin x.n→ℝ) (hv : validCutCoordinates v) :
    AEStronglyMeasurable (outputJet R τ p x y h q v) (wordMeasure G a) := by
  obtain ⟨_,_,_,_,_,_,hw⟩ := ha
  apply aestronglyMeasurable_wordMeasure_iff.mpr
  intro i
  have hm := (hw _ _ i.term_mem).2.1.continuousOn
  have hs := evaluatedDerivativeScalar_continuousOn (R.connection τ) i.term i.2.2 (x.atCuts v hv) y q []
  have hc := (Complex.continuous_ofReal.comp_continuousOn hm).smul
    ((Complex.continuous_ofReal.comp_continuousOn hs).smul
       (continuousOn_const (c:=coefficientAt α p (List.ofFn i.2.2) h)))
  exact (hc.congr fun u _ => outputJet_eq R τ p x y h q v hv ⟨i,u⟩).aestronglyMeasurable (orthant_measurable _)

theorem outputJet_domination [Countable G] (ha : IsAdmissible a)
    (q : List ℤ) (hq : ∀ i∈q, i∈chartAxes x.n) :
    ∃ B : WordPoint G a→ℝ, Integrable B (wordMeasure G a) ∧
    ∀ᵐ z ∂wordMeasure G a, ∀ v, validCutCoordinates v → ‖outputJet R τ p x y h q v z‖ ≤ B z := by
  obtain ⟨T,b,K,hT,hK,hc,hw⟩ := ha
  obtain ⟨L,hL,hb⟩ := regular_general_fixedDerivative_uniform R x.form y.form T hT b q.length
  let d := x.n+y.n
  let c := 13*(b+q.length)+4
  refine ⟨fixedWordBound p T (K 0) L d c,fixedWordBound_integrable p hT (hK 0) hL d c (fun m => hc m 0),?_⟩
  apply ae_wordMeasure_iff.mpr
  intro i
  filter_upwards [ae_restrict_mem (orthant_measurable i.1)] with u hu
  intro v hv
  rw [outputJet_eq R τ p x y h q v hv]
  obtain ⟨hs,_,ht,hk⟩ := hw _ _ i.term_mem
  by_cases he : totalTime u ≤ T
  · have h₁ : |i.term.multiplier u| ≤ K 0^(i.1+1) := hk [] _ hu
    have h₂ := hb (x.atCuts v hv) y q [] rfl rfl le_rfl hq (by simp) τ _ i.term hs u ⟨hu,he⟩ i.2.2
    have h₃ := coefficientAt_bound α p i.2.2 h
    simp only [evaluateDerivativeTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    unfold fixedWordBound
    rw [indicator_of_mem (show u ∈ timeSimplex i.1 T from ⟨hu,he⟩)]
    unfold fixedWordMass
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (pow_nonneg (hK _) _)) h₃
      (norm_nonneg _) (mul_nonneg (pow_nonneg (hK _) _) ((abs_nonneg _).trans h₂))
  · simp only [ht _ hu (lt_of_not_ge he),Complex.ofReal_zero,zero_smul,norm_zero]
    exact fixedWordBound_nonneg p (hK 0) hL _

theorem outputJet_integrable [Countable G] (ha : IsAdmissible a)
    (q : List ℤ) (hq : ∀ i∈q, i∈chartAxes x.n) (v : Fin x.n→ℝ) (hv : validCutCoordinates v) :
    Integrable (outputJet R τ p x y h q v) (wordMeasure G a) := by
  obtain ⟨_,hi,hb⟩ := outputJet_domination R τ p x y h ha q hq
  exact hi.mono' (outputJet_measurable R τ p x y h ha q v hv) (hb.mono fun _ hz => hz v hv)

theorem outputJet_continuous (q : List ℤ) (z : WordPoint G a) :
    Continuous (fun v => outputJet R τ p x y h q v z) :=
  (CD_cutCoordinates (localDerivs_smooth q _ (z.output_smooth R τ x.form x.n x.labels) x.monomial)).continuous.smul
    continuous_const

theorem outputJet_hasDerivAt (q : List ℤ) (z : WordPoint G a)
    (v : Fin x.n→ℝ) (i : Fin x.n) (t : ℝ) :
    HasDerivAt (fun s => outputJet R τ p x y h q (update v i s) z)
      (outputJet R τ p x y h ((i.val:ℤ)::q) (update v i t) z) t := by
  have hd := (localDerivs_smooth q _ (z.output_smooth R τ x.form x.n x.labels) x.monomial).hasDerivAt_update
    (by simp) i.val (cutCoordinates v) t
  simp only [outputJet,localDerivs,cutCoordinates_update]
  exact hd.smul_const _

def StrictCuts {n : ℕ} (v : Fin n→ℝ) : Prop := StrictMono v ∧ ∀ i, v i < 0

theorem StrictCuts.valid {n : ℕ} {v : Fin n→ℝ} (hv : StrictCuts v) : validCutCoordinates v :=
  ⟨hv.1.monotone,fun i => (hv.2 i).le⟩

theorem strictCuts_approx {n : ℕ} (v : Fin n→ℝ) (hv : validCutCoordinates v) :
    ∃ L : ℝ → Fin n→ℝ, Tendsto L (𝓝[>] 0) (𝓝 v) ∧ ∀ᶠ t in 𝓝[>] 0, StrictCuts (L t) := by
  cases n with
  | zero =>
    exact ⟨fun _ => v,tendsto_const_nhds,Eventually.of_forall fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ n =>
    refine ⟨strictifyCuts v,?_,?_⟩
    · simpa using ((strictifyCuts_continuous v).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h := strictifyCuts_mem_region (b:=v (Fin.last n)-t-1) v hv t ht (by linarith)
      exact ⟨h.1,h.2.1⟩

theorem StrictCuts.update_eventually {n : ℕ} {v : Fin n→ℝ} (hv : StrictCuts v) (i : Fin n) :
    ∀ᶠ t in 𝓝 (v i), StrictCuts (update v i t) := by
  have hc : Continuous (fun t => update v i t) := by
    apply continuous_pi
    intro j
    by_cases e : j=i
    · simp only [e,update_self]; exact continuous_id
    · simp only [update_of_ne e]; exact continuous_const
  exact ((regularRegion_open n).preimage hc).mem_nhds (by simpa [StrictCuts] using hv)

variable [Countable G]

def jetIntegral (a : RawSeries) (q : List ℤ) (v : Fin x.n→ℝ) :=
  ∫ z, outputJet R τ p x y h q v z ∂wordMeasure G a

theorem jetIntegral_tendsto (ha : IsAdmissible a)
    (q : List ℤ) (hq : ∀ i∈q, i∈chartAxes x.n) {v : Fin x.n→ℝ}
    {L : ℝ→Fin x.n→ℝ} (hL : Tendsto L (𝓝[>] 0) (𝓝 v)) (hvalid : ∀ᶠ t in 𝓝[>] 0, StrictCuts (L t)) :
    Tendsto (fun t => jetIntegral R τ p x y h a q (L t)) (𝓝[>] 0) (𝓝 (jetIntegral R τ p x y h a q v)) := by
  obtain ⟨B,hi,hb⟩ := outputJet_domination R τ p x y h ha q hq
  exact tendsto_integral_filter_of_dominated_convergence (F:=fun t => outputJet R τ p x y h q (L t))
    (f:=outputJet R τ p x y h q v) B
    (hvalid.mono fun _ ht => outputJet_measurable R τ p x y h ha q _ ht.valid)
    (hvalid.mono fun _ ht => hb.mono fun _ hz => hz _ ht.valid) hi
    (Eventually.of_forall fun z => (outputJet_continuous R τ p x y h q z).continuousAt.tendsto.comp hL)

theorem jetIntegral_hasDerivAt (ha : IsAdmissible a)
    (q : List ℤ) (hq : ∀ i∈q, i∈chartAxes x.n) {v : Fin x.n→ℝ} (hv : StrictCuts v) (i : Fin x.n) :
    HasDerivAt (fun t => jetIntegral R τ p x y h a q (update v i t))
      (jetIntegral R τ p x y h a ((i.val:ℤ)::q) v) (v i) := by
  let r := (i.val:ℤ)::q
  have hr : ∀ j∈r, j∈chartAxes x.n := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h'
    · simp [chartAxes]
    · exact hq _ h'
  obtain ⟨B,hi,hb⟩ := outputJet_domination R τ p x y h ha r hr
  have hmem : {t | StrictCuts (update v i t)} ∈ 𝓝 (v i) := hv.update_eventually i
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t => outputJet R τ p x y h q (update v i t))
    (F':=fun t => outputJet R τ p x y h r (update v i t))
    (μ:=wordMeasure G a) hmem
    ((hv.update_eventually i).mono fun _ ht => outputJet_measurable R τ p x y h ha q _ ht.valid)
    (by rw [update_eq_self]; exact outputJet_integrable R τ p x y h ha q hq v hv.valid)
    (by rw [update_eq_self]; exact outputJet_measurable R τ p x y h ha r v hv.valid)
    (hb.mono fun _ hz _ ht => hz _ (StrictCuts.valid ht)) hi
    (Eventually.of_forall fun z t _ => outputJet_hasDerivAt R τ p x y h q z v i t)
  simpa only [jetIntegral,r,update_eq_self] using hder.2

variable [CompleteSpace A]

theorem jetIntegral_empty (ha : IsAdmissible a) :
    jetIntegral R τ p x y h a [] x.v = evaluateSeries (R.connection τ) α p a x y h := by
  unfold jetIntegral evaluateSeries
  rw [integral_wordMeasure_eq (outputJet_integrable R τ p x y h ha [] (by simp) x.v x.valid)]
  apply tsum_congr
  intro m
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [outputJet_empty,evaluateIntegratedWord,WordIndex.term]
  exact integral_congr_ae (Eventually.of_forall fun u => tsum_const_smul'' _)

theorem TestEq.jetIntegral_eq {a b : RawSeries} (ha : IsAdmissible a) (hb : IsAdmissible b)
    (heq : TestEq R τ α p a b) (q : List ℤ) (hq : ∀ i∈q,i∈chartAxes x.n)
    (v : Fin x.n→ℝ) (hv : validCutCoordinates v) :
    jetIntegral R τ p x y h a q v = jetIntegral R τ p x y h b q v := by
  induction q generalizing v with
  | nil =>
    have he := heq (x.atCuts v hv) y h
    rw [← jetIntegral_empty R τ p _ _ _ ha,← jetIntegral_empty R τ p _ _ _ hb] at he
    exact he
  | cons k q ih =>
    have hk := hq k List.mem_cons_self
    have hq' : ∀ j∈q,j∈chartAxes x.n := fun _ hj => hq _ (List.mem_cons_of_mem _ hj)
    rw [chartAxes,Finset.mem_Ico] at hk
    obtain ⟨i,rfl⟩ : ∃ i : Fin x.n, (i.val:ℤ)=k := ⟨⟨k.toNat,by omega⟩,by simp;omega⟩
    obtain ⟨L,hL,hs⟩ := strictCuts_approx v hv
    apply tendsto_nhds_unique_of_eventuallyEq (jetIntegral_tendsto R τ p x y h ha _ hq hL hs)
      (jetIntegral_tendsto R τ p x y h hb _ hq hL hs)
    filter_upwards [hs] with t ht
    have hd₁ := jetIntegral_hasDerivAt R τ p x y h ha _ hq' ht i
    have hd₂ := jetIntegral_hasDerivAt R τ p x y h hb _ hq' ht i
    exact hd₁.unique (hd₂.congr_of_eventuallyEq ((ht.update_eventually i).mono fun _ hw => ih hq' _ hw.valid))

end Novikov.PathCalculus
