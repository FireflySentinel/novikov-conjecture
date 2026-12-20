module

public import Novikov.ProductKernelEvaluation
public import Novikov.KernelMeasurable
public import Novikov.TimeProductIntegration

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Function MeasureTheory Set Filter IntegratedWords ScalarStep Sampling
open scoped Classical ContDiff

variable {X Y G : Type*}

def ParamOperator.reparam (f : Y→X) : ParamOperator X G → ParamOperator Y G
  | .translation g => .translation g
  | .differential s => .differential s
  | .curvature s => .curvature s
  | .interval k s u => .interval k s (u ∘ f)

@[simp] theorem ParamOperator.specialize_reparam (f : Y→X) (a : ParamOperator X G) (z : Y) :
    (a.reparam f).specialize z = a.specialize (f z) := by cases a <;> rfl

@[simp] theorem ParamOperator.nonneg_reparam (f : Y→X) (a : ParamOperator X G) (z : Y) :
    (a.reparam f).nonneg z ↔ a.nonneg (f z) := by cases a <;> rfl

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem ParamOperator.smooth_reparam (f : Y→X) (hf : ContDiff ℝ ∞ f) (a : ParamOperator X G) (ha : a.smooth) :
    (a.reparam f).smooth := by
  cases a with
  | interval k s u => exact (show ContDiff ℝ ∞ u from ha).comp hf
  | translation g => trivial
  | differential s => trivial
  | curvature s => trivial

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function MeasureTheory Set Filter IntegratedWords ScalarStep Sampling
open scoped Classical ContDiff

variable {G : Type*} [Group G] {m n : ℕ}
    (q : IntegratedWord m) (g : Fin (m+1)→G) (r : IntegratedWord n) (b : Fin (n+1)→G) (t : Side)
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (i : RowIndex G)

local notation "C" => R.connection τ
local notation "μ" => Measure.prod (volume.restrict (orthant m)) (volume.restrict (orthant n))

def composedParamWord : List (ParamOperator (Times m × Times n) G) :=
  let l := (expandedParamWord q.word g).map (ParamOperator.reparam Prod.fst)
  let k := (expandedParamWord r.word b).map (ParamOperator.reparam Prod.snd)
  if t = .x then l++k else k++l

theorem composedParamWord_smooth : ∀ a∈composedParamWord q g r b t,a.smooth := by
  intro a ha
  unfold composedParamWord at ha
  split_ifs at ha <;> rw [List.mem_append] at ha
  all_goals rcases ha with ha|ha
  all_goals obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  all_goals first
    | exact a'.smooth_reparam Prod.fst contDiff_fst (expandedParamWord_smooth q.word g a' ha')
    | exact a'.smooth_reparam Prod.snd contDiff_snd (expandedParamWord_smooth r.word b a' ha')

theorem composedParamWord_nonneg (u : Times m × Times n) (hu : u.1∈orthant m) (hv : u.2∈orthant n) :
    ∀ a∈composedParamWord q g r b t,a.nonneg u := by
  intro a ha
  unfold composedParamWord at ha
  split_ifs at ha <;> rw [List.mem_append] at ha
  all_goals rcases ha with ha|ha
  all_goals obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  all_goals rw [ParamOperator.nonneg_reparam]
  all_goals first
    | exact expandedParamWord_nonneg q.word g u.1 hu a' ha'
    | exact expandedParamWord_nonneg r.word b u.2 hv a' ha'

theorem composedParamWord_specialize (u : Times m×Times n) :
    (composedParamWord q g r b t).map (ParamOperator.specialize u) =
      if t=.x then expandWord (timeAssignment q.word u.1) g ++ expandWord (timeAssignment r.word u.2) b
      else expandWord (timeAssignment r.word u.2) b ++ expandWord (timeAssignment q.word u.1) g := by
  unfold composedParamWord
  split_ifs <;> simp only [List.map_append,List.map_map,Function.comp_def,ParamOperator.specialize_reparam,expandedParamWord_specialize]

def composedTestValue (F : TestForm G) (u : Times m×Times n) : ℝ :=
  let w := composedParamWord q g r b t
  (wordSign q 0 g t * wordSign r 0 b t) * match t with
  | .x => i.eval (evaluateParamFirst C w u F.charts)
  | .y => i.eval (evaluateParamSecond C w u F.charts)

theorem composedTestValue_continuous (F : TestForm G) : Continuous (composedTestValue q g r b t R τ i F) := by
  let w := composedParamWord q g r b t
  have hw := composedParamWord_smooth q g r b t
  cases t with
  | x => exact continuous_const.mul ((evaluateParamFirst_smooth C w hw (JointChartSmooth.fixed F.smooth) _ _ _).parameter
      (cutCoordinates i.chart.cuts)).continuous
  | y => exact continuous_const.mul ((evaluateParamSecond_smooth C w hw (JointChartSmooth.fixed F.smooth) _ _ _).parameter
      (cutCoordinates i.chart.cuts)).continuous

theorem composedTestValue_eq (hq : NormalWord q.word) (hr : NormalWord r.word)
    (F : TestForm G) (u : Times m×Times n) (hu : longTimes q u.1) (hv : longTimes r u.2) :
    composedTestValue q g r b t R τ i F u =
      i.eval ((kernelSide q u.1 g hu.1 hu.2 t).operator C ((kernelSide r u.2 b hv.1 hv.2 t).operator C F.charts)) := by
  change u.1 ∈ orthant m ∧ ∀ s, 2 ≤ sideTime q s u.1 at hu
  change u.2 ∈ orthant n ∧ ∀ s, 2 ≤ sideTime r s u.2 at hv
  have hw := composedParamWord_nonneg q g r b t u hu.1 hv.1
  have hsign (a : IntegratedWord m) (g : Fin (m+1)→G) (s : Times m) (t : Side) : wordSign a s g t * wordSign a s g t = 1 := by
    unfold wordSign; split <;> norm_num
  have hsign' (a : IntegratedWord n) (g : Fin (n+1)→G) (s : Times n) (t : Side) : wordSign a s g t * wordSign a s g t = 1 := by
    unfold wordSign; split <;> norm_num
  unfold composedTestValue
  rw [wordSign_constant q g t 0 u.1,wordSign_constant r b t 0 u.2]
  cases t with
  | x =>
    dsimp only
    rw [evaluateParamFirst_eq C _ _ hw,composedParamWord_specialize,ite_eq_left rfl,
      evaluateFirst_append_normal q u.1 g hu.1 hu.2 r u.2 b hv.1 hv.2 R τ hq hr i F]
    rw [← mul_assoc,show (wordSign q u.1 g .x * wordSign r u.2 b .x) * (wordSign q u.1 g .x * wordSign r u.2 b .x) = 1 by
      rw [show (wordSign q u.1 g .x * wordSign r u.2 b .x) * (wordSign q u.1 g .x * wordSign r u.2 b .x) =
        (wordSign q u.1 g .x*wordSign q u.1 g .x)*(wordSign r u.2 b .x*wordSign r u.2 b .x) by ring,
        hsign,hsign',one_mul],one_mul]
  | y =>
    dsimp only
    rw [evaluateParamSecond_eq C _ _ hw,composedParamWord_specialize,ite_eq_right (by decide),
      evaluateSecond_append_normal r u.2 b hv.1 hv.2 q u.1 g hu.1 hu.2 R τ hr hq i F]
    rw [← mul_assoc,show (wordSign q u.1 g .y * wordSign r u.2 b .y) * (wordSign r u.2 b .y * wordSign q u.1 g .y) = 1 by
      rw [show (wordSign q u.1 g .y * wordSign r u.2 b .y) * (wordSign r u.2 b .y * wordSign q u.1 g .y) =
        (wordSign q u.1 g .y*wordSign q u.1 g .y)*(wordSign r u.2 b .y*wordSign r u.2 b .y) by ring,
        hsign,hsign',one_mul],one_mul]

variable (I : Finset ℤ) (f : RowIndex G → ℝ)

def composedCoefficient (w v : SmoothedWord G) (K : v.Monomial) : ℝ :=
  ∑ J : w.Monomial, w.rowCoefficient C i J * v.rowCoefficient C (w.output J) K

def composedMonomialTerm (w v : SmoothedWord G) (I : Finset ℤ) (f : RowIndex G → ℝ) : ℝ :=
  ∑ K : v.Monomial, if (v.output K).monomial = I then composedCoefficient R τ i w v K * f (v.output K) else 0

theorem composedMonomialTerm_support (w v : SmoothedWord G) (h : composedMonomialTerm R τ i w v I f ≠ 0) :
    ∃ j : SelectorIndex G, v.path ∈ selectorPaths j ∧ j.1.2.2.map (axisIndex j.1.1)=I := by
  by_contra! hn
  apply h
  refine Finset.sum_eq_zero fun K _ => ite_eq_right fun he => ?_
  obtain ⟨j,hj,hv⟩ := exists_selector (v.output K)
  have hm := (selectorMonomial j _ hj).mp hv
  rw [v.output_path] at hj
  exact hn j hj (hm.symm.trans he)

theorem composedMonomialTerm_select (w v : SmoothedWord G) (hw : w.valid) (hv : v.valid)
    (j : SelectorIndex G) (hj : v.path ∈ selectorPaths j) (hI : j.1.2.2.map (axisIndex j.1.1)=I)
    (e : Path G × Finset ℤ → ℝ) (he : ∀ k : RowIndex G, e (k.path,k.monomial)=f k / differentialProduct (selectorTests j) k) :
    composedMonomialTerm R τ i w v I f =
      i.eval (w.operator C (v.operator C (bumpWedgeTest (selectorTests j)).charts)) * e (v.path,I) := by
  rw [w.compose_evaluate v R τ i _ hw hv,Finset.sum_comm,Finset.sum_mul]
  unfold composedMonomialTerm composedCoefficient
  refine Finset.sum_congr rfl fun K _ => ?_
  simp_rw [← Finset.sum_mul,bumpWedgeTest_eval]
  have hs := selectorMonomial j (v.output K) (by rwa [v.output_path])
  rw [hI] at hs
  by_cases h : (v.output K).monomial = I
  · rw [ite_eq_left h,← h,← v.output_path K,he,mul_assoc,mul_div_cancel₀ _ (hs.mpr h)]
  · rw [ite_eq_right h,not_ne_iff.mp (mt hs.mp h),mul_zero,zero_mul]

def composedMonomialAt (u : Times m×Times n) : ℝ :=
  if h : longTimes q u.1 ∧ longTimes r u.2 then
    composedMonomialTerm R τ i (kernelSide q u.1 g h.1.1 h.1.2 t) (kernelSide r u.2 b h.2.1 h.2.2 t) I f else 0

variable [Countable G]

theorem composedMonomialAt_aemeasurable (hq : NormalWord q.word) (hr : NormalWord r.word) (hf : Measurable f) :
    AEMeasurable (composedMonomialAt q g r b t R τ i I f) μ := by
  have he (j : SelectorIndex G) := (RowIndex.embedding (G:=G)).exists_measurable_extend
    (hf.div (differentialProduct_measurable (selectorTests j))) (fun _ => ⟨0⟩)
  choose e hm he using he
  let U (j : SelectorIndex G) := {u : Times m×Times n | longTimes q u.1 ∧ longTimes r u.2} ∩
    ((endpoint r b t ∘ Prod.snd) ⁻¹' selectorPaths j) ∩ Set.ofPred (fun _ : Times m×Times n => j.1.2.2.map (axisIndex j.1.1)=I)
  let V (j : SelectorIndex G) (u : Times m×Times n) :=
    composedTestValue q g r b t R τ i (bumpWedgeTest (selectorTests j)) u * e j (endpoint r b t u.2,I)
  have hU (j : SelectorIndex G) : MeasurableSet (U j) := by
    exact (((measurable_fst (longTimes_measurable q)).inter (measurable_snd (longTimes_measurable r))).inter
      (((endpoint_measurable r b t).comp measurable_snd) (selectorPaths_measurable j))).inter (MeasurableSet.const _)
  have hV (j : SelectorIndex G) : Measurable (V j) :=
    (composedTestValue_continuous q g r b t R τ i _).measurable.mul
      ((hm j).comp (((endpoint_measurable r b t).comp measurable_snd).prodMk measurable_const))
  apply aemeasurable_of_cover _ U V hU hV
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (regularTimes_ae m),
    Measure.quasiMeasurePreserving_snd.ae (regularTimes_ae n)] with u hu hv
  constructor
  · intro hne
    unfold composedMonomialAt at hne
    split at hne
    next h =>
      obtain ⟨j,hj,hI⟩ := composedMonomialTerm_support R τ i I f _ _ hne
      refine ⟨j,⟨h,?_⟩,hI⟩
      change endpoint r b t u.2 ∈ selectorPaths j
      rw [endpoint_eq r b t u.2 h.2.1 h.2.2]
      exact hj
    · exact False.elim (hne rfl)
  · rintro j ⟨⟨h,hj⟩,hI⟩
    change longTimes q u.1 ∧ longTimes r u.2 at h
    rw [composedMonomialAt,dite_eq_left h]
    unfold V
    rw [composedTestValue_eq q g r b t R τ i hq hr _ _ h.1 h.2,endpoint_eq r b t u.2 h.2.1 h.2.2]
    apply composedMonomialTerm_select R τ i I f _ _ (kernelSide_valid g h.1.1 h.1.2 hu t)
      (kernelSide_valid b h.2.1 h.2.2 hv t) j _ hI _ (congrFun (he j))
    rw [← endpoint_eq r b t u.2 h.2.1 h.2.2]
    exact hj

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function MeasureTheory Set Filter IntegratedWords ScalarStep Sampling
open scoped Classical ContDiff

variable {G : Type*} [Group G] {m n : ℕ}
    (q : IntegratedWord m) (g : Fin (m+1)→G) (r : IntegratedWord n) (b : Fin (n+1)→G) (t : Side)
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (i : RowIndex G)

local notation "C" => R.connection τ
local notation "μ" => Measure.prod (volume.restrict (orthant m)) (volume.restrict (orthant n))

theorem composedMonomialSum (w v : SmoothedWord G) (hn : v.path.jumps.card ≤ n) (f : RowIndex G→ℝ) :
    ∑ I ∈ (chartAxes n).powerset, composedMonomialTerm R τ i w v I f =
      ∑ K : v.Monomial, composedCoefficient R τ i w v K * f (v.output K) := by
  unfold composedMonomialTerm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hK : (v.output K).monomial ∈ (chartAxes n).powerset := by
    rw [Finset.mem_powerset]
    apply (v.output K).monomial_axes.trans
    have h : (v.output K).1.1 ≤ n := by rw [← (v.output K).card_jumps,v.output_path]; exact hn
    exact Finset.Ico_subset_Ico le_rfl (by exact_mod_cast h)
  simp [hK]

theorem composedWeightedRows_apply (w v : SmoothedWord G) (weight : RowIndex G→ℝ)
    (hw : ∀ i, weight i ≠ 0) (E : Set (RowIndex G)) (hE : MeasurableSet E) :
    w.composedWeightedRows C weight v i E =
      ∑ K : v.Monomial, composedCoefficient R τ i w v K * E.indicator (fun j => weight j / weight i) (v.output K) := by
  unfold SmoothedWord.composedWeightedRows SmoothedWord.weightedRows atomicRow
  simp only [_root_.sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  unfold composedCoefficient
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases h : v.output K ∈ E
  · simp only [VectorMeasure.dirac_apply_of_mem hE h,Set.indicator_of_mem h,SmoothedWord.weightedRowCoefficient]
    field_simp [hw i,hw (w.output J)]
  · simp [h]

def composedSideSample (weight : RowIndex G → ℝ) (E : Set (RowIndex G)) (u : Times m×Times n) : ℝ :=
  if h : longTimes q u.1 ∧ longTimes r u.2 then
    (kernelSide q u.1 g h.1.1 h.1.2 t).composedWeightedRows C weight (kernelSide r u.2 b h.2.1 h.2.2 t) i E else 0

variable [Countable G]

theorem composedSideSample_aemeasurable (hq : NormalWord q.word) (hr : NormalWord r.word)
    (weight : RowIndex G → ℝ) (hw : Measurable weight) (hw0 : ∀ i, weight i ≠ 0)
    (E : Set (RowIndex G)) (hE : MeasurableSet E) : AEMeasurable (composedSideSample q g r b t R τ i weight E) μ := by
  let f := E.indicator (fun j => weight j / weight i)
  have hf : Measurable f := (hw.div_const _).indicator hE
  have he : composedSideSample q g r b t R τ i weight E = fun u =>
      ∑ I ∈ (chartAxes n).powerset, composedMonomialAt q g r b t R τ i I f u := by
    funext u
    by_cases h : longTimes q u.1 ∧ longTimes r u.2
    · simp only [composedSideSample,composedMonomialAt,dite_eq_left h]
      rw [composedWeightedRows_apply R τ i _ _ weight hw0 E hE,
        composedMonomialSum R τ i _ _ (kernelSide_jumps b h.2.1 h.2.2 t)]
    · simp [composedSideSample,composedMonomialAt,h]
  rw [he]
  exact Finset.aemeasurable_fun_sum _ fun I _ => composedMonomialAt_aemeasurable q g r b t R τ i I f hq hr hf

end Novikov.PathCalculus
