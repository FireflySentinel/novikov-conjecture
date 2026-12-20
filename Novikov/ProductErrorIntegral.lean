module

public import Novikov.RetainedProductError
public import Novikov.ProductSamplingMajorant
public import Novikov.KernelTails
public import Novikov.WordCostIntegrable

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling MeasureTheory Set Function IntegratedWords Filter
open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator

variable {G : Type*} [SeminormedGroup G] {l : RawSeries}

def shortWords (n : ℕ) : Set (WordPoint G l) :=
  {x | x.1.1 ≤ n^2 ∧ totalLength x.1.2.2 ≤ (n:ℝ)^2}

theorem shortWords_measurable (n : ℕ) : MeasurableSet (shortWords (G:=G) (l:=l) n) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  change MeasurableSet {u : Times i.1 | i.1≤n^2 ∧ totalLength i.2.2≤(n:ℝ)^2}
  exact MeasurableSet.const _

theorem largeWords_eq_indicator (n : ℕ) (f : WordPoint G l→ℝ≥0∞) :
    largeWords (n^2) f = (shortWords n)ᶜ.indicator f := by
  funext x
  unfold largeWords shortWords
  simp only [mem_compl_iff,mem_ofPred,not_and_or,not_le,Nat.cast_pow,Set.indicator]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Bost Cut Sampling MeasureTheory Set Function IntegratedWords Filter
open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator

variable {G A : Type*} [SeminormedGroup G] [Countable G] [DecidableEq G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {l r : RawSeries} {N : ℕ} (P : CurvatureParameters G) (R : RegularPathConnection G)
    (p : Matrix d d (CutAlgebra α)) (s : PositionField G N) (a κ ζ : ℝ) (n : ℕ)
    (bL : WordPoint G l→ℝ) (bR : WordPoint G r→ℝ)

local notation "D" => Matrix d d (CutAlgebra α)
local notation "wt" => RowIndex.weight κ ζ n (pathVariation dist)
local notation "μ" => Measure.prod (wordMeasure G l) (wordMeasure G r)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffTopologicalSpace productCoeffENorm productCoeffComplete

omit [Countable G] in
def productErrorBound (z : WordPoint G l×WordPoint G r) : ℝ :=
  2*(Fintype.card d : ℝ)^2 * (bL z.1 * bR z.2)

def shortProductError (δ : ℝ) : WordPoint G l×WordPoint G r → ℝ :=
  ((shortWords n)×ˢ(shortWords n)).indicator fun z => min (productErrorBound (d:=d) bL bR z) (retainedProductError P p κ ζ n δ z.1 z.2)

def longProductError : WordPoint G l×WordPoint G r → ℝ :=
  ((shortWords n)×ˢ(shortWords n))ᶜ.indicator (productErrorBound (d:=d) bL bR)

variable (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    (hl : IsAdmissible l) (hr : IsAdmissible r)
    (hL : ∀ m, ∀ q∈l m, NormalWord q.word) (hR : ∀ m, ∀ q∈r m, NormalWord q.word)
    (hibL : Integrable bL (wordMeasure G l)) (hibR : Integrable bR (wordMeasure G r))
    (hbL : ∀ᵐ x ∂wordMeasure G l, 0≤bL x) (hbR : ∀ᵐ x ∂wordMeasure G r, 0≤bR x)

include hibL hibR in
omit [SeminormedGroup G] [Countable G] [DecidableEq G] [DecidableEq d] in
theorem productErrorBound_integrable : Integrable (productErrorBound (d:=d) bL bR) μ :=
  (hibL.mul_prod hibR).const_mul _

include hbL hbR in
omit [SeminormedGroup G] [Countable G] [DecidableEq G] [DecidableEq d] in
theorem productErrorBound_ae_nonneg : ∀ᵐ z ∂μ, 0≤productErrorBound (d:=d) bL bR z := by
  have hfst : QuasiMeasurePreserving Prod.fst μ (wordMeasure G l) := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd μ (wordMeasure G r) := Measure.quasiMeasurePreserving_snd
  filter_upwards [hfst.ae hbL,hsnd.ae hbR] with z h₁ h₂
  unfold productErrorBound
  positivity

include hl hr hL hR hibL hibR in
theorem shortProductError_aestronglyMeasurable (δ : ℝ) : AEStronglyMeasurable (shortProductError P p κ ζ n bL bR δ) μ := by
  have hcont : Continuous (fun q : ℝ×ℝ => min q.1 q.2) := continuous_fst.min continuous_snd
  exact (hcont.comp_aestronglyMeasurable ((productErrorBound_integrable (d:=d) bL bR hibL hibR).aestronglyMeasurable.prodMk
    (retainedProductError_aemeasurable P p κ ζ n hL hR hl hr δ))).indicator ((shortWords_measurable n).prod (shortWords_measurable n))

include hl hr hL hR hibL hibR hbL hbR in
theorem shortProductError_integrable (δ : ℝ) : Integrable (shortProductError P p κ ζ n bL bR δ) μ := by
  refine (productErrorBound_integrable (d:=d) bL bR hibL hibR).mono' (shortProductError_aestronglyMeasurable P p κ ζ n bL bR hl hr hL hR hibL hibR δ) ?_
  filter_upwards [productErrorBound_ae_nonneg (d:=d) bL bR hbL hbR] with z hz
  by_cases h : z∈(shortWords n)×ˢ(shortWords n)
  · rw [shortProductError,indicator_of_mem h,Real.norm_of_nonneg (le_min hz (retainedProductError_nonneg P p κ ζ n δ z.1 z.2))]
    exact min_le_left _ _
  · simp [shortProductError,indicator_of_notMem h,hz]

include hibL hibR in
omit [Countable G] [DecidableEq G] [DecidableEq d] in
theorem longProductError_integrable : Integrable (longProductError (d:=d) n bL bR) μ :=
  (productErrorBound_integrable (d:=d) bL bR hibL hibR).indicator ((shortWords_measurable n).prod (shortWords_measurable n)).compl

include hball hl hr hL hR hibL hibR hbL hbR in
theorem shortProductError_integral_tendsto :
    Tendsto (fun j : ℕ => ∫ z, shortProductError P p κ ζ n bL bR (1/((j:ℝ)+1)) z ∂μ) atTop (𝓝 0) := by
  have hconv : ∀ᵐ z ∂μ, Tendsto (fun j : ℕ => shortProductError P p κ ζ n bL bR (1/((j:ℝ)+1)) z) atTop (𝓝 0) := by
    filter_upwards [productErrorBound_ae_nonneg (d:=d) bL bR hbL hbR] with z hz
    by_cases h : z∈(shortWords n)×ˢ(shortWords n)
    · simp only [shortProductError,indicator_of_mem h]
      have ht : Tendsto (fun _ : ℕ => productErrorBound (d:=d) bL bR z) atTop (𝓝 (productErrorBound (d:=d) bL bR z)) := tendsto_const_nhds
      simpa only [min_eq_right hz] using ht.min (retainedProductError_tendsto P p κ ζ n hball z.1 z.2)
    · simp [shortProductError,indicator_of_notMem h]
  have H := tendsto_integral_of_dominated_convergence (productErrorBound (d:=d) bL bR)
    (fun j : ℕ => shortProductError_aestronglyMeasurable P p κ ζ n bL bR hl hr hL hR hibL hibR (1/((j:ℝ)+1)))
    (productErrorBound_integrable (d:=d) bL bR hibL hibR) (fun j : ℕ => ?_) hconv
  · simpa using H
  filter_upwards [productErrorBound_ae_nonneg (d:=d) bL bR hbL hbR] with z hz
  by_cases h : z∈(shortWords n)×ˢ(shortWords n)
  · rw [shortProductError,indicator_of_mem h,Real.norm_of_nonneg (le_min hz (retainedProductError_nonneg P p κ ζ n _ z.1 z.2))]
    exact min_le_left _ _
  · simp [shortProductError,indicator_of_notMem h,hz]

include hball in
theorem productErrorBound_actual (hP : R.connection=P.connection) (τ : Icc (0:ℝ) 1) {δ : ℝ} (hδ : 0<δ)
    [Fintype (RowSample G n hδ)] (x : WordPoint G l) (y : WordPoint G r) (hx : 0≤bL x) (hy : 0≤bR y)
    (hxB : absoluteTerm x (R.connection τ) wt p s a none ≤ ENNReal.ofReal (bL x))
    (hyB : absoluteTerm y (R.connection τ) wt p s a none ≤ ENNReal.ofReal (bR y)) :
    domNorm (sampledWordProduct R τ wt p (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point x y -
      (sampleTerm x (R.connection τ) wt p s (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point).value *
      (sampleTerm y (R.connection τ) wt p s (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point).value) ≤
      shortProductError P p κ ζ n bL bR δ (x,y) + longProductError (d:=d) n bL bR (x,y) := by
  let C := R.connection τ
  let val := sampledWordProduct R τ wt p (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point x y -
      (sampleTerm x C wt p s (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point).value *
      (sampleTerm y C wt p s (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point).value
  have hn : 0≤productErrorBound (d:=d) bL bR (x,y) := by unfold productErrorBound; positivity
  have hM : domNorm val ≤ productErrorBound (d:=d) bL bR (x,y) := by
    apply (ENNReal.ofReal_le_ofReal_iff hn).mp
    refine (sampledWordProduct_error_majorant R τ wt p s _ _ a x y RowSample.cell_measurable RowSample.disjoint).trans ?_
    have he : ENNReal.ofReal (productErrorBound (d:=d) bL bR (x,y)) = 2*(ENNReal.ofReal (Fintype.card d))^2 * (ENNReal.ofReal (bL x)*ENNReal.ofReal (bR y)) := by
      unfold productErrorBound
      rw [ENNReal.ofReal_mul (show 0≤2*(Fintype.card d:ℝ)^2 by positivity),ENNReal.ofReal_mul hx,
        ENNReal.ofReal_mul (show 0≤(2:ℝ) by norm_num),ENNReal.ofReal_pow (by positivity)]
      norm_num
    rw [he]
    calc
      _ ≤ 2*((ENNReal.ofReal (Fintype.card d))^2 * ENNReal.ofReal (bL x) * ENNReal.ofReal (bR y)) := by gcongr
      _ = _ := by ring
  by_cases h : (x,y)∈(shortWords n)×ˢ(shortWords n)
  · rw [shortProductError,indicator_of_mem h,longProductError,indicator_of_notMem (by simpa using h),add_zero]
    apply le_min hM
    by_cases h₁ : x.active <;> by_cases h₂ : y.active
    · exact sampledWordProduct_short_error P R p s κ ζ n hball hP τ hδ x y h₁ h₂ h.1.1 h.2.1
        (by exact_mod_cast h.1.2) (by exact_mod_cast h.2.2)
    all_goals
      have he : val=0 := by
        have hprod : sampledWordProduct R τ wt p (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point x y = 0 := by
          ext i j a b
          simp [sampledWordProduct,wordProductPairRow,h₁,h₂]
        have hz {a : RawSeries} (z : WordPoint G a) (hz : ¬z.active) :
            (sampleTerm z C wt p s (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point).value = 0 := by
          ext i j a b
          simp [sampleTerm,hz,SampleSummand.value,emptySummand,pairedTensor]
        first | simp [val,hprod,hz x h₁] | simp [val,hprod,hz y h₂]
      change domNorm val ≤ _
      rw [he,domNorm_zero]
      exact retainedProductError_nonneg P p κ ζ n δ x y
  · rw [shortProductError,indicator_of_notMem h,longProductError,indicator_of_mem (by simpa using h),zero_add]
    exact hM

end Novikov.PathCalculus
