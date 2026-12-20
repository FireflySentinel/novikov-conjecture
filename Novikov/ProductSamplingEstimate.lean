module

public import Novikov.ProductErrorTail
public import Novikov.ProductSamplingIntegration

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open MeasureTheory
open scoped Matrix.Norms.Operator

variable {Ω Ω' A X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype X] [DecidableEq X]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [SFinite ν]

local notation "S" => Matrix (X×X) (X×X) A
local instance productSamplingRing : NormedRing S := Matrix.linftyOpNormedRing
local instance productSamplingComplete : CompleteSpace S := inferInstanceAs (CompleteSpace ((X×X)→(X×X)→A))
local instance productSamplingENorm : ESeminormedAddCommMonoid S := SeminormedAddCommGroup.toESeminormedAddCommMonoid

theorem domNorm_integral_prod_sub_le {f : Ω→S} {g : Ω'→S} {V : Ω×Ω'→S} {B : Ω×Ω'→ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) (hV : Integrable V (μ.prod ν)) (hB : Integrable B (μ.prod ν))
    (h : ∀ᵐ z ∂μ.prod ν, domNorm (f z.1*g z.2-V z) ≤ B z) :
    domNorm ((∫ x, f x ∂μ)*(∫ y, g y ∂ν)-∫ z, V z ∂μ.prod ν) ≤ ∫ z, B z ∂μ.prod ν := by
  have hm : (∫ z : Ω×Ω', f z.1*g z.2 ∂μ.prod ν) = (∫ x, f x ∂μ)*(∫ y, g y ∂ν) :=
    integral_prod_bilin (ContinuousLinearMap.mul ℝ S) hf hg
  have hi := (hf.mul_prod hg).sub hV
  have hnorm : Integrable (fun z : Ω×Ω' => domNorm (f z.1*g z.2-V z)) (μ.prod ν) := by
    rw [← memLp_one_iff_integrable] at hi ⊢
    exact domNorm_lipschitz.comp_memLp domNorm_zero hi
  rw [← hm,← integral_sub (hf.mul_prod hg) hV]
  exact (domNorm_integral_le hi).trans (integral_mono_ae hnorm hB h)

end Novikov.Sampling

namespace Novikov.PathCalculus.KernelControl

open Bost Cut Sampling MeasureTheory Set Function IntegratedWords Filter
open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {p : Matrix d d (CutAlgebra α)} {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ}
    (h : KernelControl p κ₀ D H T ζ γ c s N n)
    {l r : RawSeries} (hS₁ : KernelSyntax D T s l) (hS₂ : KernelSyntax D T s r)
    (hl : IsAdmissible l) (hr : IsAdmissible r)
    (hqL : ∀ m,∀ q∈l m, NormalWord q.word) (hqR : ∀ m,∀ q∈r m, NormalWord q.word)
    (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)

local notation "R" => h.rows.regular
local notation "P" => h.rows.parameters
local notation "s₀" => h.rows.position
local notation "wt" => RowIndex.weight (κ₀/12) ζ n (pathVariation dist)
local notation "μ" => Measure.prod (wordMeasure G l) (wordMeasure G r)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffENorm productCoeffComplete
attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

include hS₁ hS₂ hl hr hqL hqR hball in
theorem sample_product_error {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ j : ℕ in atTop,
      ∀ (hδ : 0 < (1:ℝ)/((j:ℝ)+1)) [Fintype (RowSample G n hδ)], ∀ τ : Icc (0:ℝ) 1,
        domNorm (seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p l *
          seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p r -
          ∫ z : WordPoint G l × WordPoint G r, sampledWordProduct R τ wt p (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point z.1 z.2 ∂μ) ≤
          ε + 4*(Fintype.card d : ℝ)^2 * Real.exp (γ*n) * Real.exp (-c*(n:ℝ)^2) := by
  have hweight := pathWeight_ge_one (G:=G) (κ₀/12) ζ n (by linarith [h.moment]) h.degree
  obtain ⟨M,hiM,hnM,hM,hMtotal,hMtail⟩ := h.dominating_with_tails hS₁ hqL
  obtain ⟨L,hiL,hnL,hL,hLtotal,hLtail⟩ := h.dominating_with_tails hS₂ hqR
  let hnM' := ae_of_all (wordMeasure G l) hnM
  let hnL' := ae_of_all (wordMeasure G r) hnL
  have ht := shortProductError_integral_tendsto P p (κ₀/12) ζ n M L hball hl hr hqL hqR hiM hiL hnM' hnL'
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hjs hδ hfinite τ
  let X := RowSample G n hδ
  let C := h.rows.regular.connection τ
  let cells := RowSample.cell (G:=G) (n:=n) (hδ:=hδ)
  let points := RowSample.point (G:=G) (n:=n) (hδ:=hδ)
  let S := TransferMatrix α X d
  let f := fun x : WordPoint G l => (sampleTerm x C wt p s₀ cells points).value
  let g := fun x : WordPoint G r => (sampleTerm x C wt p s₀ cells points).value
  let V := fun z : WordPoint G l×WordPoint G r => (sampledWordProduct R τ wt p cells points z.1 z.2 : S)
  have haL : absoluteSum (h.rows.regular.connection τ) wt p s₀ (radius n) none l ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.absolute hS₁ hqL τ).1
  have haR : absoluteSum (h.rows.regular.connection τ) wt p s₀ (radius n) none r ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.absolute hS₂ hqR τ).1
  have hf : Integrable f (wordMeasure G l) := sampleTerm_integrable C wt s₀ (radius n) cells points p hl hqL
    (h.rows.regular.invariant τ) (pathWeight_measurable (dist : G→G→ℝ) (κ₀/12) ζ n) RowSample.cell_measurable RowSample.disjoint haL
  have hg : Integrable g (wordMeasure G r) := sampleTerm_integrable C wt s₀ (radius n) cells points p hr hqR
    (h.rows.regular.invariant τ) (pathWeight_measurable (dist : G→G→ℝ) (κ₀/12) ζ n) RowSample.cell_measurable RowSample.disjoint haR
  have hV : Integrable V μ := sampledWordProduct_integrable R τ p s₀ (radius n) dist (κ₀/12) ζ n hl hr hqL hqR haL haR
    cells points hweight RowSample.cell_measurable RowSample.disjoint
  let B := shortProductError P p (κ₀/12) ζ n M L (1/((j:ℝ)+1))
  let Q := longProductError (d:=d) n M L
  have hB : Integrable B μ := shortProductError_integrable P p (κ₀/12) ζ n M L hl hr hqL hqR hiM hiL hnM' hnL' _
  have hQ : Integrable Q μ := longProductError_integrable n M L hiM hiL
  let : DecidableEq X := Classical.decEq X
  let : NormedRing (Matrix d d (CutAlgebra α)) := Matrix.linftyOpNormedRing
  let : NormedRing S := Matrix.linftyOpNormedRing
  have ht : ∀ᵐ z ∂μ, domNorm (f z.1*g z.2-V z) ≤ B z+Q z := by
    have hfst : QuasiMeasurePreserving Prod.fst μ (wordMeasure G l) := Measure.quasiMeasurePreserving_fst
    have hsnd : QuasiMeasurePreserving Prod.snd μ (wordMeasure G r) := Measure.quasiMeasurePreserving_snd
    filter_upwards [hfst.ae hM,hsnd.ae hL] with z hm hl
    rw [← domNorm_neg,neg_sub]
    exact productErrorBound_actual P R p s₀ (radius n) (κ₀/12) ζ n M L hball h.rows.connection τ hδ z.1 z.2
      (hnM _) (hnL _) (hm τ) (hl τ)
  change domNorm ((∫ x, f x ∂wordMeasure G l)*(∫ y, g y ∂wordMeasure G r)-∫ z, V z ∂μ) ≤ _
  refine (domNorm_integral_prod_sub_le (X:=X) (A:=Matrix d d (CutAlgebra α)) hf hg hV (hB.add hQ) ht).trans ?_
  change (∫ z, B z+Q z ∂μ) ≤ _
  rw [integral_add hB hQ]
  refine add_le_add hjs.le ((longProductError_integral_le (d:=d) n M L hiM hiL hnM' hnL').trans ?_)
  calc
    _ ≤ 2*(Fintype.card d : ℝ)^2 * (Real.exp (-c*(n:ℝ)^2)*Real.exp (γ*n)+Real.exp (γ*n)*Real.exp (-c*(n:ℝ)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (mul_le_mul hMtail hLtotal (integral_nonneg hnL) (Real.exp_pos _).le)
        (mul_le_mul hMtotal hLtail (setIntegral_nonneg (shortWords_measurable n).compl (fun _ _ => hnL _)) (Real.exp_pos _).le)
    _ = _ := by ring

include hS₁ hS₂ hl hr hqL hqR hball in
theorem sample_product_normalRepresentative
    (hp : p*p=p)
    (huL : ∀ t, HasSideSupport l t 2) (huR : ∀ t, HasSideSupport r t 2)
    (l' : RawSeries) (hl' : IsAdmissible l') (hS' : KernelSyntax D T s l')
    (hq' : ∀ m,∀ q∈l' m, NormalWord q.word) (hu' : ∀ t, HasSideSupport l' t 2)
    (he : ∀ (τ : Icc (0:ℝ) 1) (i : RowIndex G×RowIndex G) (F K : TestForm G) (b : G),
      evaluateSeries (h.rows.regular.connection τ) (wordAction α d) (coefficientLift α d p) (mulRaw l r) (i.1.test F) (i.2.test K) b =
      evaluateSeries (h.rows.regular.connection τ) (wordAction α d) (coefficientLift α d p) l' (i.1.test F) (i.2.test K) b)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ j : ℕ in atTop,
      ∀ (hδ : 0 < (1:ℝ)/((j:ℝ)+1)) [Fintype (RowSample G n hδ)], ∀ τ : Icc (0:ℝ) 1,
        domNorm (seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p l *
          seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p r -
          seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p l') ≤
          ε + 4*(Fintype.card d : ℝ)^2 * Real.exp (γ*n) * Real.exp (-c*(n:ℝ)^2) := by
  have hweight := pathWeight_ge_one (G:=G) (κ₀/12) ζ n (by linarith [h.moment]) h.degree
  have hpl : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p := by
    exact (map_mul (coefficientLift α d) p p).symm.trans (congrArg (coefficientLift α d) hp)
  filter_upwards [h.sample_product_error hS₁ hS₂ hl hr hqL hqR hball hε] with j hj hδ hfinite τ
  have haL : absoluteSum (h.rows.regular.connection τ) wt p s₀ (radius n) none l ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.absolute hS₁ hqL τ).1
  have haR : absoluteSum (h.rows.regular.connection τ) wt p s₀ (radius n) none r ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.absolute hS₂ hqR τ).1
  have ha' : absoluteSum (h.rows.regular.connection τ) wt p s₀ (radius n) none l' ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.absolute hS' hq' τ).1
  have hp' := sampledWordProduct_integral_eq_of_tests R τ p s₀ (radius n) dist (κ₀/12) ζ n hl hr hqL hqR haL haR
    (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point hpl huL huR hweight l' hl' hq' ha' hu' (he τ) RowSample.cell_measurable RowSample.disjoint
  simpa only [hp',seriesSample] using hj hδ τ

end Novikov.PathCalculus.KernelControl
