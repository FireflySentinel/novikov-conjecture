module

public import Novikov.CurvatureRowContinuity
public import Novikov.SeriesSample

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling Set Function Filter MeasureTheory IntegratedWords
open scoped Classical Matrix.Norms.Operator Topology ENNReal

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

namespace SmoothedWord

theorem curvatureWeightedRowCoefficient_continuous (w : SmoothedWord G) (p : CurvatureParameters G)
    (κ ζ : ℝ) (n : ℕ) (i : RowIndex G) (J : w.Monomial) :
    Continuous (fun τ : Icc (0:ℝ) 1 => w.weightedRowCoefficient (p.connection τ)
      (RowIndex.weight κ ζ n (pathVariation dist)) i J) := by
  obtain ⟨F,hF,he⟩ := w.curvatureWeightedRowCoefficient_extension p κ ζ n i.1 J
  have h : Continuous (fun τ : Icc (0:ℝ) 1 => F (τ.val,i.2.val)) :=
    hF.comp ((continuous_subtype_val : Continuous (fun τ : Icc (0:ℝ) 1 => τ.val)).prodMk continuous_const)
  refine h.congr ?_
  intro τ
  exact he τ i.2

theorem curvatureWeightedRows_continuous_eval (w : SmoothedWord G) (p : CurvatureParameters G)
    (κ ζ : ℝ) (n : ℕ) (i : RowIndex G) (E : Set (RowIndex G)) (hE : MeasurableSet E) :
    Continuous (fun τ : Icc (0:ℝ) 1 => w.weightedRows (p.connection τ)
      (RowIndex.weight κ ζ n (pathVariation dist)) i E) := by
  unfold weightedRows atomicRow
  simp only [_root_.sum_apply]
  apply continuous_finsetSum
  intro J _
  by_cases h : w.output J ∈ E
  · simp only [VectorMeasure.dirac_apply_of_mem hE h]
    exact w.curvatureWeightedRowCoefficient_continuous p κ ζ n i J
  · simp only [VectorMeasure.dirac_apply_of_notMem h]
    exact continuous_const

end SmoothedWord

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] {X : Type*} [Fintype X] {N : ℕ} {l : RawSeries}

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

omit [Fintype X] in
theorem curvature_sampleTerm_continuous (p : CurvatureParameters G) (κ ζ : ℝ) (n : ℕ)
    (a : Matrix d d (CutAlgebra α)) (s : PositionField G N) (x : WordPoint G l)
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G) (hcell : ∀ j, MeasurableSet (cells j)) :
    Continuous (fun τ : Icc (0:ℝ) 1 => (sampleTerm x (p.connection τ)
      (RowIndex.weight κ ζ n (pathVariation dist)) a s cells points).value) := by
  classical
  by_cases hx : x.active
  · apply continuous_matrix
    intro i j
    simp only [sampleTerm,dite_eq_left hx,SampleSummand.value,sampledWord,pairedTensor,Matrix.of_apply,
      Matrix.smul_apply,smul_eq_mul,SmoothedWord.sampledRows,cellSample]
    exact ((continuous_const.mul ((x.side hx .x).curvatureWeightedRows_continuous_eval p κ ζ n (points i.1)
      (cells j.1) (hcell j.1))).mul ((x.side hx .y).curvatureWeightedRows_continuous_eval p κ ζ n (points j.2)
      (cells i.2) (hcell i.2))).smul continuous_const
  · simp only [sampleTerm,dite_eq_right hx]
    exact continuous_const

variable [Countable G]

theorem curvature_seriesSample_continuous (p : CurvatureParameters G) (κ ζ : ℝ) (n : ℕ)
    (a : Matrix d d (CutAlgebra α)) (s : PositionField G N) (r : ℝ)
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G) (hcell : ∀ j, MeasurableSet (cells j))
    (hd : Pairwise (Disjoint on cells)) (hl : IsAdmissible l) (hq : ∀ m,∀ q∈l m, NormalWord q.word)
    (hdist : ∀ g x y : G, dist (g*x) (g*y)=dist x y)
    (M : WordPoint G l → ℝ) (hM : Integrable M (wordMeasure G l))
    (hbound : ∀ᵐ x ∂wordMeasure G l, 0≤M x ∧ ∀ τ : Icc (0:ℝ) 1,
      absoluteTerm x (p.connection τ) (RowIndex.weight κ ζ n (pathVariation dist)) a s r none ≤ ENNReal.ofReal (M x)) :
    Continuous (fun τ : Icc (0:ℝ) 1 => seriesSample (p.connection τ)
      (RowIndex.weight κ ζ n (pathVariation dist)) s cells points a l) := by
  let F (τ : Icc (0:ℝ) 1) (x : WordPoint G l) := sampleTerm x (p.connection τ)
      (RowIndex.weight κ ζ n (pathVariation dist)) a s cells points
  have hMeas (τ : Icc (0:ℝ) 1) : AEStronglyMeasurable (fun x => (F τ x).value) (wordMeasure G l) :=
    sampleTerm_measurable (p.connection τ) _ s cells points a hl hq (p.connection_invariant hdist τ)
      (pathWeight_measurable dist κ ζ n) hcell
  have hM' : Integrable (fun x => (Fintype.card (X×X) : ℝ) * (Fintype.card d : ℝ)*M x) (wordMeasure G l) := hM.const_mul _
  change Continuous (fun τ => ∫ x, (F τ x).value ∂wordMeasure G l)
  rw [continuous_iff_continuousAt]
  intro τ
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun x => (Fintype.card (X×X) : ℝ) * (Fintype.card d : ℝ)*M x)
  · exact Eventually.of_forall hMeas
  · exact Eventually.of_forall fun t => by
      filter_upwards [hbound] with x hx
      have hcost := (sampleCost_bound x (p.connection t) (RowIndex.weight κ ζ n (pathVariation dist)) a s r none cells points hcell hd).trans (hx.2 t)
      have hcost' : (F t x).weight ≤ M x := (ENNReal.ofReal_le_ofReal_iff hx.1).mp hcost
      have hv := (opNorm_le_card_domNorm (F t x).value).trans (mul_le_mul_of_nonneg_left
        ((F t x).value_bound.trans (mul_le_mul_of_nonneg_left hcost' (by positivity))) (by positivity))
      simpa [mul_assoc] using hv
  · exact hM'
  · exact ae_of_all _ fun x => (curvature_sampleTerm_continuous p κ ζ n a s x cells points hcell).continuousAt

end Novikov.PathCalculus
