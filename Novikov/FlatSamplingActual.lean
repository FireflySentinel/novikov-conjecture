module

public import Novikov.ConstantSamples
public import Novikov.FlatSampleRange

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory MeasureTheory.VectorMeasure Set Matrix Function Sampling
open scoped ENNReal

variable {G : Type*} [SeminormedGroup G] {n : ℕ} {δ : ℝ} (hδ : 0 < δ)

def constantEvaluationRow (weight : RowIndex G → ℝ) (g : G) (i : RowIndex G) :
    VectorMeasure (RowIndex G) ℝ := by
  classical
  exact if i.monomial = ∅ then VectorMeasure.dirac (constantRow g) (weight (constantRow g)/weight i) else 0

theorem constantRow_retained_iff (g : G) : constantRow g ∈ retainRows G n ↔ g ∈ Metric.closedBall (1:G) ((n:ℝ)^2) := by
  rw [mem_retainRows]
  simp [retainedLabels,constantRow,labelsVariation]

namespace RowSample

variable [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)]

def sampledConstantEvaluation (weight : RowIndex G → ℝ) (g : G) :
    Matrix (RowSample G n hδ) (RowSample G n hδ) ℝ :=
  cellSample cell point (constantEvaluationRow weight g)

omit [Fintype (RowSample G n hδ)] in
theorem sampledConstantEvaluation_retained (weight : RowIndex G → ℝ)
    (g : Metric.closedBall (1:G) ((n:ℝ)^2)) :
    sampledConstantEvaluation hδ weight g.val = flatScalarSample (fun i : RowSample G n hδ => (point i).monomial = ∅)
      (fun i => weight (point i)) (constantSample hδ g) := by
  classical
  ext i j
  simp only [sampledConstantEvaluation,cellSample,constantEvaluationRow,flatScalarSample,Matrix.of_apply,point_constantSample]
  by_cases hm : (point i).monomial = ∅
  · rw [ite_eq_left hm]
    by_cases hj : j = constantSample hδ g
    · subst j
      have hmem : constantRow g.val ∈ cell (constantSample hδ g) := by simp [constantSample_singleton]
      rw [VectorMeasure.dirac_apply_of_mem (cell_measurable _) hmem]
      simp [hm]
    · have hmem : constantRow g.val ∈ cell (constantSample hδ g) := by simp [constantSample_singleton]
      have hnot : constantRow g.val ∉ cell j := fun he =>
        Set.disjoint_left.mp (RowSample.disjoint hj) he hmem
      rw [VectorMeasure.dirac_apply_of_notMem hnot]
      simp [hj]
  · simp [hm]

omit [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)] in
theorem sampledConstantEvaluation_outside (weight : RowIndex G → ℝ) (g : G)
    (hg : g ∉ Metric.closedBall (1:G) ((n:ℝ)^2)) : sampledConstantEvaluation (n := n) hδ weight g=0 := by
  classical
  ext i j
  have hnot : constantRow g ∉ cell j := fun h => hg ((constantRow_retained_iff g).mp (cell_subset _ h))
  simp only [sampledConstantEvaluation,cellSample,constantEvaluationRow,Matrix.of_apply,Matrix.zero_apply]
  split_ifs <;> simp [hnot]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R]

def actualSampleRxy (weight : RowIndex G → ℝ) (J : R) (c : G → R) :
    Matrix (RowSample G n hδ × RowSample G n hδ) (RowSample G n hδ × RowSample G n hδ) R :=
  ∑' g : G, ∑' h : G, pairedTensor
    (sampledConstantEvaluation hδ weight g) (sampledConstantEvaluation hδ weight h) (sharp J (c h)*c g)

theorem actualSampleRxy_eq (weight : RowIndex G → ℝ) (J : R) (c : G → R)
    [Fintype (Metric.closedBall (1:G) ((n:ℝ)^2))] :
    actualSampleRxy hδ weight J c =
    sampledFlatR (fun i : RowSample G n hδ => (point i).monomial = ∅)
      (fun i => weight (point i)) J (extendColumnCoefficients (constantEmbedding hδ) (fun g => c g.val)) := by
  classical
  let B := Metric.closedBall (1:G) ((n:ℝ)^2)
  let L : Finset G := B.toFinset
  let e := constantEmbedding (G := G) (n := n) hδ
  let C := extendColumnCoefficients e (fun g => c g.val)
  let T (g h : G) := pairedTensor (sampledConstantEvaluation (n := n) hδ weight g) (sampledConstantEvaluation (n := n) hδ weight h) (sharp J (c h)*c g)
  have hleft (g h : G) (hg : g ∉ L) : T g h=0 := by
    have hg' : g ∉ B := by simpa [L] using hg
    dsimp only [T]
    rw [sampledConstantEvaluation_outside hδ weight g hg']
    ext i j
    simp [pairedTensor]
  have hright (g h : G) (hh : h ∉ L) : T g h=0 := by
    have hh' : h ∉ B := by simpa [L] using hh
    dsimp only [T]
    rw [sampledConstantEvaluation_outside hδ weight h hh']
    ext i j
    simp [pairedTensor]
  let F (i j : RowSample G n hδ) := pairedTensor
    (flatScalarSample (fun k : RowSample G n hδ => (point k).monomial=∅) (fun k => weight (point k)) i)
    (flatScalarSample (fun k : RowSample G n hδ => (point k).monomial=∅) (fun k => weight (point k)) j)
    (sharp J (C j)*C i)
  have hF (g h : B) : T g.val h.val=F (e g) (e h) := by
    simp only [T,F,C,extendColumnCoefficients_at]
    rw [sampledConstantEvaluation_retained,sampledConstantEvaluation_retained]
    rfl
  have hFL (i j : RowSample G n hδ) (hi : i ∉ Set.range e) : F i j=0 := by
    ext x y
    simp [F,C,extendColumnCoefficients_outside _ _ hi,pairedTensor]
  have hFR (i j : RowSample G n hδ) (hj : j ∉ Set.range e) : F i j=0 := by
    ext x y
    simp [F,C,extendColumnCoefficients_outside _ _ hj,sharp,pairedTensor]
  change (∑' g : G, ∑' h : G, T g h) = ∑ i, ∑ j, F i j
  calc
    _ = ∑ g ∈ L, ∑ h ∈ L, T g h := by
      rw [tsum_eq_sum (s := L) (fun g hg => by
        have hh (h : G) : T g h = 0 := hleft g h hg
        simp [hh])]
      refine Finset.sum_congr rfl fun g _ => ?_
      exact tsum_eq_sum (s := L) (fun h hh => hright g h hh)
    _ = ∑ g : B, ∑ h : B, T g.val h.val := by
      simp_rw [Finset.sum_subtype L (fun x => Set.mem_toFinset (s := B))]
    _ = ∑ i ∈ Finset.univ.map e, ∑ j ∈ Finset.univ.map e, F i j := by
      simp only [Finset.sum_map]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => hF g h
    _ = ∑ i, ∑ j, F i j := by
      have hnot (x : RowSample G n hδ) (hx : x ∉ Finset.univ.map e) : x ∉ Set.range e := by
        rintro ⟨b,rfl⟩
        exact hx (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩)
      calc
        _ = ∑ i ∈ Finset.univ.map e, ∑ j, F i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          exact hFR i j (hnot j hj)
        _ = _ := by
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          exact Finset.sum_eq_zero fun j _ => hFL i j (hnot i hi)

end RowSample

end Novikov.PathCalculus
