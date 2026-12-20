module

public import Novikov.AffineChartOperators
public import Novikov.PathSampling

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Function Gr
open scoped Classical

variable {G : Type*} [Group G] {n : ℕ}

omit [Group G] in
theorem AffineRegular.chart_expansion {f : ChartFamily G} (hf : AffineRegular f) (c : Chart G n)
    (hc : Chart.Regular c.cuts) :
    f n c.labels (cutCoordinates c.cuts) = ∑ J : Finset (Fin c.path.jumps.card),
      (RowIndex.ofPath c.path J).eval f • basisMonomial (J.map (c.survivor hc).toEmbedding) := by
  let e := c.survivor hc
  have he := hf.affine n c.path.jumps.card c.labels (Chart.canonical c.path).labels e (Chart.chamber c.cuts)
    (Chart.chamber_open _) (fun v hv => ⟨hv.1.monotone,fun i => (hv.2 i).1.le⟩)
    (fun v hv hp hq => by
      ext t
      exact Chart.chamber_same_path c hc v hv hp hq t)
    c.cuts hc.mem_chamber
  rw [Gr.pull,← cutCoordinates_comp,show c.cuts ∘ e = (Chart.canonical c.path).cuts from funext (c.survivor_eq hc)] at he
  rw [he]
  ext I
  rw [Gr.sum_apply]
  by_cases hI : ∃ J : Finset (Fin c.path.jumps.card), axesMonomial (J.map e.toEmbedding)=I
  · obtain ⟨J,rfl⟩ := hI
    change Gr.push (cutReindex e) (f _ _ _) (axesMonomial (J.map e.toEmbedding)) = _
    rw [← cutReindex_axis_image,push_cutReindex_image,cutReindex_axis_image,Finset.sum_eq_single J]
    · simp only [Gr.smul_apply,basisMonomial,e,ite_true,smul_eq_mul,mul_one]
      rfl
    · intro L _ hL
      simp only [Gr.smul_apply,basisMonomial,smul_eq_mul]
      rw [ite_eq_right (fun h => hL ((Finset.map_injective _ (axesMonomial_inj h)).symm)),mul_zero]
    · simp
  · rw [Gr.push_apply]
    trans 0
    · apply Finset.sum_eq_zero
      intro J hJ
      apply hf.finite.1
      intro hsub
      have hK := Finset.mem_powerset.mpr hsub
      rw [axes_powerset] at hK
      obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hK
      apply hI
      exact ⟨K,by rw [← cutReindex_axis_image,(Gr.Reidx.mem_lifts.mp hJ).2]⟩
    · symm
      apply Finset.sum_eq_zero
      intro J _
      simp only [Gr.smul_apply,basisMonomial,smul_eq_mul]
      rw [ite_eq_right (fun h => hI ⟨J,h.symm⟩),mul_zero]

namespace FullChart

theorem eval_terminal_affine (C : ChartConnection G) (c : FullChart G)
    (l : List (SingleLetter G)) (hc : Chart.Regular (c.terminal l).2.cuts)
    (p : Path G) (he : (c.terminal l).2.path = p)
    (f : ChartFamily G) (hf : AffineRegular f) :
    c.eval (applySingleWord C l f) =
      ∑ J : Finset (Fin p.jumps.card), (RowIndex.ofPath p J).eval f •
        c.eval (applySingleWord C l (constantForm ((c.terminal l).liftedBasis p J))) := by
  subst p
  rw [eval_trace]
  have ht : (c.terminal l).eval f =
      ∑ J : Finset (Fin (c.terminal l).2.path.jumps.card),
        (RowIndex.ofPath (c.terminal l).2.path J).eval f •
          (c.terminal l).liftedBasis (c.terminal l).2.path J := by
    simp only [liftedBasis_eq _ hc]
    exact hf.chart_expansion (c.terminal l).2 hc
  rw [ht,map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [eval_trace,map_smul]
  rfl

end FullChart

namespace SmoothedWord

variable (w : SmoothedWord G)

theorem affineChartExpansion (C : ChartConnection G) (i : RowIndex G) (f : ChartFamily G)
    (hf : AffineRegular f) (hw : w.valid) :
    onChart i.chart.labels (applySingleWord C w.letters f)
      (combineCharts (fun J => (w.output J).eval f) (w.outputColumn C i)) := by
  intro v I _
  let j : RowIndex G := ⟨i.1,v⟩
  have H := FullChart.eval_terminal_affine C j.full w.letters
    (FullChart.terminal_regular j.strict _ hw.1 (by linarith [w.time]) hw.2) w.path (w.terminal_eq j) f hf
  have h (J : w.Monomial) :
      (j.full.terminal w.letters).liftedBasis w.path J =
      (i.full.terminal w.letters).liftedBasis w.path J :=
    FullChart.terminal_liftedBasis (c := j.full) (d := i.full) rfl _ (by linarith [w.time]) _ _
  simp only [h] at H
  exact congrArg (fun a : Gr ℝ => a I) H

theorem evaluateAffine (C : ChartConnection G) (i : RowIndex G) (f : ChartFamily G)
    (hf : AffineRegular f) (hw : w.valid) :
    i.eval (w.operator C f) = ∑ J : w.Monomial, w.rowCoefficient C i J * (w.output J).eval f := by
  have h := ((w.affineChartExpansion C i f hf hw).iterate C w.outer) i.2 i.monomial i.monomial_axes
  rw [iterate_D_combineCharts C _ _ (w.outputColumn_smooth C i)] at h
  rw [operator,w.eval_sign]
  unfold RowIndex.eval
  erw [h]
  rw [combineCharts,Gr.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Gr.smul_apply,smul_eq_mul,rowCoefficient,RowIndex.eval,RowIndex.chart,labelChart]
  ring

theorem compose_evaluate (v : SmoothedWord G) (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (i : RowIndex G) (f : TestForm G) (hw : w.valid) (hv : v.valid) :
    i.eval (w.operator (R.connection τ) (v.operator (R.connection τ) f.charts)) =
      ∑ J : w.Monomial, ∑ K : v.Monomial,
        w.rowCoefficient (R.connection τ) i J * v.rowCoefficient (R.connection τ) (w.output J) K *
          (v.output K).eval f.charts := by
  rw [w.evaluateAffine _ _ _ ((AffineRegular.testForm f).smoothedWord R τ v) hw]
  apply Finset.sum_congr rfl
  intro J _
  rw [v.evaluate _ _ _ hv,Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ => (mul_assoc _ _ _).symm

theorem compose_weighted_evaluate (v : SmoothedWord G) (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (i : RowIndex G) (f : TestForm G) (hw : w.valid) (hv : v.valid)
    (weight : RowIndex G → ℝ) (hwt : ∀ x, weight x ≠ 0) :
    i.eval (w.operator (R.connection τ) (v.operator (R.connection τ) f.charts)) / weight i =
      ∑ J : w.Monomial, ∑ K : v.Monomial,
        w.weightedRowCoefficient (R.connection τ) weight i J *
          v.weightedRowCoefficient (R.connection τ) weight (w.output J) K *
          ((v.output K).eval f.charts / weight (v.output K)) := by
  rw [w.compose_evaluate v R τ i f hw hv,Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun K _ => ?_
  unfold weightedRowCoefficient
  field_simp [hwt i,hwt (w.output J),hwt (v.output K)]

end SmoothedWord

end Novikov.PathCalculus
