module

public import Novikov.PathSampling
public import Novikov.RetainedRows

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory Set Function Gr
open scoped ENNReal Topology

variable {G : Type*} [Group G]

theorem SmoothedWord.rowCoefficient_extension (w : SmoothedWord G)
    (C : ChartConnection G) (k : RowLabel G) (J : w.Monomial) :
    ∃ F : (Fin k.1 → ℝ) → ℝ, Continuous F ∧
      ∀ v : OpenCuts k.1, F v = w.rowCoefficient C ⟨k,v⟩ J := by
  by_cases h : Nonempty (OpenCuts k.1)
  · let i : RowIndex G := ⟨k,h.some⟩
    let F : (Fin k.1 → ℝ) → ℝ := fun v => w.sign i *
      (C.D^[w.outer] (w.outputColumn C i J)) k.1 k.2.1.val (cutCoordinates v) i.monomial
    have hd := iterate_D_smooth C (w.outputColumn_smooth C i J) w.outer
    refine ⟨F,continuous_const.mul (CD_cutCoordinates (n := k.1) (hd k.1 k.2.1.val i.monomial)).continuous,?_⟩
    intro v
    dsimp only [F]
    rw [SmoothedWord.rowCoefficient,SmoothedWord.outputColumn,SmoothedWord.outputColumn,
      w.basisInput_eq (i := ⟨k,v⟩) (j := i) rfl J]
    rfl
  · exact ⟨0,continuous_const,fun v => (h ⟨v⟩).elim⟩

theorem SmoothedWord.weightedRowCoefficient_extension (w : SmoothedWord G)
    (C : ChartConnection G) (κ ζ : ℝ) (n : ℕ) (dist : G → G → ℝ)
    (k : RowLabel G) (J : w.Monomial) :
    ∃ F : (Fin k.1 → ℝ) → ℝ, Continuous F ∧ ∀ v : OpenCuts k.1,
      F v = w.weightedRowCoefficient C (RowIndex.weight κ ζ n (pathVariation dist)) ⟨k,v⟩ J := by
  obtain ⟨F,hF,he⟩ := w.rowCoefficient_extension C k J
  let w₀ := Real.exp (κ * labelsVariation dist k.2.1.val) * (ζ*n)^k.2.2.card
  let w₁ := RowIndex.weight κ ζ n (pathVariation dist) (w.output J)
  refine ⟨fun v => F v * w₁ / w₀,(hF.mul continuous_const).div_const _,?_⟩
  intro v
  change F v * w₁ / w₀ = _
  rw [he v,SmoothedWord.weightedRowCoefficient,pathWeight_label dist κ ζ n ⟨k,v⟩]

theorem SmoothedWord.weightedRows_uniformOscillation (w : SmoothedWord G)
    (C : ChartConnection G) (κ ζ : ℝ) (n : ℕ) (d : G → G → ℝ)
    (k : RowLabel G) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ v u : OpenCuts k.1, dist v.val u.val < δ →
      ((w.weightedRows C (RowIndex.weight κ ζ n (pathVariation d)) ⟨k,v⟩) -
        (w.weightedRows C (RowIndex.weight κ ζ n (pathVariation d)) ⟨k,u⟩)).variation univ ≤ ENNReal.ofReal ε := by
  classical
  choose F hF he using fun J : w.Monomial => w.weightedRowCoefficient_extension C κ ζ n d k J
  let H : (Fin k.1 → ℝ) → (w.Monomial → ℝ) := fun v J => F J v
  have hH : Continuous H := continuous_pi hF
  let a : ℝ := ε / ((Fintype.card w.Monomial : ℝ)+1)
  have ha : 0 < a := by positivity
  obtain ⟨δ,hδ,hctrl⟩ := (Metric.uniformContinuousOn_iff.mp ((closedCuts_compact k.1).uniformContinuousOn_of_continuous hH.continuousOn)) a ha
  refine ⟨δ,hδ,?_⟩
  intro v u hdist
  have hvu := hctrl v.val (interior_closedCuts _ v.property) u.val (interior_closedCuts _ u.property) hdist
  refine (Sampling.atomicRow_variation_sub w.output _ _).trans ?_
  simp only [Real.enorm_eq_ofReal_abs, ← he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ J : w.Monomial, a := by
      refine Finset.sum_le_sum fun J _ => ?_
      have ht := (dist_le_pi_dist (H v) (H u) J).trans_lt hvu
      simpa [H,Real.dist_eq] using ht.le
    _ = (Fintype.card w.Monomial : ℝ) * a := by simp
    _ ≤ ε := by
      dsimp [a]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith

end Novikov.PathCalculus
