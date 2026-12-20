module

public import Novikov.Curvature.ConnectionContinuity
public import Novikov.ScaledConnection
public import Novikov.RowCoefficientExtension
public import Novikov.RowPartition

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set MeasureTheory
open scoped ENNReal Topology

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

omit [PseudoMetricSpace G] [DecidableEq G] in
theorem ChartConnection.eq_of_coeff (C D : ChartConnection G) (h : C.coeff = D.coeff) : C=D := by
  cases C
  cases D
  cases h
  rfl

theorem curvatureConnection_scaled (p : CurvatureParameters G) (τ : Icc (0:ℝ) 1) :
    p.connection τ = (p.connection ⟨1,by norm_num⟩).scaled τ.val := by
  apply ChartConnection.eq_of_coeff
  funext n b v i
  exact p.coeff_tau τ n b v i

theorem SmoothedWord.curvatureWeightedRowCoefficient_extension (w : SmoothedWord G)
    (p : CurvatureParameters G) (κ ζ : ℝ) (N : ℕ) (k : RowLabel G) (J : w.Monomial) :
    ∃ F : ℝ × (Fin k.1→ℝ) → ℝ, Continuous F ∧ ∀ (τ : Icc (0:ℝ) 1) (v : OpenCuts k.1),
      F (τ.val,v) = w.weightedRowCoefficient (p.connection τ) (RowIndex.weight κ ζ N (pathVariation dist)) ⟨k,v⟩ J := by
  obtain ⟨F,hF,he⟩ := w.scaledWeightedRowCoefficient_jointExtension (p.connection ⟨1,by norm_num⟩) κ ζ N dist k J
  refine ⟨F,hF,?_⟩
  intro τ v
  rw [he τ.val v,curvatureConnection_scaled p τ]

theorem SmoothedWord.curvatureWeightedRows_uniformOscillation (w : SmoothedWord G)
    (p : CurvatureParameters G) (κ ζ : ℝ) (N : ℕ) (k : RowLabel G) (ε : ℝ) (hε : 0<ε) :
    ∃ δ > 0, ∀ (τ : Icc (0:ℝ) 1) (v u : OpenCuts k.1), dist v.val u.val < δ →
      ((w.weightedRows (p.connection τ) (RowIndex.weight κ ζ N (pathVariation dist)) ⟨k,v⟩) -
        (w.weightedRows (p.connection τ) (RowIndex.weight κ ζ N (pathVariation dist)) ⟨k,u⟩)).variation univ ≤ ENNReal.ofReal ε := by
  classical
  choose F hF he using fun J : w.Monomial => w.curvatureWeightedRowCoefficient_extension p κ ζ N k J
  let H : ℝ × (Fin k.1→ℝ) → (w.Monomial → ℝ) := fun z J => F J z
  have hH : Continuous H := continuous_pi hF
  let a : ℝ := ε / ((Fintype.card w.Monomial : ℝ)+1)
  have ha : 0 < a := by positivity
  obtain ⟨δ,hδ,hctrl⟩ := (Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).prod (closedCuts_compact k.1)).uniformContinuousOn_of_continuous hH.continuousOn)) a ha
  refine ⟨δ,hδ,?_⟩
  intro τ v u hdist
  have hd : dist (τ.val,v.val) (τ.val,u.val) < δ := by simpa [Prod.dist_eq] using hdist
  have hvu := hctrl (τ.val,v.val) ⟨τ.property,interior_closedCuts _ v.property⟩
    (τ.val,u.val) ⟨τ.property,interior_closedCuts _ u.property⟩ hd
  refine (Sampling.atomicRow_variation_sub w.output _ _).trans ?_
  simp only [Real.enorm_eq_ofReal_abs,← he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ J : w.Monomial, a := by
      refine Finset.sum_le_sum fun J _ => ?_
      have ht := (dist_le_pi_dist (H (τ.val,v.val)) (H (τ.val,u.val)) J).trans_lt hvu
      simpa [H,Real.dist_eq] using ht.le
    _ = (Fintype.card w.Monomial : ℝ)*a := by simp
    _ ≤ ε := by
      dsimp [a]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith


section CommonMesh

variable {H : Type*} [SeminormedGroup H] [DecidableEq H]

theorem exists_common_word_rowSample_oscillation {W : Type*} [Fintype W] (words : W → SmoothedWord H)
    (p : CurvatureParameters H) (κ ζ : ℝ) (n : ℕ)
    (hball : (Metric.closedBall (1:H) ((n:ℝ)^2)).Finite) (ε : ℝ) (hε : 0<ε) :
    ∃ (δ : ℝ) (hδ : 0<δ), ∀ (w : W) (τ : Icc (0:ℝ) 1) (i : RowSample H n hδ)
      (x y : RowIndex H), x ∈ RowSample.cell i → y ∈ RowSample.cell i →
      (((words w).weightedRows (p.connection τ) (RowIndex.weight κ ζ n (pathVariation dist)) x) -
        ((words w).weightedRows (p.connection τ) (RowIndex.weight κ ζ n (pathVariation dist)) y)).variation univ ≤ ENNReal.ofReal ε := by
  classical
  let B := (retainedLabels H n)
  let _ : Fintype B := (retainedLabels_finite hball).fintype
  have hchoice (a : W × B) := (words a.1).curvatureWeightedRows_uniformOscillation p κ ζ n a.2.val ε hε
  choose d hd hctrl using hchoice
  have hcommon (s : Finset (W×B)) : ∃ δ > 0, ∀ a ∈ s, δ ≤ d a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert b s _hb ih =>
      obtain ⟨δ,hδ,hδs⟩ := ih
      refine ⟨min (d b) δ,lt_min (hd b) hδ,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hδs a ha)
  obtain ⟨δ,hδ,hδall⟩ := hcommon Finset.univ
  refine ⟨δ,hδ,?_⟩
  intro w τ i x y hx hy
  obtain ⟨v,u,rfl,rfl,hdist⟩ := RowSample.cell_diameter i hx hy
  exact hctrl (w,i.1) τ v u (hdist.trans_le (hδall (w,i.1) (Finset.mem_univ _)))

end CommonMesh

end Novikov.PathCalculus
