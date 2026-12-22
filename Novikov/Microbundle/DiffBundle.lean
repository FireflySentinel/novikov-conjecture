module

public import Novikov.Microbundle.AppendixA
public import Novikov.TopologicalBordism.Classifying.Smooth
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff

namespace Novikov

universe u

theorem contDiffOn_intervalIntegral_of_convex {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS : IsCompact S) (hSc : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)
    (k : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : ℝ × X → F), ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ S) →
      ContDiffOn ℝ k (fun x => ∫ t in (0 : ℝ)..1, f (t, x)) S := by
  have hslice : ∀ {F : Type u} [NormedAddCommGroup F] (f : ℝ × X → F),
      ContinuousOn f (Icc 0 1 ×ˢ S) → ∀ x ∈ S, IntervalIntegrable (fun t => f (t, x)) volume 0 1 := by
    intro F _ f hf x hx
    have h : ContinuousOn (fun t => f (t, x)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hx⟩
    exact h.intervalIntegrable
  induction k with
  | zero =>
    intro F _ _ _ f hf
    refine contDiffOn_zero.mpr (continuousOn_iff_continuous_domRestrict.mpr ?_)
    have hc : Continuous fun p : S × ℝ => f (projIcc 0 1 zero_le_one p.2, p.1.1) := by
      refine hf.continuousOn.comp_continuous ?_ fun p => ⟨(projIcc 0 1 zero_le_one p.2).2, p.1.2⟩
      exact (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst)
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (x : S) (t : ℝ) => f (projIcc 0 1 zero_le_one t, x.1)) hc 0 1).congr
      fun x => ?_
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [projIcc_of_mem _ ht]
  | succ k ih =>
    intro F _ _ _ f hf
    let D : ℝ × X → X →L[ℝ] F := fun p =>
      (fderivWithin ℝ f (Icc 0 1 ×ˢ S) p).comp (ContinuousLinearMap.inr ℝ ℝ X)
    have hT : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ S) := (uniqueDiffOn_Icc zero_lt_one).prod hSu
    have hD : ContDiffOn ℝ ∞ D (Icc 0 1 ×ˢ S) :=
      (hf.fderivWithin hT (by simp)).clm_comp contDiffOn_const
    have hder : ∀ x₀ ∈ S, HasFDerivWithinAt (fun x => ∫ t in (0 : ℝ)..1, f (t, x))
        (∫ t in (0 : ℝ)..1, D (t, x₀)) S x₀ := by
      intro x₀ hx₀
      rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod hS).uniformContinuousOn_of_continuous hD.continuousOn) c hc
      filter_upwards [inter_mem_nhdsWithin S (Metric.ball_mem_nhds x₀ hδ)] with x hx
      have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (t, x) - f (t, x₀) - D (t, x₀) (x - x₀)‖ ≤
          c * ‖x - x₀‖ := by
        intro t ht
        refine (hSc.inter (convex_ball x₀ δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (f := fun y => f (t, y)) (f' := fun y => D (t, y)) (fun y hy => ?_) (fun y hy => ?_)
          ⟨hx₀, Metric.mem_ball_self hδ⟩ hx
        · have h1 := ((hf.differentiableOn (by simp)) (t, y) ⟨ht, hy.1⟩).hasFDerivWithinAt
          have h2 : HasFDerivWithinAt (fun y : X => (t, y)) (ContinuousLinearMap.inr ℝ ℝ X)
              (S ∩ Metric.ball x₀ δ) y := (hasFDerivAt_prodMk_right t y).hasFDerivWithinAt
          exact h1.comp y h2 fun z hz => ⟨ht, hz.1⟩
        · rw [← dist_eq_norm]
          refine (hu (t, y) ⟨ht, hy.1⟩ (t, x₀) ⟨ht, hx₀⟩ ?_).le
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hy.2
      have hi := hslice f hf.continuousOn
      have hiD := hslice D hD.continuousOn x₀ hx₀
      have hiDv : IntervalIntegrable (fun t => D (t, x₀) (x - x₀)) volume 0 1 :=
        ⟨Integrable.apply_continuousLinearMap hiD.1 _, Integrable.apply_continuousLinearMap hiD.2 _⟩
      rw [ContinuousLinearMap.intervalIntegral_apply hiD,
        ← intervalIntegral.integral_sub (hi x hx.1) (hi x₀ hx₀),
        ← intervalIntegral.integral_sub ((hi x hx.1).sub (hi x₀ hx₀)) hiDv]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c * ‖x - x₀‖)
        fun t ht => hb t ?_).trans (by simp)
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hSu]
    exact ⟨fun x hx => (hder x hx).differentiableWithinAt, by simp,
      (ih D hD).congr fun x hx => (hder x hx).fderivWithin (hSu x hx)⟩

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

section Smooth

variable [FiniteDimensional ℝ F] [IsManifold I ∞ M]

def segmentIntegral (g : M → (Fin n → ℝ) → (Fin n → ℝ)) (q : ℝ × M × (Fin n → ℝ)) : (Fin n → ℝ) :=
  ∫ τ in (0 : ℝ)..1, fderiv ℝ (g q.2.1) ((τ * q.1) • q.2.2) q.2.2

theorem contMDiffAt_segmentIntegral {W : Set (M × (Fin n → ℝ))} (hW : IsOpen W) {g : M → (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun p => g p.1 p.2) W) (q₀ : ℝ × M × (Fin n → ℝ))
    (hq₀ : ∀ τ ∈ Icc (0 : ℝ) 1, (q₀.2.1, (τ * q₀.1) • q₀.2.2) ∈ W) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, Fin n → ℝ) ∞ (segmentIntegral g) q₀ := by
  obtain ⟨s₀, x₀, w₀⟩ := q₀
  let D : Set (ℝ × M × (Fin n → ℝ)) := {q | ∀ τ : unitInterval, (q.2.1, ((τ : ℝ) * q.1) • q.2.2) ∈ W}
  have hD : IsOpen D := by
    refine isOpen_forall_unitInterval (S := {p : unitInterval × (ℝ × M × (Fin n → ℝ)) |
      (p.2.2.1, ((p.1 : ℝ) * p.2.1) • p.2.2.2) ∈ W}) (hW.preimage ?_)
    exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp continuous_snd)).smul
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hq₀D : (s₀, x₀, w₀) ∈ D := fun τ => hq₀ τ τ.2
  set χ := extChartAt I x₀ with hχ
  set y₀ := χ x₀ with hy₀
  have hx₀ : x₀ ∈ χ.source := mem_extChartAt_source x₀
  have hy₀r : y₀ ∈ range I := extChartAt_target_subset_range x₀ (χ.map_source hx₀)
  let P : ℝ × F × (Fin n → ℝ) → ℝ × M × (Fin n → ℝ) := fun p => (p.1, χ.symm p.2.1, p.2.2)
  have hPc : ContinuousOn P {p | p.2.1 ∈ χ.target} :=
    continuous_fst.continuousOn.prodMk (((continuousOn_extChartAt_symm x₀).comp
      (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp).prodMk
      (continuous_snd.comp continuous_snd).continuousOn)
  have hnb : {p : ℝ × F × (Fin n → ℝ) | p.2.1 ∈ χ.target ∧ P p ∈ D} ∈
      𝓝[{p : ℝ × F × (Fin n → ℝ) | p.2.1 ∈ range I}] (s₀, y₀, w₀) := by
    have h1 : {p : ℝ × F × (Fin n → ℝ) | p.2.1 ∈ χ.target} ∈
        𝓝[{p : ℝ × F × (Fin n → ℝ) | p.2.1 ∈ range I}] (s₀, y₀, w₀) := by
      have hc : ContinuousWithinAt (fun p : ℝ × F × (Fin n → ℝ) => p.2.1)
          {p : ℝ × F × (Fin n → ℝ) | p.2.1 ∈ range I} (s₀, y₀, w₀) :=
        (continuous_fst.comp continuous_snd).continuousWithinAt
      exact hc.tendsto_nhdsWithin (t := range I) (fun p hp => hp)
        (extChartAt_target_mem_nhdsWithin x₀)
    have h2 : P (s₀, y₀, w₀) ∈ D := by
      change (s₀, χ.symm (χ x₀), w₀) ∈ D
      rw [χ.left_inv hx₀]; exact hq₀D
    have h3 := (hPc (s₀, y₀, w₀) (χ.map_source hx₀)).preimage_mem_nhdsWithin (hD.mem_nhds h2)
    exact inter_mem h1 (nhdsWithin_le_of_mem h1 h3)
  obtain ⟨ε, hε, hsub'⟩ := Metric.mem_nhdsWithin_iff.mp hnb
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε := ⟨ε / 2, by positivity, by linarith⟩
  have hsub : Metric.closedBall (s₀, y₀, w₀) δ ∩ {p : ℝ × F × (Fin n → ℝ) | p.2.1 ∈ range I} ⊆
      {p | p.2.1 ∈ χ.target ∧ P p ∈ D} :=
    (inter_subset_inter_left _ (Metric.closedBall_subset_ball hδε)).trans hsub'
  set T : Set F := range I ∩ Metric.closedBall y₀ δ with hT
  set S : Set (ℝ × F × (Fin n → ℝ)) := Metric.closedBall s₀ δ ×ˢ (T ×ˢ Metric.closedBall w₀ δ) with hS
  have hST : ∀ p ∈ S, p.2.1 ∈ χ.target ∧ P p ∈ D := by
    rintro ⟨s, y, w⟩ ⟨hs, hy, hw⟩
    refine hsub ⟨?_, hy.1⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le hs (max_le hy.2 hw)
  have hTc : IsCompact T := (isCompact_closedBall y₀ δ).inter_left I.isClosed_range
  have hTx : Convex ℝ T := I.convex_range.inter (convex_closedBall y₀ δ)
  have hTu : UniqueDiffOn ℝ T := by
    refine uniqueDiffOn_convex hTx ?_
    obtain ⟨z, hz, hzi⟩ := Metric.mem_closure_iff.mp (I.range_subset_closure_interior hy₀r) δ hδ
    refine ⟨z, mem_interior.mpr ⟨Metric.ball y₀ δ ∩ interior (range I), ?_,
      Metric.isOpen_ball.inter isOpen_interior, by rwa [Metric.mem_ball, dist_comm], hz⟩⟩
    exact fun a ha => ⟨interior_subset ha.2, Metric.ball_subset_closedBall ha.1⟩
  have hSc : IsCompact S := (isCompact_closedBall _ _).prod (hTc.prod (isCompact_closedBall _ _))
  have hSx : Convex ℝ S := (convex_closedBall _ _).prod (hTx.prod (convex_closedBall _ _))
  have hSu : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_convex (convex_closedBall _ _) ((Metric.nonempty_ball.mpr hδ).mono
      Metric.ball_subset_interior_closedBall)).prod
      (hTu.prod (uniqueDiffOn_convex (convex_closedBall _ _)
        ((Metric.nonempty_ball.mpr hδ).mono Metric.ball_subset_interior_closedBall)))
  have hTt : T ⊆ χ.target := fun y hy =>
    (hST (s₀, y, w₀) ⟨Metric.mem_closedBall_self hδ.le, hy,
      Metric.mem_closedBall_self hδ.le⟩).1
  set G : F × (Fin n → ℝ) → (Fin n → ℝ) := fun p => g (χ.symm p.1) p.2 with hG
  set Ω : Set (F × (Fin n → ℝ)) := {p | p.1 ∈ T ∧ (χ.symm p.1, p.2) ∈ W} with hΩ
  have hGs : ContDiffOn ℝ ∞ G Ω := by
    have h : ContMDiffOn 𝓘(ℝ, F × (Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ G Ω := by
      refine hg.comp (f := fun p : F × (Fin n → ℝ) => (χ.symm p.1, p.2)) ?_ fun p hp => hp.2
      refine ContMDiffOn.prodMk ?_ (ContinuousLinearMap.snd ℝ F (Fin n → ℝ)).contMDiff.contMDiffOn
      exact (contMDiffOn_extChartAt_symm (n := ∞) x₀).comp
        (ContinuousLinearMap.fst ℝ F (Fin n → ℝ)).contMDiff.contMDiffOn fun p hp => hTt hp.1
    exact h.contDiffOn
  have hΩu : UniqueDiffOn ℝ Ω := by
    have hc : ContinuousOn (fun p : F × (Fin n → ℝ) => (χ.symm p.1, p.2)) (T ×ˢ univ) :=
      ((continuousOn_extChartAt_symm x₀).comp continuous_fst.continuousOn
        fun p hp => hTt hp.1).prodMk continuous_snd.continuousOn
    obtain ⟨u, hu, e⟩ := continuousOn_iff'.mp hc W hW
    have eΩ : Ω = (T ×ˢ univ) ∩ u := by
      rw [inter_comm, ← e]
      ext p
      exact ⟨fun h => ⟨h.2, h.1, mem_univ _⟩, fun h => ⟨h.2.1, h.1⟩⟩
    rw [eΩ]
    exact (hTu.prod uniqueDiffOn_univ).inter hu
  set f : ℝ × (ℝ × F × (Fin n → ℝ)) → (Fin n → ℝ) := fun r =>
    fderivWithin ℝ G Ω (r.2.2.1, (r.1 * r.2.1) • r.2.2.2) (0, r.2.2.2) with hf
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, (p.2.1, (τ * p.1) • p.2.2) ∈ Ω := fun τ hτ p hp =>
    ⟨hp.2.1, (hST p hp).2 ⟨τ, hτ⟩⟩
  have hfs : ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ S) := by
    have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ G Ω) Ω := hGs.fderivWithin hΩu (by simp)
    have h2 : ContDiff ℝ ∞ fun r : ℝ × (ℝ × F × (Fin n → ℝ)) => (r.2.2.1, (r.1 * r.2.1) • r.2.2.2) :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).smul
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
    exact (h1.comp h2.contDiffOn fun r hr => hmem r.1 hr.1 r.2 hr.2).clm_apply
      (contDiff_const.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have hint : ContDiffOn ℝ ∞ (fun p => ∫ τ in (0 : ℝ)..1, f (τ, p)) S :=
    contDiffOn_infty.mpr fun k => contDiffOn_intervalIntegral_of_convex hSc hSx hSu k f hfs
  let φ : ℝ × M × (Fin n → ℝ) → ℝ × F × (Fin n → ℝ) := fun q => (q.1, χ q.2.1, q.2.2)
  let N : Set (ℝ × M × (Fin n → ℝ)) := Metric.closedBall s₀ δ ×ˢ
    ((χ.source ∩ χ ⁻¹' Metric.closedBall y₀ δ) ×ˢ Metric.closedBall w₀ δ)
  have hN : N ∈ 𝓝 (s₀, x₀, w₀) := by
    refine prod_mem_nhds (Metric.closedBall_mem_nhds _ hδ) (prod_mem_nhds (inter_mem ?_ ?_)
      (Metric.closedBall_mem_nhds _ hδ))
    · exact extChartAt_source_mem_nhds x₀
    · exact (continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hδ)
  have hφN : N ⊆ φ ⁻¹' S := fun q hq => ⟨hq.1, ⟨extChartAt_target_subset_range x₀
    (χ.map_source hq.2.1.1), hq.2.1.2⟩, hq.2.2⟩
  have heq : ∀ q ∈ N, segmentIntegral g q = ∫ τ in (0 : ℝ)..1, f (τ, φ q) := by
    intro q hq
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    have hx : χ.symm (χ q.2.1) = q.2.1 := χ.left_inv hq.2.1.1
    have hm : (χ q.2.1, (τ * q.1) • q.2.2) ∈ Ω := hmem τ hτ (φ q) (hφN hq)
    have h1 : HasFDerivWithinAt G (fderivWithin ℝ G Ω (χ q.2.1, (τ * q.1) • q.2.2)) Ω
        (χ q.2.1, (τ * q.1) • q.2.2) :=
      (hGs.differentiableOn (by simp) _ hm).hasFDerivWithinAt
    have h2 : HasFDerivAt (g q.2.1) ((fderivWithin ℝ G Ω (χ q.2.1, (τ * q.1) • q.2.2)).comp
        (ContinuousLinearMap.inr ℝ F (Fin n → ℝ))) ((τ * q.1) • q.2.2) := by
      have h3 := h1.comp_hasFDerivAt ((τ * q.1) • q.2.2)
        (hasFDerivAt_prodMk_right (χ q.2.1) ((τ * q.1) • q.2.2)) (by
          have ho : IsOpen {w : (Fin n → ℝ) | (q.2.1, w) ∈ W} := hW.preimage (Continuous.prodMk_right q.2.1)
          have hm' : (τ * q.1) • q.2.2 ∈ {w : (Fin n → ℝ) | (q.2.1, w) ∈ W} := by
            have := hm.2
            rwa [hx] at this
          filter_upwards [ho.mem_nhds hm'] with w hw
          exact ⟨hm.1, by rw [hx]; exact hw⟩)
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change g q.2.1 w = g (χ.symm (χ q.2.1)) w
      rw [hx]
    change fderiv ℝ (g q.2.1) ((τ * q.1) • q.2.2) q.2.2 =
      fderivWithin ℝ G Ω (χ q.2.1, (τ * q.1) • q.2.2) (0, q.2.2)
    rw [h2.fderiv]
    rfl
  have hφs : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ × F × (Fin n → ℝ)) ∞ φ (s₀, x₀, w₀) := by
    refine contMDiffAt_fst.prodMk_space (ContMDiffAt.prodMk_space ?_ ?_)
    · have h : ContMDiffAt I 𝓘(ℝ, F) ∞ χ x₀ := contMDiffAt_extChartAt
      exact h.comp (s₀, x₀, w₀) (contMDiffAt_fst.comp (s₀, x₀, w₀) contMDiffAt_snd)
    · exact contMDiffAt_snd.comp (s₀, x₀, w₀) contMDiffAt_snd
  have h1 := (hint (φ (s₀, x₀, w₀)) (hφN (mem_of_mem_nhds hN))).comp_contMDiffWithinAt
    (hφs.contMDiffWithinAt (s := N)) hφN
  refine (h1.contMDiffAt hN).congr_of_eventuallyEq ?_
  filter_upwards [hN] with q hq using heq q hq

theorem exists_smoothPartition_on [TopologicalSpace.MetrizableSpace M] {O : Set M}
    (hO : IsOpen O) {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x ∈ O, ∃ i, x ∈ U i) :
    ∃ ρ : ι → M → ℝ, (∀ i x, 0 ≤ ρ i x) ∧ (∀ i, ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ i) x) ∧
      (∀ x ∈ O, ∑ᶠ i, ρ i x = 1) ∧
      (∀ x ∈ O, ∃ N ∈ 𝓝 x, ∃ s : Finset ι, ∀ y ∈ N, ∀ i, ρ i y ≠ 0 → i ∈ s) ∧
      ∀ i, ∀ x ∈ O, x ∈ closure (support (ρ i)) → x ∈ U i := by
  classical
  let OM : TopologicalSpace.Opens M := ⟨O, hO⟩
  have : TopologicalSpace.MetrizableSpace OM :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace O)
  obtain ⟨σ, hσs, hσ0, hσf, hσ1, hσU⟩ := exists_smoothPartition_of_metrizable (I := I) (M := OM)
    (fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    fun x => hc x.1 x.2
  let ρ : ι → M → ℝ := fun i x => if h : x ∈ O then σ i ⟨x, h⟩ else 0
  have hρ : ∀ i (x : M) (h : x ∈ O), ρ i x = σ i ⟨x, h⟩ := fun i x h => dite_eq_left h
  refine ⟨ρ, fun i x => ?_, fun i x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun i x hx h => ?_⟩
  · by_cases h : x ∈ O
    · rw [hρ i x h]; exact hσ0 i _
    · simp only [ρ, dite_eq_right h, le_refl]
  · have h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : OM => ρ i y.1) ⟨x, hx⟩ :=
      (hσs i).contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y => hρ i y.1 y.2)
    exact contMDiffAt_subtype_iff.mp h
  · rw [← hσ1 ⟨x, hx⟩]
    exact finsum_congr fun i => hρ i x hx
  · obtain ⟨t, ht, hfin⟩ := hσf ⟨x, hx⟩
    refine ⟨Subtype.val '' t, hO.isOpenMap_subtype_val.image_mem_nhds ht, hfin.toFinset, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ i hi
    rw [hfin.mem_toFinset]
    refine ⟨y, ?_, hy⟩
    rwa [hρ i y.1 y.2] at hi
  · have hsub : support (ρ i) ⊆ Subtype.val '' support (σ i) := by
      intro y hy
      by_cases h : y ∈ O
      · refine ⟨⟨y, h⟩, ?_, rfl⟩
        rwa [mem_support, hρ i y h] at hy
      · exact absurd (dite_eq_right h) hy
    have h' : (⟨x, hx⟩ : OM) ∈ closure (support (σ i)) := closure_subtype.mpr (closure_mono hsub h)
    exact hσU i h'

end Smooth

namespace VectorBundleNeighborhood

variable {E : Type*} [TopologicalSpace E] [ChartedSpace (ModelProd H (Fin n → ℝ)) E]
  {ξ : TopologicalMicrobundle M E (Fin n → ℝ)} {B : Set M}
  (W : VectorBundleNeighborhood I ξ B)

def chartBase (φ : OpenPartialHomeomorph (M × (Fin n → ℝ)) E) : Set M := {x | (x, (0 : (Fin n → ℝ))) ∈ φ.source}

theorem isOpen_chartBase (φ : OpenPartialHomeomorph (M × (Fin n → ℝ)) E) : IsOpen (chartBase φ) :=
  φ.open_source.preimage (Continuous.prodMk_left _)

variable {φ ψ : OpenPartialHomeomorph (M × (Fin n → ℝ)) E} {x : M} {z : E}

include W

theorem source_eq (hφ : φ ∈ W.atlas) : φ.source = chartBase φ ×ˢ univ := by
  obtain ⟨U, -, -, hs, -⟩ := W.trivialization φ hφ
  have e : chartBase φ = U := by
    ext y
    unfold chartBase
    rw [mem_ofPred_eq, hs, mem_prod]
    exact and_iff_left (mem_univ _)
  rw [e, hs]

theorem chartBase_subset (hφ : φ ∈ W.atlas) : chartBase φ ⊆ B := by
  obtain ⟨U, -, hU, hs, -⟩ := W.trivialization φ hφ
  intro y hy
  unfold chartBase at hy
  rw [mem_ofPred_eq, hs] at hy
  exact hU hy.1

theorem mem_source (hφ : φ ∈ W.atlas) (hx : x ∈ chartBase φ) (v : (Fin n → ℝ)) : (x, v) ∈ φ.source := by
  rw [W.source_eq hφ]; exact ⟨hx, mem_univ _⟩

theorem chart_spec (hφ : φ ∈ W.atlas) (hx : x ∈ chartBase φ) (v : (Fin n → ℝ)) :
    φ (x, v) ∈ W.total ∧ ξ.projection (φ (x, v)) = x := by
  obtain ⟨U, -, -, -, ht, hp, -⟩ := W.trivialization φ hφ
  have hs := W.mem_source hφ hx v
  have h := φ.map_source hs
  rw [ht] at h
  exact ⟨h.1, hp _ hs⟩

theorem chart_zero (hφ : φ ∈ W.atlas) (hx : x ∈ chartBase φ) : φ (x, 0) = ξ.sectionMap x := by
  obtain ⟨U, -, -, hs, -, -, h0, -⟩ := W.trivialization φ hφ
  have h := W.mem_source hφ hx 0
  rw [hs] at h
  exact h0 x h.1

theorem isOpen_base : IsOpen B := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨φ, hφ, h⟩ := W.cover x hx
  exact ⟨chartBase φ, W.chartBase_subset hφ, isOpen_chartBase φ, h⟩

theorem proj_mem_base (hz : z ∈ W.total) : ξ.projection z ∈ B := W.total_subset hz

theorem mem_target (hφ : φ ∈ W.atlas) (hz : z ∈ W.total) (hx : ξ.projection z ∈ chartBase φ) :
    z ∈ φ.target := by
  obtain ⟨U, -, -, hs, ht, -⟩ := W.trivialization φ hφ
  rw [ht]
  have h := W.mem_source hφ hx 0
  rw [hs] at h
  exact ⟨hz, h.1⟩

def coord (φ : OpenPartialHomeomorph (M × (Fin n → ℝ)) E) (z : E) : (Fin n → ℝ) := (φ.symm z).2

theorem chart_coord (hφ : φ ∈ W.atlas) (hz : z ∈ W.total) (hx : ξ.projection z ∈ chartBase φ) :
    φ (ξ.projection z, coord φ z) = z := by
  have ht := W.mem_target hφ hz hx
  obtain ⟨U, -, -, -, -, hp, -⟩ := W.trivialization φ hφ
  have h1 : (φ.symm z).1 = ξ.projection z := by
    rw [← hp _ (φ.map_target ht), φ.right_inv ht]
  change φ (ξ.projection z, (φ.symm z).2) = z
  rw [← h1]
  exact φ.right_inv ht

theorem coord_chart (hφ : φ ∈ W.atlas) (hx : x ∈ chartBase φ) (v : (Fin n → ℝ)) : coord φ (φ (x, v)) = v := by
  unfold coord
  rw [φ.left_inv (W.mem_source hφ hx v)]

theorem coord_change (hφ : φ ∈ W.atlas) (hψ : ψ ∈ W.atlas) (hxφ : x ∈ chartBase φ)
    (hxψ : x ∈ chartBase ψ) :
    ∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), ∀ z ∈ W.total, ξ.projection z = x → coord ψ z = L (coord φ z) := by
  obtain ⟨L, hL⟩ := W.linear φ hφ ψ hψ x hxφ hxψ
  refine ⟨L, fun z hz hp => ?_⟩
  have h : φ (x, coord φ z) = z := by
    rw [← hp]; exact W.chart_coord hφ hz (hp.symm ▸ hxφ)
  have h' := hL (coord φ z)
  rw [h] at h'
  change (ψ.symm z).2 = _
  rw [h']

def pick (x : M) (hx : x ∈ B) : OpenPartialHomeomorph (M × (Fin n → ℝ)) E := (W.cover x hx).choose

theorem pick_mem (hx : x ∈ B) : W.pick x hx ∈ W.atlas := (W.cover x hx).choose_spec.1

theorem mem_chartBase_pick (hx : x ∈ B) : x ∈ chartBase (W.pick x hx) := (W.cover x hx).choose_spec.2

open Classical in
def scale (c : ℝ) (z : E) : E :=
  if h : ξ.projection z ∈ B then
    W.pick _ h (ξ.projection z, c • coord (W.pick _ h) z) else z

theorem scale_eq (hφ : φ ∈ W.atlas) (hz : z ∈ W.total) (hx : ξ.projection z ∈ chartBase φ)
    (c : ℝ) : W.scale c z = φ (ξ.projection z, c • coord φ z) := by
  have hb := W.proj_mem_base hz
  set ψ := W.pick _ hb with hψd
  have hψ : ψ ∈ W.atlas := W.pick_mem hb
  have hxψ : ξ.projection z ∈ chartBase ψ := W.mem_chartBase_pick hb
  have e : W.scale c z = ψ (ξ.projection z, c • coord ψ z) := dite_eq_left hb
  rw [e]
  obtain ⟨L, hL⟩ := W.coord_change hφ hψ hx hxψ
  have h1 := W.chart_spec hφ hx (c • coord φ z)
  have h2 := hL _ h1.1 h1.2
  rw [W.coord_chart hφ hx, map_smul, ← hL z hz rfl] at h2
  have h3 := W.chart_coord hψ h1.1 (h1.2.symm ▸ hxψ)
  rwa [h1.2, h2] at h3

theorem scale_spec (hz : z ∈ W.total) (c : ℝ) :
    W.scale c z ∈ W.total ∧ ξ.projection (W.scale c z) = ξ.projection z := by
  have hb := W.proj_mem_base hz
  rw [W.scale_eq (W.pick_mem hb) hz (W.mem_chartBase_pick hb)]
  exact W.chart_spec (W.pick_mem hb) (W.mem_chartBase_pick hb) _

theorem coord_scale (hφ : φ ∈ W.atlas) (hz : z ∈ W.total) (hx : ξ.projection z ∈ chartBase φ)
    (c : ℝ) : coord φ (W.scale c z) = c • coord φ z := by
  rw [W.scale_eq hφ hz hx, W.coord_chart hφ hx]

theorem scale_scale (hz : z ∈ W.total) (c d : ℝ) :
    W.scale c (W.scale d z) = W.scale (c * d) z := by
  have hb := W.proj_mem_base hz
  have hφ := W.pick_mem hb
  have hx := W.mem_chartBase_pick hb
  obtain ⟨h1, h2⟩ := W.scale_spec hz d
  rw [W.scale_eq hφ h1 (h2.symm ▸ hx), W.scale_eq hφ hz hx (c * d), h2,
    W.coord_scale hφ hz hx, smul_smul]

theorem scale_one (hz : z ∈ W.total) : W.scale 1 z = z := by
  have hb := W.proj_mem_base hz
  rw [W.scale_eq (W.pick_mem hb) hz (W.mem_chartBase_pick hb), one_smul]
  exact W.chart_coord (W.pick_mem hb) hz (W.mem_chartBase_pick hb)

theorem section_mem_total (hx : x ∈ B) : ξ.sectionMap x ∈ W.total := W.section_mem x hx

theorem coord_section (hφ : φ ∈ W.atlas) (hx : x ∈ chartBase φ) :
    coord φ (ξ.sectionMap x) = 0 := by
  rw [← W.chart_zero hφ hx, W.coord_chart hφ hx]

theorem scale_section (hx : x ∈ B) (c : ℝ) : W.scale c (ξ.sectionMap x) = ξ.sectionMap x := by
  have hφ := W.pick_mem hx
  have hxφ := W.mem_chartBase_pick hx
  have hp := ξ.projection_section x
  rw [W.scale_eq hφ (W.section_mem_total hx) (hp.symm ▸ hxφ), hp, W.coord_section hφ hxφ,
    smul_zero, W.chart_zero hφ hxφ]

theorem scale_zero (hz : z ∈ W.total) : W.scale 0 z = ξ.sectionMap (ξ.projection z) := by
  have hb := W.proj_mem_base hz
  rw [W.scale_eq (W.pick_mem hb) hz (W.mem_chartBase_pick hb), zero_smul,
    W.chart_zero (W.pick_mem hb) (W.mem_chartBase_pick hb)]

theorem contMDiffOn_chart (hφ : φ ∈ W.atlas) :
    ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ φ φ.source := by
  obtain ⟨U, -, -, -, -, -, -, h, -⟩ := W.trivialization φ hφ
  exact h

theorem contMDiffOn_chart_symm (hφ : φ ∈ W.atlas) :
    ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ φ.symm φ.target := by
  obtain ⟨U, -, -, -, -, -, -, -, h⟩ := W.trivialization φ hφ
  exact h

theorem contMDiffAt_coord (hφ : φ ∈ W.atlas) (hz : z ∈ φ.target) :
    ContMDiffAt (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ (coord φ) z :=
  contMDiffAt_snd.comp z ((W.contMDiffOn_chart_symm hφ).contMDiffAt (φ.open_target.mem_nhds hz))

theorem isOpen_proj_preimage (hξ : IsDiffMicrobundle I ξ) {U : Set M} (hU : IsOpen U) :
    IsOpen (W.total ∩ ξ.projection ⁻¹' U) := by
  have h : Continuous ξ.projection := hξ.contMDiff_projection.continuous
  exact W.isOpen_total.inter (hU.preimage h)

theorem contMDiffOn_scale (hξ : IsDiffMicrobundle I ξ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun p : ℝ × E => W.scale p.1 p.2) (univ ×ˢ W.total) := by
  rintro ⟨c, z⟩ ⟨-, hz⟩
  have hb := W.proj_mem_base hz
  set φ := W.pick _ hb with hφd
  have hφ : φ ∈ W.atlas := W.pick_mem hb
  have hx : ξ.projection z ∈ chartBase φ := W.mem_chartBase_pick hb
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (Prod.snd : ℝ × E → E) (c, z) := contMDiffAt_snd
  have hco := (W.contMDiffAt_coord hφ (W.mem_target hφ hz hx)).comp (c, z) hsnd
  have hpr : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) I ∞
      (fun p : ℝ × E => ξ.projection p.2) (c, z) :=
    (hξ.contMDiff_projection z).comp (c, z) hsnd
  have h := (W.contMDiffOn_chart hφ).contMDiffAt
    (φ.open_source.mem_nhds (W.mem_source hφ hx (c • coord φ z)))
  have hfst : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × E → ℝ) (c, z) := contMDiffAt_fst
  refine (ContMDiffAt.comp (c, z) (g := φ)
    (f := fun p : ℝ × E => (ξ.projection p.2, p.1 • coord φ p.2)) h
    (hpr.prodMk (hfst.smul hco))).congr_of_eventuallyEq ?_
  have ho := W.isOpen_proj_preimage hξ (isOpen_chartBase φ)
  filter_upwards [(ho.preimage continuous_snd).mem_nhds (x := (c, z)) ⟨hz, hx⟩] with p hp
  exact W.scale_eq hφ hp.1 hp.2 p.1

theorem exists_form [FiniteDimensional ℝ F] [IsManifold I ∞ M]
    [TopologicalSpace.MetrizableSpace M] (hξ : IsDiffMicrobundle I ξ) :
    ∃ Q : E → ℝ, (∀ z, 0 ≤ Q z) ∧ (∀ z ∈ W.total, ContMDiffAt (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, ℝ) ∞ Q z) ∧
      (∀ c, ∀ z ∈ W.total, Q (W.scale c z) = c ^ 2 * Q z) ∧
      ∀ x₀ ∈ B, ∃ φ ∈ W.atlas, x₀ ∈ chartBase φ ∧ ∃ N ∈ 𝓝 x₀, ∃ κ : ℝ, 0 < κ ∧
        ∀ z ∈ W.total, ξ.projection z ∈ N → κ * ‖coord φ z‖ ^ 2 ≤ Q z := by
  classical
  obtain ⟨ρ, hρ0, hρs, hρ1, hρf, hρU⟩ := exists_smoothPartition_on (I := I) W.isOpen_base
    (fun b : B => chartBase (W.pick b.1 b.2)) (fun b => isOpen_chartBase _)
    fun x hx => ⟨⟨x, hx⟩, W.mem_chartBase_pick hx⟩
  let q : B → E → ℝ := fun b z => ∑ j, coord (W.pick b.1 b.2) z j ^ 2
  have hq0 : ∀ b z, 0 ≤ q b z := fun b z => Finset.sum_nonneg fun j _ => sq_nonneg _
  let Q : E → ℝ := fun z => ∑ᶠ b : B, ρ b (ξ.projection z) * q b z
  have hfin : ∀ z ∈ W.total, (support fun b : B => ρ b (ξ.projection z) * q b z).Finite := by
    intro z hz
    obtain ⟨N, hN, s, hs⟩ := hρf _ (W.proj_mem_base hz)
    refine s.finite_toSet.subset fun b hb => ?_
    exact hs _ (mem_of_mem_nhds hN) b (left_ne_zero_of_mul hb)
  refine ⟨Q, fun z => finsum_nonneg fun b => mul_nonneg (hρ0 _ _) (hq0 _ _), fun z₀ hz₀ => ?_,
    fun c z hz => ?_, fun x₀ hx₀ => ?_⟩
  · have hb₀ := W.proj_mem_base hz₀
    obtain ⟨N, hN, s, hs⟩ := hρf _ hb₀
    have hp : Continuous ξ.projection := hξ.contMDiff_projection.continuous
    have heq : Q =ᶠ[𝓝 z₀] fun z => ∑ b ∈ s, ρ b (ξ.projection z) * q b z := by
      filter_upwards [hp.continuousAt.preimage_mem_nhds hN] with z hz
      exact finsum_eq_sum_of_support_subset _ fun b hb => hs _ hz b (left_ne_zero_of_mul hb)
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    refine ContMDiffAt.sum fun b _ => ?_
    by_cases hb : ξ.projection z₀ ∈ chartBase (W.pick b.1 b.2)
    · have hco := W.contMDiffAt_coord (W.pick_mem b.2) (W.mem_target (W.pick_mem b.2) hz₀ hb)
      refine ((hρs b _ hb₀).comp z₀ (hξ.contMDiff_projection z₀)).mul
        (ContMDiffAt.sum fun j _ => ?_)
      have hj := (contMDiffAt_pi_module_iff.mp hco) j
      exact (hj.mul hj).congr_of_eventuallyEq (Eventually.of_forall fun z => sq _)
    · have hn : ξ.projection z₀ ∉ closure (support (ρ b)) := fun h => hb (hρU b _ hb₀ h)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have ho : IsOpen (closure (support (ρ b)))ᶜ := isClosed_closure.isOpen_compl
      filter_upwards [(ho.preimage hp).mem_nhds hn] with z hz
      have h0 : ρ b (ξ.projection z) = 0 := by
        by_contra h
        exact hz (subset_closure h)
      change ρ b (ξ.projection z) * q b z = 0
      rw [h0, zero_mul]
  · obtain ⟨h1, h2⟩ := W.scale_spec hz c
    change ∑ᶠ b : B, ρ b (ξ.projection (W.scale c z)) * q b (W.scale c z) =
      c ^ 2 • ∑ᶠ b : B, ρ b (ξ.projection z) * q b z
    rw [smul_finsum]
    refine finsum_congr fun b => ?_
    rw [h2, smul_eq_mul]
    by_cases hρz : ρ b (ξ.projection z) = 0
    · rw [hρz, zero_mul, zero_mul, mul_zero]
    have hb : ξ.projection z ∈ chartBase (W.pick b.1 b.2) :=
      hρU b _ (W.proj_mem_base hz) (subset_closure hρz)
    have h3 : q b (W.scale c z) = c ^ 2 * q b z := by
      simp only [q, W.coord_scale (W.pick_mem b.2) hz hb, Pi.smul_apply, smul_eq_mul, mul_pow,
        Finset.mul_sum]
    rw [h3]
    ring
  · obtain ⟨b, hb⟩ : ∃ b : B, ρ b x₀ ≠ 0 := by
      by_contra h
      have h1 := hρ1 x₀ hx₀
      simp only [not_exists, not_not] at h
      simp only [h, finsum_zero, zero_ne_one] at h1
    have hbp : 0 < ρ b x₀ := (hρ0 _ _).lt_of_ne' hb
    have hbx : x₀ ∈ chartBase (W.pick b.1 b.2) := hρU b _ hx₀ (subset_closure hb)
    refine ⟨_, W.pick_mem b.2, hbx, {x | ρ b x₀ / 2 < ρ b x} ∩ chartBase (W.pick b.1 b.2),
      inter_mem ((hρs b _ hx₀).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith)))
        ((isOpen_chartBase _).mem_nhds hbx), ρ b x₀ / 2, by positivity, fun z hz hp => ?_⟩
    have h1 : ‖coord (W.pick b.1 b.2) z‖ ^ 2 ≤ q b z := by
      have h2 : ‖coord (W.pick b.1 b.2) z‖ ≤ √(q b z) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
        rw [Real.norm_eq_abs]
        refine Real.abs_le_sqrt ?_
        exact Finset.single_le_sum (f := fun j => coord (W.pick b.1 b.2) z j ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ j)
      calc ‖coord (W.pick b.1 b.2) z‖ ^ 2 ≤ √(q b z) ^ 2 := by gcongr
        _ = q b z := Real.sq_sqrt (hq0 _ _)
    calc ρ b x₀ / 2 * ‖coord (W.pick b.1 b.2) z‖ ^ 2 ≤ ρ b (ξ.projection z) * q b z :=
          mul_le_mul hp.1.le h1 (sq_nonneg _) (hρ0 _ _)
      _ ≤ Q z := single_le_finsum b (hfin z hz) fun b => mul_nonneg (hρ0 _ _) (hq0 _ _)

end VectorBundleNeighborhood

namespace VectorBundleNeighborhood

variable {E : Type*} [TopologicalSpace E] [ChartedSpace (ModelProd H (Fin n → ℝ)) E]
  {ξ : TopologicalMicrobundle M E (Fin n → ℝ)} {B B' : Set M}
  [FiniteDimensional ℝ F] [IsManifold I ∞ M] [TopologicalSpace.MetrizableSpace M]

theorem exists_radius (W : VectorBundleNeighborhood I ξ B)
    (W' : VectorBundleNeighborhood I ξ B') (hBB : B ⊆ B')
    (Q : E → ℝ) (hQ0 : ∀ z, 0 ≤ Q z)
    (hQ : ∀ x₀ ∈ B, ∃ φ ∈ W.atlas, x₀ ∈ chartBase φ ∧ ∃ N ∈ 𝓝 x₀, ∃ κ : ℝ, 0 < κ ∧
        ∀ z ∈ W.total, ξ.projection z ∈ N → κ * ‖coord φ z‖ ^ 2 ≤ Q z) :
    ∃ a : M → ℝ, (∀ x ∈ B, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ a x) ∧ (∀ x ∈ B, 0 ≤ a x) ∧
      ∀ z ∈ W.total, a (ξ.projection z) * Q z < 1 → z ∈ W'.total := by
  have hloc : ∀ x₀ : B, ∃ N : Set M, IsOpen N ∧ x₀.1 ∈ N ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ W.total, ξ.projection z ∈ N → C * Q z < 1 → z ∈ W'.total := by
    rintro ⟨x₀, hx₀⟩
    obtain ⟨φ, hφ, hx, N, hN, κ, hκ, hle⟩ := hQ x₀ hx₀
    have ho : IsOpen (φ.source ∩ φ ⁻¹' W'.total) := φ.isOpen_inter_preimage W'.isOpen_total
    have hm : (x₀, (0 : Fin n → ℝ)) ∈ φ.source ∩ φ ⁻¹' W'.total :=
      ⟨hx, by
        rw [mem_preimage, W.chart_zero hφ hx]
        exact W'.section_mem x₀ (hBB hx₀)⟩
    obtain ⟨u, v, hu, hv, hxu, hv0, huv⟩ := isOpen_prod_iff.mp ho x₀ 0 hm
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv 0 hv0
    obtain ⟨N', hN', hN'o, hxN'⟩ := mem_nhds_iff.mp hN
    refine ⟨u ∩ N' ∩ chartBase φ, (hu.inter hN'o).inter (isOpen_chartBase φ),
      ⟨⟨hxu, hxN'⟩, hx⟩, 1 / (κ * ε ^ 2), by positivity, fun z hz hp hlt => ?_⟩
    have h1 := hle z hz (hN' hp.1.2)
    have h2 : κ * ‖coord φ z‖ ^ 2 < κ * ε ^ 2 := by
      refine h1.trans_lt ?_
      rwa [one_div, inv_mul_lt_iff₀ (by positivity), mul_one] at hlt
    have h3 : ‖coord φ z‖ < ε :=
      lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h2 hκ.le)
    have h4 := huv (mk_mem_prod hp.1.1 (hball (mem_ball_zero_iff.mpr h3)))
    have h5 : φ (ξ.projection z, coord φ z) ∈ W'.total := h4.2
    rwa [W.chart_coord hφ hz hp.2] at h5
  choose N hNo hxN C hC0 hC using hloc
  obtain ⟨ρ, hρ0, hρs, hρ1, hρf, hρU⟩ := exists_smoothPartition_on (I := I) W.isOpen_base N hNo
    fun x hx => ⟨⟨x, hx⟩, hxN ⟨x, hx⟩⟩
  refine ⟨fun x => ∑ᶠ b : B, ρ b x * C b, fun x hx => ?_, fun x _ => finsum_nonneg fun b =>
    mul_nonneg (hρ0 _ _) (hC0 _), fun z hz hlt => ?_⟩
  · obtain ⟨O, hO, s, hs⟩ := hρf x hx
    have heq : (fun y => ∑ᶠ b : B, ρ b y * C b) =ᶠ[𝓝 x] fun y => ∑ b ∈ s, ρ b y * C b := by
      filter_upwards [hO] with y hy
      exact finsum_eq_sum_of_support_subset _ fun b hb => hs _ hy b (left_ne_zero_of_mul hb)
    exact (ContMDiffAt.sum fun b _ => (hρs b x hx).mul contMDiffAt_const).congr_of_eventuallyEq heq
  · have hx := W.proj_mem_base hz
    obtain ⟨O, hO, s, hs⟩ := hρf _ hx
    set x := ξ.projection z
    have hsum : ∑ b ∈ s, ρ b x = 1 := by
      rw [← hρ1 x hx]
      exact (finsum_eq_sum_of_support_subset _ fun b hb => hs _ (mem_of_mem_nhds hO) b hb).symm
    have ha : ∑ᶠ b : B, ρ b x * C b = ∑ b ∈ s, ρ b x * C b :=
      finsum_eq_sum_of_support_subset _ fun b hb =>
        hs _ (mem_of_mem_nhds hO) b (left_ne_zero_of_mul hb)
    set t := s.filter fun b => ρ b x ≠ 0
    have ht : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      rw [Finset.sum_eq_zero fun b hb => not_not.mp (h hb)] at hsum
      exact zero_ne_one hsum
    obtain ⟨b₀, hb₀, hmin⟩ := t.exists_min_image C ht
    have hρb : ρ b₀ x ≠ 0 := (Finset.mem_filter.mp hb₀).2
    refine hC b₀ z hz (hρU b₀ x hx (subset_closure hρb)) (lt_of_le_of_lt ?_ hlt)
    refine mul_le_mul_of_nonneg_right ?_ (hQ0 z)
    change C b₀ ≤ ∑ᶠ b : B, ρ b x * C b
    rw [ha]
    calc C b₀ = ∑ b ∈ s, ρ b x * C b₀ := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ b ∈ s, ρ b x * C b := by
        refine Finset.sum_le_sum fun b hb => ?_
        by_cases h : ρ b x = 0
        · rw [h, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left (hmin b (Finset.mem_filter.mpr ⟨hb, h⟩)) (hρ0 _ _)

theorem exists_isotopy (W : VectorBundleNeighborhood I ξ B)
    (W' : VectorBundleNeighborhood I ξ B') (hBB : B ⊆ B') (hξ : IsDiffMicrobundle I ξ) :
    ∃ h : ℝ → E → E,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun p : ℝ × E => h p.1 p.2) (univ ×ˢ W.total) ∧
      (∀ z ∈ W.total, h 0 z = z) ∧
      (∀ t, ∀ z ∈ W.total, ξ.projection (h t z) = ξ.projection z) ∧
      (∀ t, ∀ x ∈ B, h t (ξ.sectionMap x) = ξ.sectionMap x) ∧
      (∃ hi : ℝ → E → E, ∃ Ω : Set (ℝ × E), IsOpen Ω ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
          (fun p : ℝ × E => hi p.1 p.2) Ω ∧
        (∀ t, ∀ z ∈ W.total, (t, h t z) ∈ Ω ∧ hi t (h t z) = z) ∧
        ∀ t w, (t, w) ∈ Ω → hi t w ∈ W.total ∧ h t (hi t w) = w) ∧
      h 1 '' W.total = W'.total ∩ ξ.projection ⁻¹' B ∧
      ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
        ∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), ∀ v, h 1 (φ (x, v)) = ψ (x, L v) := by
  classical
  obtain ⟨Q, hQ0, hQs, hQm, hQl⟩ := W.exists_form hξ
  obtain ⟨a, has, ha0, haW⟩ := W.exists_radius W' hBB Q hQ0 hQl
  have hpc : Continuous ξ.projection := hξ.contMDiff_projection.continuous
  set m : ℝ → E → ℝ := fun σ z => 1 + σ * a (ξ.projection z) * Q z with hm
  set R : ℝ → E → E := fun σ z => W.scale (√(m σ z))⁻¹ z with hR
  set Ri : ℝ → E → E := fun σ w => W.scale (√(1 - σ * a (ξ.projection w) * Q w))⁻¹ w with hRi
  have hRm : ∀ σ, ∀ z ∈ W.total, R σ z ∈ W.total ∧ ξ.projection (R σ z) = ξ.projection z :=
    fun σ z hz => W.scale_spec hz _
  have hm1 : ∀ σ, 0 ≤ σ → ∀ z ∈ W.total, 1 ≤ m σ z := fun σ hσ z hz => by
    have := mul_nonneg (mul_nonneg hσ (ha0 _ (W.proj_mem_base hz))) (hQ0 z)
    simp only [hm]; linarith
  have hQR : ∀ σ, 0 ≤ σ → ∀ z ∈ W.total, Q (R σ z) = (m σ z)⁻¹ * Q z := fun σ hσ z hz => by
    change Q (W.scale _ z) = _
    rw [hQm _ z hz, inv_pow, Real.sq_sqrt (zero_le_one.trans (hm1 σ hσ z hz))]
  have hdR : ∀ σ, 0 ≤ σ → ∀ z ∈ W.total,
      1 - σ * a (ξ.projection (R σ z)) * Q (R σ z) = (m σ z)⁻¹ := fun σ hσ z hz => by
    have h0 : m σ z ≠ 0 := (zero_lt_one.trans_le (hm1 σ hσ z hz)).ne'
    have e : σ * a (ξ.projection z) * Q z = m σ z - 1 := by simp only [hm]; ring
    rw [(hRm σ z hz).2, hQR σ hσ z hz]
    calc 1 - σ * a (ξ.projection z) * ((m σ z)⁻¹ * Q z)
        = 1 - (m σ z)⁻¹ * (σ * a (ξ.projection z) * Q z) := by ring
      _ = (m σ z)⁻¹ := by rw [e, mul_sub, inv_mul_cancel₀ h0]; ring
  set T : ℝ → Set E := fun σ => {w | w ∈ W.total ∧ σ * a (ξ.projection w) * Q w < 1} with hT
  have hRT : ∀ σ, 0 ≤ σ → ∀ z ∈ W.total, R σ z ∈ T σ := fun σ hσ z hz => by
    refine ⟨(hRm σ z hz).1, ?_⟩
    have h := hdR σ hσ z hz
    have h' : 0 < (m σ z)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (hm1 σ hσ z hz))
    linarith
  have hRiR : ∀ σ, 0 ≤ σ → ∀ z ∈ W.total, Ri σ (R σ z) = z := fun σ hσ z hz => by
    have h0 : 0 < m σ z := zero_lt_one.trans_le (hm1 σ hσ z hz)
    change W.scale (√(1 - σ * a (ξ.projection (R σ z)) * Q (R σ z)))⁻¹
      (W.scale (√(m σ z))⁻¹ z) = z
    rw [hdR σ hσ z hz, Real.sqrt_inv, inv_inv, W.scale_scale hz,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr h0).ne', W.scale_one hz]
  have hRiT : ∀ σ, ∀ w ∈ T σ, Ri σ w ∈ W.total := fun σ w hw => (W.scale_spec hw.1 _).1
  have hRRi : ∀ σ, ∀ w ∈ T σ, R σ (Ri σ w) = w := fun σ w hw => by
    set d := 1 - σ * a (ξ.projection w) * Q w with hd
    have hd0 : 0 < d := by have := hw.2; linarith
    have hz := W.scale_spec hw.1 (√d)⁻¹
    have hmz : m σ (W.scale (√d)⁻¹ w) = d⁻¹ := by
      have e : σ * a (ξ.projection w) * Q w = 1 - d := by rw [hd]; ring
      simp only [hm]
      rw [hz.2, hQm _ w hw.1, inv_pow, Real.sq_sqrt hd0.le]
      calc 1 + σ * a (ξ.projection w) * (d⁻¹ * Q w)
          = 1 + d⁻¹ * (σ * a (ξ.projection w) * Q w) := by ring
        _ = d⁻¹ := by rw [e, mul_sub, inv_mul_cancel₀ hd0.ne']; ring
    change W.scale (√(m σ (W.scale (√d)⁻¹ w)))⁻¹ (W.scale (√d)⁻¹ w) = w
    rw [hmz, Real.sqrt_inv, inv_inv, W.scale_scale hw.1,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hd0).ne', W.scale_one hw.1]
  have haQ : ∀ z ∈ W.total,
      ContMDiffAt (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, ℝ) ∞ (fun w => a (ξ.projection w) * Q w) z :=
    fun z hz => ((has _ (W.proj_mem_base hz)).comp z (hξ.contMDiff_projection z)).mul (hQs z hz)
  have hsc : ∀ (c : ℝ × E → ℝ) (σ : ℝ) (z : E), z ∈ W.total →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞ c (σ, z) →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun p => W.scale (c p) p.2) (σ, z) := by
    intro c σ z hz hc
    have h := (W.contMDiffOn_scale hξ).contMDiffAt (x := (c (σ, z), z))
      (prod_mem_nhds univ_mem (W.isOpen_total.mem_nhds hz))
    exact h.comp (σ, z) (f := fun p : ℝ × E => (c p, p.2)) (hc.prodMk contMDiffAt_snd)
  have hsqrt : ∀ (f : ℝ × E → ℝ) (p : ℝ × E), 0 < f p →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞ f p →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun p => (√(f p))⁻¹) p := by
    intro f p h0 hf
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => (√x)⁻¹) (f p) :=
      (Real.contDiffAt_sqrt h0.ne').inv (Real.sqrt_pos.mpr h0).ne'
    exact h1.contMDiffAt.comp p hf
  have hRs : ∀ σ, 0 ≤ σ → ∀ z ∈ W.total,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun p : ℝ × E => R p.1 p.2) (σ, z) := by
    intro σ hσ z hz
    refine hsc (fun p => (√(m p.1 p.2))⁻¹) σ z hz (hsqrt (fun p => m p.1 p.2) (σ, z)
      (zero_lt_one.trans_le (hm1 σ hσ z hz)) ?_)
    have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ)))
        (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (Prod.snd : ℝ × E → E) (σ, z) := contMDiffAt_snd
    have hfst : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞
        (Prod.fst : ℝ × E → ℝ) (σ, z) := contMDiffAt_fst
    have h := (haQ z hz).comp (σ, z) (f := (Prod.snd : ℝ × E → E)) hsnd
    have h' := (contMDiffAt_const (c := (1 : ℝ))).add (hfst.mul h)
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    change 1 + p.1 * a (ξ.projection p.2) * Q p.2 = 1 + p.1 * (a (ξ.projection p.2) * Q p.2)
    rw [mul_assoc]
  have hRs' : ∀ σ, 0 ≤ σ → ∀ z ∈ W.total,
      ContMDiffAt (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (R σ) z :=
    fun σ hσ z hz => (hRs σ hσ z hz).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have hRis : ∀ σ, ∀ w ∈ T σ,
      ContMDiffAt (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (Ri σ) w := by
    intro σ w hw
    have h := hsc (fun p => (√(1 - p.1 * a (ξ.projection p.2) * Q p.2))⁻¹) σ w hw.1 (by
      refine hsqrt (fun p => 1 - p.1 * a (ξ.projection p.2) * Q p.2) (σ, w)
        (by have := hw.2; change 0 < 1 - σ * a (ξ.projection w) * Q w; linarith) ?_
      have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ)))
          (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (Prod.snd : ℝ × E → E) (σ, w) := contMDiffAt_snd
      have hfst : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞
          (Prod.fst : ℝ × E → ℝ) (σ, w) := contMDiffAt_fst
      have h := (haQ w hw.1).comp (σ, w) (f := (Prod.snd : ℝ × E → E)) hsnd
      have h' := (contMDiffAt_const (c := (1 : ℝ))).sub (hfst.mul h)
      refine h'.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      change 1 - p.1 * a (ξ.projection p.2) * Q p.2 = 1 - p.1 * (a (ξ.projection p.2) * Q p.2)
      rw [mul_assoc])
    exact h.comp w (contMDiffAt_const.prodMk contMDiffAt_id)
  have hTo : ∀ σ, IsOpen (T σ) := by
    intro σ
    have h : ContinuousOn (fun w => σ * a (ξ.projection w) * Q w) W.total := fun w hw =>
      ((continuousAt_const.mul (haQ w hw).continuousAt).congr
        (Eventually.of_forall fun v => (mul_assoc _ _ _).symm)).continuousWithinAt
    exact h.isOpen_inter_preimage W.isOpen_total isOpen_Iio
  have hR1 : ∀ z ∈ T 1, z ∈ W'.total := fun z hz =>
    haW z hz.1 (by have := hz.2; rwa [one_mul] at this)
  have hR0 : ∀ z ∈ W.total, R 0 z = z := fun z hz => by
    change W.scale (√(1 + 0 * a (ξ.projection z) * Q z))⁻¹ z = z
    rw [zero_mul, zero_mul, add_zero, Real.sqrt_one, inv_one, W.scale_one hz]
  have hQsec : ∀ x ∈ B, Q (ξ.sectionMap x) = 0 := fun x hx => by
    have h := hQm 0 _ (W.section_mem_total hx)
    rw [W.scale_section hx] at h
    rw [h]; ring
  have hRsec : ∀ σ, ∀ x ∈ B, R σ (ξ.sectionMap x) = ξ.sectionMap x :=
    fun σ x hx => W.scale_section hx _
  set g : OpenPartialHomeomorph (M × (Fin n → ℝ)) E → OpenPartialHomeomorph (M × (Fin n → ℝ)) E →
      M → (Fin n → ℝ) → (Fin n → ℝ) := fun φ ψ x v => coord ψ (R 1 (φ (x, v))) with hg
  have hR1s : ∀ φ ∈ W.atlas, ∀ x : M, x ∈ chartBase φ → ∀ v,
      R 1 (φ (x, v)) ∈ W'.total ∧ ξ.projection (R 1 (φ (x, v))) = x := by
    intro φ hφ x hx v
    obtain ⟨h1, h2⟩ := W.chart_spec hφ hx v
    exact ⟨hR1 _ (hRT 1 zero_le_one _ h1), (hRm 1 _ h1).2.trans h2⟩
  have hgs : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas,
      ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun p => g φ ψ p.1 p.2)
        ((chartBase φ ∩ chartBase ψ) ×ˢ univ) := by
    rintro φ hφ ψ hψ ⟨x, v⟩ ⟨⟨hx, hx'⟩, -⟩
    obtain ⟨h1, h2⟩ := W.chart_spec hφ hx v
    obtain ⟨h3, h4⟩ := hR1s φ hφ x hx v
    have h5 := (W.contMDiffOn_chart hφ).contMDiffAt
      (φ.open_source.mem_nhds (W.mem_source hφ hx v))
    have h6 := (hRs' 1 zero_le_one _ h1).comp (x, v) h5
    have h7 := W'.contMDiffAt_coord hψ (W'.mem_target hψ h3 (h4.symm ▸ hx'))
    exact (h7.comp (x, v) (f := fun p => R 1 (φ p)) h6).contMDiffWithinAt
  have hgd : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
      Differentiable ℝ (g φ ψ x) := by
    intro φ hφ ψ hψ x hx hx' v
    have h := (hgs φ hφ ψ hψ).contMDiffAt (x := (x, v))
      (prod_mem_nhds (((isOpen_chartBase φ).inter (isOpen_chartBase ψ)).mem_nhds ⟨hx, hx'⟩)
        univ_mem)
    have h' := h.comp v (f := fun w : Fin n → ℝ => (x, w))
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h'.contDiffAt.differentiableAt (by simp)
  have hgc : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
      ∀ (s : ℝ) v, Continuous fun τ : ℝ => fderiv ℝ (g φ ψ x) ((τ * s) • v) v := by
    intro φ hφ ψ hψ x hx hx' s v
    have h : ContDiff ℝ ∞ (g φ ψ x) := by
      refine contMDiff_iff_contDiff.mp fun w => ?_
      have h1 := (hgs φ hφ ψ hψ).contMDiffAt (x := (x, w))
        (prod_mem_nhds (((isOpen_chartBase φ).inter (isOpen_chartBase ψ)).mem_nhds ⟨hx, hx'⟩)
          univ_mem)
      exact h1.comp w (f := fun w' : Fin n → ℝ => (x, w'))
        (contMDiffAt_const.prodMk contMDiffAt_id)
    exact ((h.continuous_fderiv (by simp)).comp
      ((continuous_id.mul continuous_const).smul continuous_const)).clm_apply continuous_const
  set K : ℝ → E → E := fun s z => if h : ξ.projection z ∈ B then
    W'.pick _ (hBB h) (ξ.projection z, ∫ τ in (0 : ℝ)..1,
      deriv (fun l => coord (W'.pick _ (hBB h)) (R 1 (W.scale l z))) (τ * s)) else z with hK
  have hKeq : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ z ∈ W.total, ξ.projection z ∈ chartBase φ →
      ξ.projection z ∈ chartBase ψ → ∀ s, K s z = ψ (ξ.projection z,
        segmentIntegral (g φ ψ) (s, ξ.projection z, coord φ z)) := by
    intro φ hφ ψ hψ z hz hx hx' s
    have hb := W.proj_mem_base hz
    set x := ξ.projection z with hxz
    set ψ₀ := W'.pick x (hBB hb) with hψ₀d
    have hψ₀ : ψ₀ ∈ W'.atlas := W'.pick_mem _
    have hx₀ : x ∈ chartBase ψ₀ := W'.mem_chartBase_pick _
    obtain ⟨L, hL⟩ := W'.coord_change hψ hψ₀ hx' hx₀
    set v := coord φ z with hv
    have hsc' : ∀ l, W.scale l z = φ (x, l • v) := fun l => W.scale_eq hφ hz hx l
    have hfun : (fun l => coord ψ₀ (R 1 (W.scale l z))) = fun l => L (g φ ψ x (l • v)) := by
      funext l
      rw [hsc' l]
      obtain ⟨h1, h2⟩ := hR1s φ hφ x hx (l • v)
      exact hL _ h1 h2
    have hder : ∀ μ, deriv (fun l => coord ψ₀ (R 1 (W.scale l z))) μ =
        L (fderiv ℝ (g φ ψ x) (μ • v) v) := by
      intro μ
      rw [hfun]
      have h1 : HasDerivAt (fun l : ℝ => l • v) v μ := by
        simpa using (hasDerivAt_id μ).smul_const v
      have h2 := (hgd φ hφ ψ hψ x hx hx' (μ • v)).hasFDerivAt.comp_hasDerivAt μ h1
      exact ((L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt μ h2).deriv
    have hint : (∫ τ in (0 : ℝ)..1, deriv (fun l => coord ψ₀ (R 1 (W.scale l z))) (τ * s)) =
        L (segmentIntegral (g φ ψ) (s, x, v)) := by
      simp only [hder]
      exact (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).intervalIntegral_comp_comm
        ((hgc φ hφ ψ hψ x hx hx' s v).intervalIntegrable 0 1)
    have e : K s z = ψ₀ (x, L (segmentIntegral (g φ ψ) (s, x, v))) := by
      rw [← hint]
      exact dite_eq_left hb
    rw [e]
    set u := segmentIntegral (g φ ψ) (s, x, v)
    have h1 := W'.chart_spec hψ hx' u
    have h2 := hL _ h1.1 h1.2
    rw [W'.coord_chart hψ hx'] at h2
    have h3 := W'.chart_coord hψ₀ h1.1 (h1.2.symm ▸ hx₀)
    rwa [h1.2, h2] at h3
  have hgsec : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
      g φ ψ x 0 = 0 := by
    intro φ hφ ψ hψ x hx hx'
    have hb := W.chartBase_subset hφ hx
    change coord ψ (R 1 (φ (x, 0))) = 0
    rw [W.chart_zero hφ hx, hRsec 1 x hb, W'.coord_section hψ hx']
  have hseg : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
      ∀ s v, s • segmentIntegral (g φ ψ) (s, x, v) = g φ ψ x (s • v) := by
    intro φ hφ ψ hψ x hx hx' s v
    have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => g φ ψ x ((τ * s) • v))
        (s • fderiv ℝ (g φ ψ x) ((τ * s) • v) v) τ := by
      intro τ
      have h1 : HasDerivAt (fun τ : ℝ => (τ * s) • v) (s • v) τ := by
        simpa using ((hasDerivAt_id τ).mul_const s).smul_const v
      have h2 := (hgd φ hφ ψ hψ x hx hx' ((τ * s) • v)).hasFDerivAt.comp_hasDerivAt τ h1
      rwa [map_smul] at h2
    have hc := hgc φ hφ ψ hψ x hx hx' s v
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun τ _ => hd τ) ((hc.const_smul s).intervalIntegrable _ _)
    rw [intervalIntegral.integral_smul] at h
    change s • (∫ τ in (0 : ℝ)..1, fderiv ℝ (g φ ψ x) ((τ * s) • v) v) = _
    rw [h, one_mul, zero_mul, zero_smul, hgsec φ hφ ψ hψ x hx hx', sub_zero]
  have hcharts : ∀ z ∈ W.total, ∃ φ ∈ W.atlas, ∃ ψ ∈ W'.atlas,
      ξ.projection z ∈ chartBase φ ∧ ξ.projection z ∈ chartBase ψ := by
    intro z hz
    have hb := W.proj_mem_base hz
    exact ⟨_, W.pick_mem hb, _, W'.pick_mem (hBB hb), W.mem_chartBase_pick hb,
      W'.mem_chartBase_pick (hBB hb)⟩
  have hKm : ∀ s, ∀ z ∈ W.total, K s z ∈ W'.total ∧ ξ.projection (K s z) = ξ.projection z := by
    intro s z hz
    obtain ⟨φ, hφ, ψ, hψ, hx, hx'⟩ := hcharts z hz
    rw [hKeq φ hφ ψ hψ z hz hx hx' s]
    exact W'.chart_spec hψ hx' _
  have hKsec : ∀ s, ∀ x ∈ B, K s (ξ.sectionMap x) = ξ.sectionMap x := by
    intro s x hx
    have hz := W.section_mem_total hx
    have hp := ξ.projection_section x
    obtain ⟨φ, hφ, ψ, hψ, hxφ, hxψ⟩ := hcharts _ hz
    rw [hKeq φ hφ ψ hψ _ hz hxφ hxψ s, hp]
    rw [hp] at hxφ hxψ
    rw [W.coord_section hφ hxφ]
    have h0 : segmentIntegral (g φ ψ) (s, x, 0) = 0 := by
      simp only [segmentIntegral, smul_zero, map_zero, intervalIntegral.integral_zero]
    rw [h0, W'.chart_zero hψ hxψ]
  have hKpos : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ W.total, K s z = W'.scale s⁻¹ (R 1 (W.scale s z)) := by
    intro s hs z hz
    obtain ⟨φ, hφ, ψ, hψ, hx, hx'⟩ := hcharts z hz
    have h1 := W.scale_spec hz s
    have h2 := hRm 1 _ h1.1
    have h3 : R 1 (W.scale s z) ∈ W'.total := hR1 _ (hRT 1 zero_le_one _ h1.1)
    have h4 : ξ.projection (R 1 (W.scale s z)) = ξ.projection z := h2.2.trans h1.2
    have hi : segmentIntegral (g φ ψ) (s, ξ.projection z, coord φ z) =
        s⁻¹ • g φ ψ (ξ.projection z) (s • coord φ z) := by
      rw [← hseg φ hφ ψ hψ _ hx hx' s, inv_smul_smul₀ hs]
    rw [hKeq φ hφ ψ hψ z hz hx hx' s, hi,
      W'.scale_eq hψ h3 (h4.symm ▸ hx'), h4]
    change _ = ψ (_, s⁻¹ • coord ψ (R 1 (W.scale s z)))
    rw [W.scale_eq hφ hz hx s]
  have hK1 : ∀ z ∈ W.total, K 1 z = R 1 z := by
    intro z hz
    rw [hKpos 1 one_ne_zero z hz, inv_one, W.scale_one hz]
    exact W'.scale_one (hR1 _ (hRT 1 zero_le_one z hz))
  have hkd : ∀ (V₁ V₂ : Set M) (W₁ : VectorBundleNeighborhood I ξ V₁)
      (W₂ : VectorBundleNeighborhood I ξ V₂), ∀ φ ∈ W₁.atlas, ∀ ψ ∈ W₂.atlas,
      ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : M × (Fin n → ℝ) => coord ψ (φ p))
        ((chartBase φ ∩ chartBase ψ) ×ˢ univ ∩ φ ⁻¹' W₂.total) ∧
      IsOpen (((chartBase φ ∩ chartBase ψ) ×ˢ univ : Set (M × (Fin n → ℝ))) ∩ φ ⁻¹' W₂.total) := by
    intro V₁ V₂ W₁ W₂ φ hφ ψ hψ
    constructor
    · rintro ⟨x, v⟩ ⟨⟨⟨hx, hx'⟩, -⟩, hv⟩
      obtain ⟨h1, h2⟩ := W₁.chart_spec hφ hx v
      have h5 := (W₁.contMDiffOn_chart hφ).contMDiffAt
        (φ.open_source.mem_nhds (W₁.mem_source hφ hx v))
      have h7 := W₂.contMDiffAt_coord hψ (W₂.mem_target hψ hv (h2.symm ▸ hx'))
      exact (h7.comp (x, v) (f := φ) h5).contMDiffWithinAt
    · have ho : IsOpen (((chartBase φ ∩ chartBase ψ) ×ˢ univ : Set (M × (Fin n → ℝ)))) :=
        ((isOpen_chartBase φ).inter (isOpen_chartBase ψ)).prod isOpen_univ
      have hs : (((chartBase φ ∩ chartBase ψ) ×ˢ univ : Set (M × (Fin n → ℝ)))) ⊆ φ.source :=
        fun p hp => W₁.mem_source hφ hp.1.1 p.2
      exact (φ.continuousOn.mono hs).isOpen_inter_preimage ho W₂.isOpen_total
  have hksec : ∀ (V₁ V₂ : Set M) (W₁ : VectorBundleNeighborhood I ξ V₁)
      (W₂ : VectorBundleNeighborhood I ξ V₂), ∀ φ ∈ W₁.atlas, ∀ ψ ∈ W₂.atlas, ∀ x : M,
      x ∈ chartBase φ → x ∈ chartBase ψ →
      (x, (0 : Fin n → ℝ)) ∈ ((chartBase φ ∩ chartBase ψ) ×ˢ univ : Set (M × (Fin n → ℝ))) ∩
        φ ⁻¹' W₂.total := by
    intro V₁ V₂ W₁ W₂ φ hφ ψ hψ x hx hx'
    refine ⟨⟨⟨hx, hx'⟩, mem_univ _⟩, ?_⟩
    rw [mem_preimage, W₁.chart_zero hφ hx]
    exact W₂.section_mem_total (W₂.chartBase_subset hψ hx')
  have hkdiff : ∀ (V₁ V₂ : Set M) (W₁ : VectorBundleNeighborhood I ξ V₁)
      (W₂ : VectorBundleNeighborhood I ξ V₂), ∀ φ ∈ W₁.atlas, ∀ ψ ∈ W₂.atlas, ∀ x : M,
      x ∈ chartBase φ → x ∈ chartBase ψ →
      DifferentiableAt ℝ (fun v => coord ψ (φ (x, v))) 0 := by
    intro V₁ V₂ W₁ W₂ φ hφ ψ hψ x hx hx'
    obtain ⟨hs, ho⟩ := hkd V₁ V₂ W₁ W₂ φ hφ ψ hψ
    have h := hs.contMDiffAt (ho.mem_nhds (hksec V₁ V₂ W₁ W₂ φ hφ ψ hψ x hx hx'))
    have h' := h.comp (0 : Fin n → ℝ) (f := fun w : Fin n → ℝ => (x, w))
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h'.contDiffAt.differentiableAt (by simp)
  have hkk : ∀ (V₁ V₂ : Set M) (W₁ : VectorBundleNeighborhood I ξ V₁)
      (W₂ : VectorBundleNeighborhood I ξ V₂), ∀ φ ∈ W₁.atlas, ∀ ψ ∈ W₂.atlas, ∀ x : M,
      x ∈ chartBase φ → x ∈ chartBase ψ → ∀ w,
      fderiv ℝ (fun u => coord φ (ψ (x, u))) 0 (fderiv ℝ (fun v => coord ψ (φ (x, v))) 0 w) =
        w := by
    intro V₁ V₂ W₁ W₂ φ hφ ψ hψ x hx hx' w
    have h1 := (hkdiff V₁ V₂ W₁ W₂ φ hφ ψ hψ x hx hx').hasFDerivAt
    have h2 := (hkdiff V₂ V₁ W₂ W₁ ψ hψ φ hφ x hx' hx).hasFDerivAt
    have h0 : coord ψ (φ (x, 0)) = 0 := by
      rw [W₁.chart_zero hφ hx, W₂.coord_section hψ hx']
    rw [← h0] at h2
    have h3 := h2.comp (0 : Fin n → ℝ) h1
    have he : (fun v => coord φ (ψ (x, coord ψ (φ (x, v))))) =ᶠ[𝓝 0] id := by
      obtain ⟨-, ho⟩ := hkd V₁ V₂ W₁ W₂ φ hφ ψ hψ
      filter_upwards [(ho.preimage (Continuous.prodMk_right x)).mem_nhds
        (hksec V₁ V₂ W₁ W₂ φ hφ ψ hψ x hx hx')] with v hv
      obtain ⟨-, hv⟩ := hv
      obtain ⟨-, h5⟩ := W₁.chart_spec hφ hx v
      have h6 := W₂.chart_coord hψ hv (h5.symm ▸ hx')
      rw [h5] at h6
      rw [h6, W₁.coord_chart hφ hx]
      rfl
    have h4 := (h3.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (0 : Fin n → ℝ))
    rw [h0] at h4
    exact congrArg (fun T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => T w) h4
  have hDg : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ → ∀ w,
      fderiv ℝ (g φ ψ x) 0 w = fderiv ℝ (fun v => coord ψ (φ (x, v))) 0 w := by
    intro φ hφ ψ hψ x hx hx' w
    have hb := W.chartBase_subset hφ hx
    set c : (Fin n → ℝ) → ℝ := fun v => (√(m 1 (φ (x, v))))⁻¹ with hc
    have hc0 : c 0 = 1 := by
      simp only [hc, hm]
      rw [W.chart_zero hφ hx, hQsec x hb, mul_zero, add_zero, Real.sqrt_one, inv_one]
    have hcd : DifferentiableAt ℝ c 0 := by
      have h1 := (W.chart_spec hφ hx (0 : Fin n → ℝ)).1
      have h2 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
          (fun v => φ (x, v)) 0 :=
        ((W.contMDiffOn_chart hφ).contMDiffAt (φ.open_source.mem_nhds
          (W.mem_source hφ hx 0))).comp (0 : Fin n → ℝ) (f := fun w : Fin n → ℝ => (x, w))
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have h3 := (haQ _ h1).comp (0 : Fin n → ℝ) h2
      have h4 : DifferentiableAt ℝ (fun v => a (ξ.projection (φ (x, v))) * Q (φ (x, v))) 0 :=
        h3.contDiffAt.differentiableAt (by simp)
      have h5 : DifferentiableAt ℝ (fun v => m 1 (φ (x, v))) 0 := by
        refine (h4.const_add 1).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
        simp only [hm, one_mul]
      have h6 : m 1 (φ (x, 0)) ≠ 0 :=
        (zero_lt_one.trans_le (hm1 1 zero_le_one _ h1)).ne'
      exact (h5.sqrt h6).fun_inv (Real.sqrt_pos.mpr (zero_lt_one.trans_le
        (hm1 1 zero_le_one _ h1))).ne'
    have hline : HasDerivAt (fun l : ℝ => c (l • w) • (l • w)) w 0 := by
      have h1 : HasDerivAt (fun l : ℝ => l • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h2 : HasDerivAt (fun l : ℝ => c (l • w)) (fderiv ℝ c 0 w) 0 := by
        have h := hcd.hasFDerivAt
        rw [← zero_smul ℝ w] at h
        have h' := h.comp_hasDerivAt (0 : ℝ) h1
        rwa [zero_smul] at h'
      have h3 := h2.smul h1
      simp only [zero_smul, smul_zero, add_zero, hc0, one_smul] at h3
      exact h3
    have hkx := (hkdiff B B' W W' φ hφ ψ hψ x hx hx').hasFDerivAt
    have h1 : HasDerivAt (fun l : ℝ => coord ψ (φ (x, c (l • w) • (l • w))))
        (fderiv ℝ (fun v => coord ψ (φ (x, v))) 0 w) 0 := by
      have h0 : c ((0 : ℝ) • w) • ((0 : ℝ) • w) = 0 := by rw [zero_smul, smul_zero]
      rw [← h0] at hkx
      have h := hkx.comp_hasDerivAt (0 : ℝ) hline
      rwa [h0] at h
    have h2 : HasDerivAt (fun l : ℝ => g φ ψ x (l • w)) (fderiv ℝ (g φ ψ x) 0 w) 0 := by
      have h := (hgd φ hφ ψ hψ x hx hx' 0).hasFDerivAt
      rw [← zero_smul ℝ w] at h
      have h' := h.comp_hasDerivAt (0 : ℝ) (by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w)
      rwa [zero_smul] at h'
    refine h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_))
    change coord ψ (R 1 (φ (x, l • w))) = coord ψ (φ (x, c (l • w) • (l • w)))
    obtain ⟨h3, h4⟩ := W.chart_spec hφ hx (l • w)
    change coord ψ (W.scale (c (l • w)) (φ (x, l • w))) = _
    rw [W.scale_eq hφ h3 (h4.symm ▸ hx), h4, W.coord_chart hφ hx]
  have hL : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
      ∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), (∀ v, K 0 (φ (x, v)) = ψ (x, L v)) ∧
        (∀ u, L.symm u = fderiv ℝ (fun u => coord φ (ψ (x, u))) 0 u) ∧
        ∀ v, L v = fderiv ℝ (g φ ψ x) 0 v := by
    intro φ hφ ψ hψ x hx hx'
    let A := fderiv ℝ (fun v => coord ψ (φ (x, v))) 0
    let A' := fderiv ℝ (fun u => coord φ (ψ (x, u))) 0
    let L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.equivOfInverse A A'
      (hkk B B' W W' φ hφ ψ hψ x hx hx') (hkk B' B W' W ψ hψ φ hφ x hx' hx)
    refine ⟨L, fun v => ?_, fun u => rfl, fun v => (hDg φ hφ ψ hψ x hx hx' v).symm⟩
    obtain ⟨h1, h2⟩ := W.chart_spec hφ hx v
    rw [hKeq φ hφ ψ hψ _ h1 (h2.symm ▸ hx) (h2.symm ▸ hx') 0, h2, W.coord_chart hφ hx]
    have h0 : segmentIntegral (g φ ψ) (0, x, v) = fderiv ℝ (g φ ψ x) 0 v := by
      simp only [segmentIntegral, mul_zero, zero_smul, intervalIntegral.integral_const, sub_zero,
        one_smul]
    rw [h0, hDg φ hφ ψ hψ x hx hx']
    rfl
  set Ki : E → E := fun w => if h : ξ.projection w ∈ B then
    W.pick _ h (ξ.projection w,
      deriv (fun l => coord (W.pick _ h) (W'.scale l w)) 0) else w with hKi
  have hKieq : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ w ∈ W'.total, ξ.projection w ∈ chartBase φ →
      ξ.projection w ∈ chartBase ψ → Ki w = φ (ξ.projection w,
        fderiv ℝ (fun u => coord φ (ψ (ξ.projection w, u))) 0 (coord ψ w)) := by
    intro φ hφ ψ hψ w hw hx hx'
    have hb := W.chartBase_subset hφ hx
    set x := ξ.projection w with hxw
    set φ₀ := W.pick x hb with hφ₀d
    have hφ₀ : φ₀ ∈ W.atlas := W.pick_mem _
    have hx₀ : x ∈ chartBase φ₀ := W.mem_chartBase_pick _
    obtain ⟨L, hLc⟩ := W.coord_change hφ hφ₀ hx hx₀
    set u := coord ψ w with hu
    set A' := fderiv ℝ (fun u => coord φ (ψ (x, u))) 0 with hA'
    have hfun : (fun l => coord φ₀ (W'.scale l w)) =ᶠ[𝓝 0]
        fun l => L (coord φ (ψ (x, l • u))) := by
      obtain ⟨-, ho⟩ := hkd B' B W' W ψ hψ φ hφ
      have hc : Continuous fun l : ℝ => (x, l • u) :=
        continuous_const.prodMk (continuous_id.smul continuous_const)
      have h0 : (0 : ℝ) ∈ (fun l : ℝ => (x, l • u)) ⁻¹'
          (((chartBase ψ ∩ chartBase φ) ×ˢ univ : Set (M × (Fin n → ℝ))) ∩ ψ ⁻¹' W.total) := by
        rw [mem_preimage, zero_smul]
        exact hksec B' B W' W ψ hψ φ hφ x hx' hx
      filter_upwards [(ho.preimage hc).mem_nhds h0] with l hl
      obtain ⟨-, hl⟩ := hl
      have e : W'.scale l w = ψ (x, l • u) := W'.scale_eq hψ hw hx' l
      rw [e]
      exact hLc _ hl (W'.chart_spec hψ hx' _).2
    have hder : deriv (fun l => coord φ₀ (W'.scale l w)) 0 = L (A' u) := by
      rw [hfun.deriv_eq]
      have h1 : HasDerivAt (fun l : ℝ => l • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
      have h := (hkdiff B' B W' W ψ hψ φ hφ x hx' hx).hasFDerivAt
      rw [← zero_smul ℝ u] at h
      have h2 := h.comp_hasDerivAt (0 : ℝ) h1
      rw [zero_smul] at h2
      exact ((L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).deriv
    have e : Ki w = φ₀ (x, L (A' u)) := by
      rw [← hder]
      exact dite_eq_left hb
    rw [e]
    have h1 := W.chart_spec hφ hx (A' u)
    have h2 := hLc _ h1.1 h1.2
    rw [W.coord_chart hφ hx] at h2
    have h3 := W.chart_coord hφ₀ h1.1 (h1.2.symm ▸ hx₀)
    rwa [h1.2, h2] at h3
  have hKiK : ∀ z ∈ W.total, Ki (K 0 z) = z := by
    intro z hz
    obtain ⟨φ, hφ, ψ, hψ, hx, hx'⟩ := hcharts z hz
    obtain ⟨L, hL1, hL2, -⟩ := hL φ hφ ψ hψ _ hx hx'
    have hz' : φ (ξ.projection z, coord φ z) = z := W.chart_coord hφ hz hx
    have e : K 0 z = ψ (ξ.projection z, L (coord φ z)) := by
      rw [← hL1, hz']
    have h1 := W'.chart_spec hψ hx' (L (coord φ z))
    rw [e, hKieq φ hφ ψ hψ _ h1.1 (h1.2.symm ▸ hx) (h1.2.symm ▸ hx'), h1.2,
      W'.coord_chart hψ hx', ← hL2, L.symm_apply_apply, hz']
  have hKKi : ∀ w ∈ W'.total, ξ.projection w ∈ B → Ki w ∈ W.total ∧ K 0 (Ki w) = w := by
    intro w hw hb
    have hφ := W.pick_mem hb
    have hx := W.mem_chartBase_pick hb
    have hψ := W'.pick_mem (hBB hb)
    have hx' := W'.mem_chartBase_pick (hBB hb)
    obtain ⟨L, hL1, hL2, -⟩ := hL _ hφ _ hψ _ hx hx'
    have e := hKieq _ hφ _ hψ w hw hx hx'
    rw [← hL2] at e
    rw [e]
    refine ⟨(W.chart_spec hφ hx _).1, ?_⟩
    rw [hL1, L.apply_symm_apply, W'.chart_coord hψ hw hx']
  have hKs : ∀ (c : ℝ × E → ℝ) (t : ℝ) (z : E), z ∈ W.total →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞ c (t, z) →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun p => K (c p) p.2) (t, z) := by
    intro c t z hz hc
    obtain ⟨φ, hφ, ψ, hψ, hx, hx'⟩ := hcharts z hz
    set N := chartBase φ ∩ chartBase ψ with hN
    have hNo : IsOpen N := (isOpen_chartBase φ).inter (isOpen_chartBase ψ)
    have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (Prod.snd : ℝ × E → E) (t, z) := contMDiffAt_snd
    have hpr : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) I ∞
        (fun p : ℝ × E => ξ.projection p.2) (t, z) :=
      (hξ.contMDiff_projection z).comp (t, z) hsnd
    have hco := (W.contMDiffAt_coord hφ (W.mem_target hφ hz hx)).comp (t, z) hsnd
    have hsi := contMDiffAt_segmentIntegral (I := I) (hNo.prod isOpen_univ)
      (hgs φ hφ ψ hψ) (c (t, z), ξ.projection z, coord φ z)
      (fun τ _ => ⟨⟨hx, hx'⟩, mem_univ _⟩)
    have h1 := hsi.comp (t, z) (f := fun p : ℝ × E => (c p, ξ.projection p.2, coord φ p.2))
      (hc.prodMk (hpr.prodMk hco))
    have h2 := (W'.contMDiffOn_chart hψ).contMDiffAt (ψ.open_source.mem_nhds
      (W'.mem_source hψ hx' (segmentIntegral (g φ ψ) (c (t, z), ξ.projection z, coord φ z))))
    refine (h2.comp (t, z) (f := fun p : ℝ × E => (ξ.projection p.2,
      segmentIntegral (g φ ψ) (c p, ξ.projection p.2, coord φ p.2)))
      (hpr.prodMk h1)).congr_of_eventuallyEq ?_
    have ho := W.isOpen_proj_preimage hξ hNo
    filter_upwards [(ho.preimage continuous_snd).mem_nhds (x := (t, z)) ⟨hz, hx, hx'⟩] with p hp
    exact hKeq φ hφ ψ hψ p.2 hp.1 hp.2.1 hp.2.2 (c p)
  set σ₁ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t) with hσ₁
  set σ₂ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 3) with hσ₂
  set h : ℝ → E → E := fun t z => if t < 1 / 2 then R (σ₁ t) z else K (1 - σ₂ t) z with hh
  have hhR : ∀ t : ℝ, t < 1 / 2 → ∀ z, h t z = R (σ₁ t) z := fun t ht z => ite_eq_left ht
  have hhK : ∀ t : ℝ, 1 / 4 < t → ∀ z ∈ W.total, h t z = K (1 - σ₂ t) z := by
    intro t ht z hz
    by_cases ht2 : t < 1 / 2
    · have e1 : σ₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have e2 : σ₂ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hhR t ht2, e1, e2, sub_zero, hK1 z hz]
    · exact ite_eq_right ht2
  have hh1 : ∀ z, h 1 z = K 0 z := by
    intro z
    have e : σ₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e' : h 1 z = K (1 - σ₂ 1) z := ite_eq_right (by norm_num)
    rw [e', e, sub_self]
  have hσ₁0 : ∀ t, 0 ≤ σ₁ t := fun t => Real.smoothTransition.nonneg _
  have hmem : ∀ t, ∀ z ∈ W.total, ξ.projection (h t z) = ξ.projection z := by
    intro t z hz
    by_cases ht : t < 1 / 2
    · rw [hhR t ht]; exact (hRm _ z hz).2
    · have e : h t z = K (1 - σ₂ t) z := ite_eq_right ht
      rw [e]; exact (hKm _ z hz).2
  set gi : OpenPartialHomeomorph (M × (Fin n → ℝ)) E → OpenPartialHomeomorph (M × (Fin n → ℝ)) E →
      M → (Fin n → ℝ) → (Fin n → ℝ) := fun φ ψ x u => coord φ (Ri 1 (ψ (x, u))) with hgi
  set Dom : OpenPartialHomeomorph (M × (Fin n → ℝ)) E → OpenPartialHomeomorph (M × (Fin n → ℝ)) E →
      Set (M × (Fin n → ℝ)) := fun φ ψ =>
    ((chartBase φ ∩ chartBase ψ) ×ˢ univ) ∩ ψ ⁻¹' T 1 with hDom
  have hDomo : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, IsOpen (Dom φ ψ) := by
    intro φ hφ ψ hψ
    have ho : IsOpen (((chartBase φ ∩ chartBase ψ) ×ˢ univ : Set (M × (Fin n → ℝ)))) :=
      ((isOpen_chartBase φ).inter (isOpen_chartBase ψ)).prod isOpen_univ
    have hs : (((chartBase φ ∩ chartBase ψ) ×ˢ univ : Set (M × (Fin n → ℝ)))) ⊆ ψ.source :=
      fun p hp => W'.mem_source hψ hp.1.2 p.2
    exact (ψ.continuousOn.mono hs).isOpen_inter_preimage ho (hTo 1)
  have hRip : ∀ w ∈ T 1, Ri 1 w ∈ W.total ∧ ξ.projection (Ri 1 w) = ξ.projection w :=
    fun w hw => W.scale_spec hw.1 _
  have hgis : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas,
      ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun p => gi φ ψ p.1 p.2)
        (Dom φ ψ) := by
    rintro φ hφ ψ hψ ⟨x, u⟩ ⟨⟨⟨hx, hx'⟩, -⟩, hu⟩
    have h1 := W'.chart_spec hψ hx' u
    obtain ⟨h3, h4⟩ := hRip _ hu
    have h5 := (W'.contMDiffOn_chart hψ).contMDiffAt
      (ψ.open_source.mem_nhds (W'.mem_source hψ hx' u))
    have h6 := (hRis 1 _ hu).comp (x, u) h5
    have h7 := W.contMDiffAt_coord hφ (W.mem_target hφ h3 ((h4.trans h1.2).symm ▸ hx))
    exact (h7.comp (x, u) (f := fun p => Ri 1 (ψ p)) h6).contMDiffWithinAt
  have hgig : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
      ∀ v, (x, g φ ψ x v) ∈ Dom φ ψ ∧ gi φ ψ x (g φ ψ x v) = v := by
    intro φ hφ ψ hψ x hx hx' v
    obtain ⟨h1, h2⟩ := W.chart_spec hφ hx v
    obtain ⟨h3, h4⟩ := hR1s φ hφ x hx v
    have e : ψ (x, g φ ψ x v) = R 1 (φ (x, v)) := by
      have h := W'.chart_coord hψ h3 (h4.symm ▸ hx')
      rwa [h4] at h
    refine ⟨⟨⟨⟨hx, hx'⟩, mem_univ _⟩, ?_⟩, ?_⟩
    · rw [mem_preimage, e]; exact hRT 1 zero_le_one _ h1
    · change coord φ (Ri 1 (ψ (x, g φ ψ x v))) = v
      rw [e, hRiR 1 zero_le_one _ h1, W.coord_chart hφ hx]
  have hgi0 : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
      (x, (0 : Fin n → ℝ)) ∈ Dom φ ψ ∧ gi φ ψ x 0 = 0 := by
    intro φ hφ ψ hψ x hx hx'
    have h := hgig φ hφ ψ hψ x hx hx' 0
    rwa [hgsec φ hφ ψ hψ x hx hx'] at h
  have hgic : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M,
      IsOpen {u : Fin n → ℝ | (x, u) ∈ Dom φ ψ} ∧
      ContDiffOn ℝ ∞ (gi φ ψ x) {u : Fin n → ℝ | (x, u) ∈ Dom φ ψ} := by
    intro φ hφ ψ hψ x
    have ho : IsOpen {u : Fin n → ℝ | (x, u) ∈ Dom φ ψ} :=
      (hDomo φ hφ ψ hψ).preimage (Continuous.prodMk_right x)
    refine ⟨ho, fun u hu => ?_⟩
    have h1 := (hgis φ hφ ψ hψ).contMDiffAt ((hDomo φ hφ ψ hψ).mem_nhds hu)
    have h2 := h1.comp u (f := fun w : Fin n → ℝ => (x, w))
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h2.contDiffAt.contDiffWithinAt
  have hsegi : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ →
      ∀ (s : ℝ) u, (∀ τ ∈ Icc (0 : ℝ) 1, (x, (τ * s) • u) ∈ Dom φ ψ) →
        s • segmentIntegral (gi φ ψ) (s, x, u) = gi φ ψ x (s • u) := by
    intro φ hφ ψ hψ x hx hx' s u hseg'
    obtain ⟨ho, hsm⟩ := hgic φ hφ ψ hψ x
    have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => gi φ ψ x ((τ * s) • u))
        (s • fderiv ℝ (gi φ ψ x) ((τ * s) • u) u) τ := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      have h1 : HasDerivAt (fun τ : ℝ => (τ * s) • u) (s • u) τ := by
        simpa using ((hasDerivAt_id τ).mul_const s).smul_const u
      have hm := hseg' τ hτ
      have h2 := ((hsm.differentiableOn (by simp) _ hm).differentiableAt
        (ho.mem_nhds hm)).hasFDerivAt.comp_hasDerivAt τ h1
      rwa [map_smul] at h2
    have hc : ContinuousOn (fun τ : ℝ => fderiv ℝ (gi φ ψ x) ((τ * s) • u) u)
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      have h1 := hsm.continuousOn_fderiv_of_isOpen ho (by simp)
      exact (h1.comp ((continuous_id.mul continuous_const).smul
        continuous_const).continuousOn hseg').clm_apply continuousOn_const
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) hd
      ((hc.const_smul s).intervalIntegrable)
    rw [intervalIntegral.integral_smul] at h
    change s • (∫ τ in (0 : ℝ)..1, fderiv ℝ (gi φ ψ x) ((τ * s) • u) u) = _
    rw [h, one_mul, zero_mul, zero_smul, (hgi0 φ hφ ψ hψ x hx hx').2, sub_zero]
  have hDgi : ∀ φ ∈ W.atlas, ∀ ψ ∈ W'.atlas, ∀ x : M, x ∈ chartBase φ → x ∈ chartBase ψ → ∀ u,
      fderiv ℝ (gi φ ψ x) 0 u = fderiv ℝ (fun u => coord φ (ψ (x, u))) 0 u := by
    intro φ hφ ψ hψ x hx hx' u
    obtain ⟨L, -, hL2, hL3⟩ := hL φ hφ ψ hψ x hx hx'
    obtain ⟨ho, hsm⟩ := hgic φ hφ ψ hψ x
    have h0 := (hgi0 φ hφ ψ hψ x hx hx').1
    have h1 := ((hsm.differentiableOn (by simp) _ h0).differentiableAt
      (ho.mem_nhds h0)).hasFDerivAt
    have h2 := (hgd φ hφ ψ hψ x hx hx' 0).hasFDerivAt
    rw [← hgsec φ hφ ψ hψ x hx hx'] at h1
    have h3 := h1.comp (0 : Fin n → ℝ) h2
    have e : (gi φ ψ x ∘ g φ ψ x) = id := funext fun v => (hgig φ hφ ψ hψ x hx hx' v).2
    rw [e] at h3
    have h4 := congrArg (fun T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => T (L.symm u))
      (h3.unique (hasFDerivAt_id (0 : Fin n → ℝ)))
    change fderiv ℝ (gi φ ψ x) (g φ ψ x 0) (fderiv ℝ (g φ ψ x) 0 (L.symm u)) = L.symm u at h4
    rw [← hL3, L.apply_symm_apply, hgsec φ hφ ψ hψ x hx hx'] at h4
    rw [h4, hL2]
  set KI : ℝ → E → E := fun s w => if s = 0 then Ki w else W.scale s⁻¹ (Ri 1 (W'.scale s w))
    with hKI
  have hKI0 : ∀ w, KI 0 w = Ki w := fun w => ite_eq_left rfl
  have hKI1 : ∀ s : ℝ, s ≠ 0 → ∀ w, KI s w = W.scale s⁻¹ (Ri 1 (W'.scale s w)) :=
    fun s hs w => ite_eq_right hs
  set U : Set E := W'.total ∩ ξ.projection ⁻¹' B with hU
  have hUo : IsOpen U := W'.isOpen_proj_preimage hξ W.isOpen_base
  set Ω₂ : Set (ℝ × E) := {q | q.2 ∈ U ∧ ((q.1 ≠ 0 ∧ W'.scale q.1 q.2 ∈ T 1) ∨
    ∀ τ ∈ Icc (0 : ℝ) 1, W'.scale (τ * q.1) q.2 ∈ T 1)} with hΩ₂
  have hsc' : ContinuousOn (fun q : ℝ × E => W'.scale q.1 q.2) (univ ×ˢ U) :=
    (W'.contMDiffOn_scale hξ).continuousOn.mono (prod_mono subset_rfl inter_subset_left)
  have hΩ₂o : IsOpen Ω₂ := by
    have h1 : IsOpen {q : ℝ × E | q.2 ∈ U ∧ q.1 ≠ 0 ∧ W'.scale q.1 q.2 ∈ T 1} := by
      have h := hsc'.isOpen_inter_preimage (isOpen_univ.prod hUo) (hTo 1)
      have e : {q : ℝ × E | q.2 ∈ U ∧ q.1 ≠ 0 ∧ W'.scale q.1 q.2 ∈ T 1} =
          (univ ×ˢ U ∩ (fun q : ℝ × E => W'.scale q.1 q.2) ⁻¹' T 1) ∩ Prod.fst ⁻¹' {0}ᶜ := by
        ext q
        exact ⟨fun h => ⟨⟨⟨mem_univ _, h.1⟩, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1.2, h.2, h.1.2⟩⟩
      rw [e]
      exact h.inter (isOpen_compl_singleton.preimage continuous_fst)
    have h2 : IsOpen {q : ℝ × E | ∀ τ : unitInterval,
        q.2 ∈ U ∧ W'.scale ((τ : ℝ) * q.1) q.2 ∈ T 1} := by
      refine isOpen_forall_unitInterval (S := {p : unitInterval × (ℝ × E) |
        p.2.2 ∈ U ∧ W'.scale ((p.1 : ℝ) * p.2.1) p.2.2 ∈ T 1}) ?_
      have ho : IsOpen {p : unitInterval × (ℝ × E) | p.2.2 ∈ U} :=
        hUo.preimage (continuous_snd.comp continuous_snd)
      have hc : ContinuousOn (fun p : unitInterval × (ℝ × E) =>
          W'.scale ((p.1 : ℝ) * p.2.1) p.2.2) {p | p.2.2 ∈ U} :=
        hsc'.comp (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)).continuousOn fun p hp => ⟨mem_univ _, hp⟩
      exact hc.isOpen_inter_preimage ho (hTo 1)
    have e : Ω₂ = {q : ℝ × E | q.2 ∈ U ∧ q.1 ≠ 0 ∧ W'.scale q.1 q.2 ∈ T 1} ∪
        {q : ℝ × E | ∀ τ : unitInterval, q.2 ∈ U ∧ W'.scale ((τ : ℝ) * q.1) q.2 ∈ T 1} := by
      ext q
      constructor
      · rintro ⟨hq, h | h⟩
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr fun τ => ⟨hq, h τ τ.2⟩
      · rintro (⟨hq, h⟩ | h)
        · exact ⟨hq, Or.inl h⟩
        · exact ⟨(h 0).1, Or.inr fun τ hτ => (h ⟨τ, hτ⟩).2⟩
    rw [e]; exact h1.union h2
  have hΩ₂T : ∀ s w, (s, w) ∈ Ω₂ → s ≠ 0 → W'.scale s w ∈ T 1 := by
    rintro s w ⟨-, h | h⟩ -
    · exact h.2
    · have := h 1 (right_mem_Icc.mpr zero_le_one)
      rwa [one_mul] at this
  have hKIs : ∀ (s₀ : ℝ) (w₀ : E), (s₀, w₀) ∈ Ω₂ →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun q : ℝ × E => KI q.1 q.2) (s₀, w₀) := by
    intro s₀ w₀ hq
    have hfst : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞
        (Prod.fst : ℝ × E → ℝ) (s₀, w₀) := contMDiffAt_fst
    have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (Prod.snd : ℝ × E → E) (s₀, w₀) := contMDiffAt_snd
    obtain ⟨⟨hw, hb⟩, h | h⟩ := hq
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ)))
          (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun q : ℝ × E => W'.scale q.1 q.2) (s₀, w₀) :=
        (W'.contMDiffOn_scale hξ).contMDiffAt
          (prod_mem_nhds univ_mem (W'.isOpen_total.mem_nhds hw))
      have h2 := (hRis 1 _ h.2).comp (s₀, w₀) (f := fun q : ℝ × E => W'.scale q.1 q.2) h1
      have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × E => q.1⁻¹) (s₀, w₀) :=
        (contDiffAt_inv ℝ h.1).contMDiffAt.comp (s₀, w₀) hfst
      have h4 := (W.contMDiffOn_scale hξ).contMDiffAt
        (x := (s₀⁻¹, Ri 1 (W'.scale s₀ w₀)))
        (prod_mem_nhds univ_mem (W.isOpen_total.mem_nhds (hRip _ h.2).1))
      have h5 := h4.comp (s₀, w₀) (f := fun q : ℝ × E => (q.1⁻¹, Ri 1 (W'.scale q.1 q.2)))
        (h3.prodMk h2)
      refine h5.congr_of_eventuallyEq ?_
      filter_upwards [hfst.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds h.1)]
        with q hq'
      exact hKI1 q.1 hq' q.2
    · have hφ := W.pick_mem hb
      have hx := W.mem_chartBase_pick hb
      have hψ := W'.pick_mem (hBB hb)
      have hx' := W'.mem_chartBase_pick (hBB hb)
      set φ := W.pick _ hb
      set ψ := W'.pick _ (hBB hb)
      set x₀ := ξ.projection w₀ with hx₀
      have hpr : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) I ∞
          (fun q : ℝ × E => ξ.projection q.2) (s₀, w₀) :=
        (hξ.contMDiff_projection w₀).comp (s₀, w₀) hsnd
      have hco := (W'.contMDiffAt_coord hψ (W'.mem_target hψ hw hx')).comp (s₀, w₀) hsnd
      have hDom0 : ∀ τ ∈ Icc (0 : ℝ) 1, (x₀, (τ * s₀) • coord ψ w₀) ∈ Dom φ ψ := by
        intro τ hτ
        refine ⟨⟨⟨hx, hx'⟩, mem_univ _⟩, ?_⟩
        rw [mem_preimage, ← W'.scale_eq hψ hw hx']
        exact h τ hτ
      have hsi := contMDiffAt_segmentIntegral (I := I) (g := gi φ ψ) (hDomo φ hφ ψ hψ)
        (hgis φ hφ ψ hψ) (s₀, x₀, coord ψ w₀) hDom0
      have h1 := hsi.comp (s₀, w₀) (f := fun q : ℝ × E => (q.1, ξ.projection q.2, coord ψ q.2))
        (hfst.prodMk (hpr.prodMk hco))
      have h2 := (W.contMDiffOn_chart hφ).contMDiffAt (φ.open_source.mem_nhds
        (W.mem_source hφ hx (segmentIntegral (gi φ ψ) (s₀, x₀, coord ψ w₀))))
      refine (h2.comp (s₀, w₀) (f := fun q : ℝ × E => (ξ.projection q.2,
        segmentIntegral (gi φ ψ) (q.1, ξ.projection q.2, coord ψ q.2)))
        (hpr.prodMk h1)).congr_of_eventuallyEq ?_
      have ho : IsOpen {q : ℝ × E | ∀ τ : unitInterval, q.2 ∈ U ∧
          ξ.projection q.2 ∈ chartBase φ ∩ chartBase ψ ∧ W'.scale ((τ : ℝ) * q.1) q.2 ∈ T 1} := by
        refine isOpen_forall_unitInterval (S := {p : unitInterval × (ℝ × E) | p.2.2 ∈ U ∧
          ξ.projection p.2.2 ∈ chartBase φ ∩ chartBase ψ ∧
          W'.scale ((p.1 : ℝ) * p.2.1) p.2.2 ∈ T 1}) ?_
        have ho : IsOpen {p : unitInterval × (ℝ × E) | p.2.2 ∈ U ∧
            ξ.projection p.2.2 ∈ chartBase φ ∩ chartBase ψ} :=
          (hUo.inter (((isOpen_chartBase φ).inter (isOpen_chartBase ψ)).preimage hpc)).preimage
            (continuous_snd.comp continuous_snd)
        have hc : ContinuousOn (fun p : unitInterval × (ℝ × E) =>
            W'.scale ((p.1 : ℝ) * p.2.1) p.2.2) {p | p.2.2 ∈ U ∧
              ξ.projection p.2.2 ∈ chartBase φ ∩ chartBase ψ} :=
          hsc'.comp (((continuous_subtype_val.comp continuous_fst).mul
            (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)).continuousOn fun p hp => ⟨mem_univ _, hp.1⟩
        have h := hc.isOpen_inter_preimage ho (hTo 1)
        exact (by
          convert h using 1
          ext p
          exact and_assoc.symm)
      have hm : (s₀, w₀) ∈ {q : ℝ × E | ∀ τ : unitInterval, q.2 ∈ U ∧
          ξ.projection q.2 ∈ chartBase φ ∩ chartBase ψ ∧ W'.scale ((τ : ℝ) * q.1) q.2 ∈ T 1} :=
        fun τ => ⟨⟨hw, hb⟩, ⟨hx, hx'⟩, h τ τ.2⟩
      filter_upwards [ho.mem_nhds hm] with q hq'
      obtain ⟨⟨hqw, hqb⟩, ⟨hqx, hqx'⟩, -⟩ := hq' 0
      have hD : ∀ τ ∈ Icc (0 : ℝ) 1,
          (ξ.projection q.2, (τ * q.1) • coord ψ q.2) ∈ Dom φ ψ := by
        intro τ hτ
        refine ⟨⟨⟨hqx, hqx'⟩, mem_univ _⟩, ?_⟩
        rw [mem_preimage, ← W'.scale_eq hψ hqw hqx']
        exact (hq' ⟨τ, hτ⟩).2.2
      change KI q.1 q.2 = φ (ξ.projection q.2,
        segmentIntegral (gi φ ψ) (q.1, ξ.projection q.2, coord ψ q.2))
      by_cases hq0 : q.1 = 0
      · have e : segmentIntegral (gi φ ψ) (q.1, ξ.projection q.2, coord ψ q.2) =
            fderiv ℝ (gi φ ψ (ξ.projection q.2)) 0 (coord ψ q.2) := by
          simp only [segmentIntegral, hq0, mul_zero, zero_smul, intervalIntegral.integral_const,
            sub_zero, one_smul]
        rw [hq0, hKI0, ← hq0, e, hDgi φ hφ ψ hψ _ hqx hqx',
          hKieq φ hφ ψ hψ q.2 hqw hqx hqx']
      have hy : W'.scale q.1 q.2 ∈ T 1 := by
        have h := (hq' 1).2.2
        rwa [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul] at h
      have hi := hsegi φ hφ ψ hψ _ hqx hqx' q.1 (coord ψ q.2) hD
      have hi' : segmentIntegral (gi φ ψ) (q.1, ξ.projection q.2, coord ψ q.2) =
          q.1⁻¹ • gi φ ψ (ξ.projection q.2) (q.1 • coord ψ q.2) := by
        rw [← hi, inv_smul_smul₀ hq0]
      have hyp : ξ.projection (Ri 1 (W'.scale q.1 q.2)) = ξ.projection q.2 :=
        (hRip _ hy).2.trans (W'.scale_spec hqw _).2
      have e : gi φ ψ (ξ.projection q.2) (q.1 • coord ψ q.2) =
          coord φ (Ri 1 (W'.scale q.1 q.2)) := by
        rw [W'.scale_eq hψ hqw hqx']
      rw [hKI1 q.1 hq0, hi', e, W.scale_eq hφ (hRip _ hy).1 (hyp.symm ▸ hqx), hyp]
  set hi : ℝ → E → E := fun t w => if t < 1 / 2 then Ri (σ₁ t) w else KI (1 - σ₂ t) w with hhi
  set Ω : Set (ℝ × E) := {p | p.1 < 1 / 2 ∧ p.2 ∈ T (σ₁ p.1)} ∪
    {p | 1 / 4 < p.1 ∧ (1 - σ₂ p.1, p.2) ∈ Ω₂} with hΩ
  have hσ₁c : ContDiff ℝ ∞ σ₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hσ₂c : ContDiff ℝ ∞ fun t => 1 - σ₂ t := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hΩo : IsOpen Ω := by
    refine IsOpen.union ?_ ?_
    · have hc : ContinuousOn (fun p : ℝ × E => σ₁ p.1 * a (ξ.projection p.2) * Q p.2)
          (univ ×ˢ W.total) := by
        have h1 : ContinuousOn (fun p : ℝ × E => a (ξ.projection p.2) * Q p.2)
            (univ ×ˢ W.total) := fun p hp =>
          ((haQ p.2 hp.2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
        refine ((hσ₁c.continuous.comp continuous_fst).continuousOn.mul h1).congr fun p _ => ?_
        exact mul_assoc _ _ _
      have h := hc.isOpen_inter_preimage (isOpen_univ.prod W.isOpen_total)
        (isOpen_Iio (a := (1 : ℝ)))
      have e : {p : ℝ × E | p.1 < 1 / 2 ∧ p.2 ∈ T (σ₁ p.1)} =
          (univ ×ˢ W.total ∩ (fun p : ℝ × E => σ₁ p.1 * a (ξ.projection p.2) * Q p.2) ⁻¹'
            Iio 1) ∩ Prod.fst ⁻¹' Iio (1 / 2) := by
        ext p
        exact ⟨fun h => ⟨⟨⟨mem_univ _, h.2.1⟩, h.2.2⟩, h.1⟩, fun h => ⟨h.2, h.1.1.2, h.1.2⟩⟩
      rw [e]
      exact h.inter (isOpen_Iio.preimage continuous_fst)
    · exact (isOpen_Ioi.preimage continuous_fst).inter (hΩ₂o.preimage
        ((hσ₂c.continuous.comp continuous_fst).prodMk continuous_snd))
  have hov : ∀ t : ℝ, 1 / 4 < t → t < 1 / 2 → ∀ w, (1 - σ₂ t, w) ∈ Ω₂ →
      σ₁ t = 1 ∧ 1 - σ₂ t = 1 ∧ w ∈ T 1 ∧ KI 1 w = Ri 1 w := by
    intro t ht ht' w hw
    have e1 : σ₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have e2 : σ₂ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [e2, sub_zero] at hw ⊢
    have h1 := hΩ₂T 1 w hw one_ne_zero
    rw [W'.scale_one hw.1.1] at h1
    refine ⟨e1, rfl, h1, ?_⟩
    rw [hKI1 1 one_ne_zero, inv_one, W'.scale_one hw.1.1, W.scale_one (hRip _ h1).1]
  have hΩs : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ)))
      (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun p : ℝ × E => hi p.1 p.2) Ω := by
    rintro ⟨t, w⟩ hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hfst : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞
        (Prod.fst : ℝ × E → ℝ) (t, w) := contMDiffAt_fst
    have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (Prod.snd : ℝ × E → E) (t, w) := contMDiffAt_snd
    by_cases ht : t < 1 / 2
    · have hw : w ∈ T (σ₁ t) := by
        rcases hp with h | h
        · exact h.2
        · obtain ⟨e1, -, h1, -⟩ := hov t h.1 ht w h.2
          rw [e1]; exact h1
      have h1 := hsc (fun p => (√(1 - σ₁ p.1 * a (ξ.projection p.2) * Q p.2))⁻¹) t w hw.1 (by
        refine hsqrt (fun p => 1 - σ₁ p.1 * a (ξ.projection p.2) * Q p.2) (t, w)
          (by have := hw.2; change 0 < 1 - σ₁ t * a (ξ.projection w) * Q w; linarith) ?_
        have h := (haQ w hw.1).comp (t, w) (f := (Prod.snd : ℝ × E → E)) hsnd
        have hs := hσ₁c.contMDiff.contMDiffAt.comp (t, w) hfst
        have h' := (contMDiffAt_const (c := (1 : ℝ))).sub (hs.mul h)
        refine h'.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        change 1 - σ₁ p.1 * a (ξ.projection p.2) * Q p.2 =
          1 - σ₁ p.1 * (a (ξ.projection p.2) * Q p.2)
        rw [mul_assoc])
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)] with p hp'
      exact ite_eq_left hp'
    · have h2 : (1 - σ₂ t, w) ∈ Ω₂ := by
        rcases hp with h | h
        · exact absurd h.1 ht
        · exact h.2
      have h1 := (hKIs _ _ h2).comp (t, w) (f := fun p : ℝ × E => (1 - σ₂ p.1, p.2))
        ((hσ₂c.contMDiff.contMDiffAt.comp (t, w) hfst).prodMk hsnd)
      refine h1.congr_of_eventuallyEq ?_
      have ht' : (1 : ℝ) / 4 < t := by linarith [not_lt.mp ht]
      filter_upwards [hΩo.mem_nhds hp,
        continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht')] with p hp' hp''
      by_cases hpt : p.1 < 1 / 2
      · have h3 : (1 - σ₂ p.1, p.2) ∈ Ω₂ := by
          have e2 : σ₂ p.1 = 0 := Real.smoothTransition.zero_of_nonpos (by
            have : p.1 < 1 / 2 := hpt
            linarith)
          rcases hp' with h | h
          · have e1 : σ₁ p.1 = 1 := Real.smoothTransition.one_of_one_le (by
              have : (1 : ℝ) / 4 < p.1 := hp''
              linarith)
            have hw : p.2 ∈ T 1 := e1 ▸ h.2
            have hw' := hR1 _ hw
            have hb : ξ.projection p.2 ∈ B := W.proj_mem_base hw.1
            rw [e2, sub_zero]
            exact ⟨⟨hw', hb⟩, Or.inl ⟨one_ne_zero, by rwa [W'.scale_one hw']⟩⟩
          · exact h.2
        obtain ⟨e1, e2, -, e3⟩ := hov p.1 hp'' hpt p.2 h3
        change hi p.1 p.2 = KI (1 - σ₂ p.1) p.2
        rw [e2, e3, ← e1]
        exact ite_eq_left hpt
      · exact ite_eq_right hpt
  have hinvl : ∀ t, ∀ z ∈ W.total, (t, h t z) ∈ Ω ∧ hi t (h t z) = z := by
    intro t z hz
    by_cases ht : t < 1 / 2
    · have hs := hσ₁0 t
      rw [hhR t ht]
      refine ⟨Or.inl ⟨ht, hRT _ hs z hz⟩, ?_⟩
      have e : hi t (R (σ₁ t) z) = Ri (σ₁ t) (R (σ₁ t) z) := ite_eq_left ht
      rw [e, hRiR _ hs z hz]
    have e : h t z = K (1 - σ₂ t) z := ite_eq_right ht
    have e' : hi t (K (1 - σ₂ t) z) = KI (1 - σ₂ t) (K (1 - σ₂ t) z) := ite_eq_right ht
    have ht' : (1 : ℝ) / 4 < t := by linarith [not_lt.mp ht]
    rw [e, e']
    set s := 1 - σ₂ t with hs
    have hU' : K s z ∈ U := ⟨(hKm s z hz).1, by
      rw [mem_preimage, (hKm s z hz).2]; exact W.proj_mem_base hz⟩
    by_cases hs0 : s = 0
    · refine ⟨Or.inr ⟨ht', ?_⟩, ?_⟩
      · change (s, K s z) ∈ Ω₂
        refine ⟨hU', Or.inr fun τ _ => ?_⟩
        change W'.scale (τ * s) (K s z) ∈ T 1
        rw [hs0, mul_zero, W'.scale_zero (hKm 0 z hz).1, (hKm 0 z hz).2]
        have hb := W.proj_mem_base hz
        refine ⟨W.section_mem_total hb, ?_⟩
        rw [hQsec _ hb, mul_zero]
        exact zero_lt_one
      · rw [hs0, hKI0, hKiK z hz]
    have h1 := W.scale_spec hz s
    have h2 := hRT 1 zero_le_one _ h1.1
    have h3 : W'.scale s (K s z) = R 1 (W.scale s z) := by
      rw [hKpos s hs0 z hz, W'.scale_scale (hR1 _ h2), mul_inv_cancel₀ hs0,
        W'.scale_one (hR1 _ h2)]
    refine ⟨Or.inr ⟨ht', ?_⟩, ?_⟩
    · change (s, K s z) ∈ Ω₂
      exact ⟨hU', Or.inl ⟨hs0, h3 ▸ h2⟩⟩
    · rw [hKI1 s hs0, h3, hRiR 1 zero_le_one _ h1.1, W.scale_scale hz, inv_mul_cancel₀ hs0,
        W.scale_one hz]
  have hinvr : ∀ t w, (t, w) ∈ Ω → hi t w ∈ W.total ∧ h t (hi t w) = w := by
    intro t w hp
    by_cases ht : t < 1 / 2
    · have hw : w ∈ T (σ₁ t) := by
        rcases hp with h | h
        · exact h.2
        · obtain ⟨e1, -, h1, -⟩ := hov t h.1 ht w h.2
          rw [e1]; exact h1
      have e : hi t w = Ri (σ₁ t) w := ite_eq_left ht
      rw [e, hhR t ht]
      exact ⟨hRiT _ _ hw, hRRi _ _ hw⟩
    have h2 : (1 - σ₂ t, w) ∈ Ω₂ := by
      rcases hp with h | h
      · exact absurd h.1 ht
      · exact h.2
    have e : hi t w = KI (1 - σ₂ t) w := ite_eq_right ht
    have e' : ∀ z, h t z = K (1 - σ₂ t) z := fun z => ite_eq_right ht
    rw [e, e']
    set s := 1 - σ₂ t with hs
    by_cases hs0 : s = 0
    · rw [hs0, hKI0]
      exact hKKi w h2.1.1 h2.1.2
    have hy := hΩ₂T s w h2 hs0
    have h1 := (hRip _ hy).1
    have h3 := (W.scale_spec h1 s⁻¹).1
    rw [hKI1 s hs0]
    refine ⟨h3, ?_⟩
    rw [hKpos s hs0 _ h3, W.scale_scale h1, mul_inv_cancel₀ hs0, W.scale_one h1,
      hRRi 1 _ hy, W'.scale_scale h2.1.1, inv_mul_cancel₀ hs0, W'.scale_one h2.1.1]
  refine ⟨h, ?_, fun z hz => ?_, hmem, fun t x hx => ?_, ⟨hi, Ω, hΩo, hΩs, hinvl, hinvr⟩, ?_,
    fun φ hφ ψ hψ x hx hx' => ?_⟩
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hz' : ∀ᶠ p : ℝ × E in 𝓝 (t, z), p.2 ∈ W.total :=
      continuous_snd.continuousAt.preimage_mem_nhds (W.isOpen_total.mem_nhds hz)
    have hfst : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, ℝ) ∞
        (Prod.fst : ℝ × E → ℝ) (t, z) := contMDiffAt_fst
    by_cases ht : t < 1 / 2
    · have h1 : ContDiff ℝ ∞ σ₁ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
      have h2 := (hRs (σ₁ t) (hσ₁0 t) z hz).comp (t, z)
        (f := fun p : ℝ × E => (σ₁ p.1, p.2))
        ((h1.contMDiff.contMDiffAt.comp (t, z) hfst).prodMk contMDiffAt_snd)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)] with p hp
      exact hhR p.1 hp p.2
    · have h1 : ContDiff ℝ ∞ fun t => 1 - σ₂ t := contDiff_const.sub
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
      have h2 := hKs (fun p => 1 - σ₂ p.1) t z hz (h1.contMDiff.contMDiffAt.comp (t, z) hfst)
      refine h2.congr_of_eventuallyEq ?_
      have ht' : (1 : ℝ) / 4 < t := by linarith [not_lt.mp ht]
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht'), hz']
        with p hp hp'
      exact hhK p.1 hp p.2 hp'
  · have e : σ₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [hhR 0 (by norm_num), e, hR0 z hz]
  · by_cases ht : t < 1 / 2
    · rw [hhR t ht]; exact hRsec _ x hx
    · have e : h t (ξ.sectionMap x) = K (1 - σ₂ t) (ξ.sectionMap x) := ite_eq_right ht
      rw [e]; exact hKsec _ x hx
  · have e : h 1 = K 0 := funext hh1
    rw [e]
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(hKm _ z hz).1, ?_⟩
      rw [mem_preimage, (hKm _ z hz).2]
      exact W.proj_mem_base hz
    · obtain ⟨h1, h2⟩ := hKKi w hw.1 hw.2
      exact ⟨Ki w, h1, h2⟩
  · obtain ⟨L, hL1, -⟩ := hL φ hφ ψ hψ x hx hx'
    exact ⟨L, fun v => by rw [hh1]; exact hL1 v⟩

end VectorBundleNeighborhood

end Novikov
