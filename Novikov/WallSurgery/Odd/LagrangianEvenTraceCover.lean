module

public import Novikov.WallSurgery.Odd.LagrangianEvenTraceStep

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism
open WithLp

universe u v

section Trace

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k} {s : Surgery T V'}
  {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c)

attribute [local irreducible] bodyMap

theorem traceHandle_eq_collar (p : handleDisc k × handleDisc k) (x : V) (t : unitInterval) :
    traceHandle τ p = traceCollar τ (x, t) ↔
      t = 1 ∧ ∃ a : HandleSphere (k + 1), a.1 = p.1.1 ∧ x = T.toFun (a, p.2.1) := by
  have hb := mem_closedBall_zero_iff.1 p.2.2
  have ha := mem_closedBall_zero_iff.1 p.1.2
  have hn : ‖(1 / 2 : ℝ) • p.1.1‖ = ‖p.1.1‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have key : ∀ a : HandleSphere (k + 1),
      cylinderPush τ (T.toFun (a, p.2.1), 1) =
        cylinderChart τ (a, handlePoint (1 / 2) (by norm_num) (discShrink p.2.1)
          (norm_discShrink_le hb)) := by
    intro a
    rw [← cylinderChart_halfPack_zero, cylinderPush_chart, handlePoint_discShrink _ hb]
  rw [eq_comm, traceHandle_apply, traceCollar_apply]
  refine (old_eq_bodyMap τ ⟨cylinderPush τ (x, t), cylinderPush_mem_complement τ (x, t)⟩
    (traceArg p).1 (traceArg p).2).trans ?_
  change (1 / 2 : ℝ) • p.1.1 ≠ 0 ∧ (∃ a : HandleSphere (k + 1),
    (1 / 2 : ℝ) • p.1.1 = ‖(1 / 2 : ℝ) • p.1.1‖ • a.1 ∧ cylinderPush τ (x, t) =
      cylinderChart τ (a, handlePoint ‖(1 / 2 : ℝ) • p.1.1‖ (norm_nonneg _) (discShrink p.2.1)
        (norm_discShrink_le hb))) ↔ _
  constructor
  · rintro ⟨-, a, hx, hp⟩
    have hmem : (x, t) ∈ range (cylinderChart τ) := by
      by_contra h
      rw [cylinderPush_of_notMem τ h] at hp
      exact h ⟨_, hp.symm⟩
    obtain ⟨⟨a', v⟩, hv⟩ := hmem
    have hp' := hp
    rw [← hv, cylinderPush_chart] at hp'
    have e' := (isOpenEmbedding_cylinderChart τ).injective hp'
    have hr := half_le_radius_halfPush v
    rw [show halfPush v = _ from (Prod.ext_iff.1 e').2, radius_handlePoint, hn] at hr
    have h1 : ‖p.1.1‖ = 1 := le_antisymm ha (by linarith)
    have h12 : ‖(1 / 2 : ℝ) • p.1.1‖ = 1 / 2 := by rw [hn, h1]
    have hpt : handlePoint ‖(1 / 2 : ℝ) • p.1.1‖ (norm_nonneg _) (discShrink p.2.1)
          (norm_discShrink_le hb) =
        handlePoint (1 / 2) (by norm_num) (discShrink p.2.1) (norm_discShrink_le hb) := by
      congr 1
    rw [hpt, ← key] at hp
    have e := Prod.ext_iff.1 (injective_cylinderPush τ hp)
    refine ⟨e.2, a, ?_, e.1⟩
    rw [h12] at hx
    exact (smul_right_injective (EuclideanSpace ℝ (Fin (k + 1)))
      (by norm_num : (1 / 2 : ℝ) ≠ 0) hx).symm
  · rintro ⟨rfl, a, hap, rfl⟩
    have h1 : ‖p.1.1‖ = 1 := by
      rw [← hap]
      exact mem_sphere_zero_iff_norm.1 a.2
    have h12 : ‖(1 / 2 : ℝ) • p.1.1‖ = 1 / 2 := by rw [hn, h1]
    refine ⟨?_, a, ?_, ?_⟩
    · rw [← norm_ne_zero_iff, h12]
      norm_num
    · rw [h12, hap]
    · rw [key]
      congr 2
      congr 1
      exact h12.symm

theorem range_traceCollar_union_range_traceHandle :
    range (traceCollar τ) ∪ range (traceHandle τ) = univ := by
  have body : ∀ (x : openUnitBall (k + 1)) (z : handleDisc k),
      bodyMap τ (x, z) ∈ range (traceCollar τ) ∪ range (traceHandle τ) := by
    intro x z
    have hz := mem_closedBall_zero_iff.1 z.2
    rcases le_or_gt ‖x.1‖ (1 / 2) with h | h
    · have h2 : ‖(2 : ℝ) • x.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith
      refine Or.inr ⟨(⟨(2 : ℝ) • x.1, mem_closedBall_zero_iff.2 h2⟩,
        ⟨discGrow z.1, mem_closedBall_zero_iff.2 (norm_discGrow_le _)⟩), ?_⟩
      rw [traceHandle_apply]
      refine congrArg (bodyMap τ) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · change (1 / 2 : ℝ) • (2 : ℝ) • x.1 = x.1
        rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      · exact discShrink_discGrow hz
    · have hx0 : ‖x.1‖ ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h).ne'
      set a : HandleSphere (k + 1) := ⟨‖x.1‖⁻¹ • x.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]⟩
      set v := handlePoint ‖x.1‖ (norm_nonneg _) z.1 hz with hv
      have hr : 1 / 2 ≤ radius v := by
        rw [hv, radius_handlePoint]
        exact h.le
      obtain ⟨w, hw⟩ := mem_range_cylinderPush_of_chart τ a v hr
      refine Or.inl ⟨w, ?_⟩
      rw [traceCollar_apply]
      refine (old_eq_bodyMap τ ⟨cylinderPush τ w, cylinderPush_mem_complement τ w⟩ x z).2
        ⟨norm_ne_zero_iff.1 hx0, a, ?_, hw⟩
      exact (smul_inv_smul₀ hx0 x.1).symm
  refine eq_univ_of_forall fun y => ?_
  have hy : y ∈ range τ.handle.old ∪ range τ.handle.disc ∪ range τ.handle.rim :=
    (Set.ext_iff.1 τ.handle.covers y).2 (mem_univ y)
  rcases hy with (⟨a, rfl⟩ | ⟨⟨x, z⟩, rfl⟩) | ⟨⟨x, p⟩, rfl⟩
  · by_cases h : (show V × unitInterval from a.1) ∈ range (cylinderPush τ)
    · obtain ⟨w, hw⟩ := h
      exact Or.inl ⟨w, (traceCollar_apply τ w).trans (congrArg τ.handle.old (Subtype.ext hw))⟩
    have hm : (show V × unitInterval from a.1) ∈ range (cylinderChart τ) := by
      by_contra hc
      exact h ⟨_, cylinderPush_of_notMem τ hc⟩
    obtain ⟨⟨a', v⟩, hv⟩ := hm
    have hr : radius v < 1 / 2 := by
      by_contra hc
      refine h ?_
      rw [← hv]
      exact mem_range_cylinderPush_of_chart τ a' v (not_lt.1 hc)
    have hr0 : radius v ≠ 0 := by
      intro h0
      have hv0 : v = halfSpaceOrigin (k + 2) := by
        refine Subtype.ext ?_
        have h₃ : toLp 2 v.1 = 0 := norm_eq_zero.1 h0
        exact congrArg ofLp h₃
      refine a.2 ⟨a', ?_⟩
      rw [hv0] at hv
      exact hv
    have hxn : ‖radius v • a'.1‖ = radius v := by
      rw [norm_smul, Real.norm_of_nonneg (radius_nonneg v), mem_sphere_zero_iff_norm.1 a'.2,
        mul_one]
    set x : openUnitBall (k + 1) := ⟨radius v • a'.1, mem_ball_zero_iff.2 (by
      rw [hxn]
      exact hr.trans (by norm_num))⟩
    have hx : ‖x.1‖ = radius v := hxn
    have e : τ.handle.old a = bodyMap τ (x, ⟨stereo v,
        mem_closedBall_zero_iff.2 (norm_stereo_le v)⟩) := by
      refine (old_eq_bodyMap τ a x ⟨stereo v,
        mem_closedBall_zero_iff.2 (norm_stereo_le v)⟩).2 ⟨?_, a', ?_, ?_⟩
      · rw [← norm_ne_zero_iff, hx]
        exact hr0
      · rw [hx]
      · rw [← hv]
        refine congrArg (fun u => cylinderChart τ (a', u)) ?_
        refine (handlePoint_radius_stereo v hr0 (radius_nonneg v) (norm_stereo_le v)).symm.trans ?_
        congr 1
        exact hx.symm
    rw [e]
    exact body _ _
  · have hz : ‖z.1‖ < 1 := mem_ball_zero_iff.1 z.2
    have e := body x ⟨z.1, mem_closedBall_zero_iff.2 hz.le⟩
    rw [bodyMap_disc τ x ⟨z.1, mem_closedBall_zero_iff.2 hz.le⟩ hz] at e
    exact e
  · have e := body x ⟨rimPoint p, mem_closedBall_zero_iff.2 (norm_rimPoint_le p)⟩
    rw [bodyMap_rimPoint τ x p] at e
    exact e

end Trace

end Novikov.WallSurgery.Odd
