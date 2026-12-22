module

public import Novikov.WallSurgery.Odd.HandleAttachingTube
public import Novikov.WallSurgery.Odd.HandleCap
public import Novikov.WallSurgery.Odd.HandleOld

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  HandleSphere SurgeryTube Surgery openUnitBall)
open Novikov.WallSurgery.Normal

universe u

open Novikov.SmoothCobordism (IsSmoothOpenEmbedding)

section Tube

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}
  {g : c.MorseFunction} {η : g.GradientLikeField} {a b : ℝ}
  {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

theorem nonempty_slabSurgery (D : SlabData g η a b) (j : V → c.total) (j' : W → c.total)
    (hj : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ j)
    (hj' : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞
      j')
    (hr : range j = g ⁻¹' {a}) (hr' : range j' = g ⁻¹' {b}) :
    Nonempty (SlabSurgery D j j') := by
  classical
  have hdp := D.d_pos
  have hgap := gap D
  have haI := (low_mem_Icc D).1
  have hlI := (low_mem_Icc D).2
  have hbI := (high_mem_Icc D).1
  have huI := (high_mem_Icc D).2
  have hlt : g D.p - D.d < g D.p := by linarith
  have hgt : g D.p < g D.p + D.d := by linarith
  have hap : a < g D.p := by linarith
  have hpb : g D.p < b := by linarith
  have hlev : ∀ v, g (j v) = a := fun v => by
    have h : j v ∈ g ⁻¹' {a} := hr ▸ mem_range_self v
    exact h
  have hlev' : ∀ w, g (j' w) = b := fun w => by
    have h : j' w ∈ g ⁻¹' {b} := hr' ▸ mem_range_self w
    exact h
  have hjinj : Injective j := hj.isEmbedding.injective
  have hj'inj : Injective j' := hj'.isEmbedding.injective
  obtain ⟨T, coord, hjT, hcT, hcs, hcore⟩ := exists_slabTube D j hj hr
  obtain ⟨new, hjnew, hnemb⟩ := exists_slabCap D j' hj' hr'
  obtain ⟨old, hjold, hoemb, hfromlow, holdback⟩ := exists_slabOld D j j' hj hj' hr hr' T hcore
  have hsm := shapeMap_mem_level D
  have hsph : ∀ y : HandleSphere (k + 1), ‖y.1‖ = 1 := fun y => mem_sphere_zero_iff_norm.1 y.2
  have hbx : ∀ x : openUnitBall (k + 1), ‖x.1‖ < 1 := fun x => mem_ball_zero_iff.1 x.2
  have hRS : ∀ w : W, (j' w, g D.p + D.d) ∈ levelFlowDomain g η a b D.p := fun w =>
    mem_level_high D (hlev' w) huI hgt
  have hPD : ∀ x w, (D.H (tubePoint x w), a) ∈ levelFlowDomain g η a b D.p ∧
      (D.H (tubePoint x w), g D.p - D.d) ∈ levelFlowDomain g η a b D.p ∧
      g (D.H (tubePoint x w)) = g D.p - D.d := tubePoint_mem_level D
  have hcovers : range old ∪ range new = univ := by
    refine eq_univ_of_forall fun w => ?_
    by_cases h : (j' w, a) ∈ levelFlowDomain g η a b D.p
    · exact Or.inl (hfromlow w h)
    · have hR : j' w ∈ η.rightHandSet D.p := by
        by_contra hR
        refine h (mem_low D ((hlev' w).symm ▸ hbI) (fun e => ?_) (fun h' => hR h') haI hap)
        have := hlev' w
        rw [e] at this
        exact hpb.ne this
      obtain ⟨y, hy⟩ := D.right _ hR (hlev' w)
      refine Or.inr ⟨(⟨0, mem_ball_self one_pos⟩, y), hj'inj ?_⟩
      have e : shapeMap ((0 : HandleSpace k), y.1) = (0, y.1) := by
        have hB : shapeB ((0 : HandleSpace k), y.1) = 1 := by
          unfold shapeB
          norm_num
        unfold shapeMap
        rw [hB, one_smul, smul_zero]
      rw [hjnew]
      change D.Ψ (D.H (shapeMap (0, y.1)), b) = j' w
      rw [e, ← hy]
      have h₁ := hRS w
      have h₂ := mem_level_high D (hlev' w) hbI hpb
      rw [D.Ψ_Ψ _ h₁ _ h₂]
      exact (congrArg (fun t => D.Ψ (j' w, t)) (hlev' w).symm).trans (D.Ψ_self _ h₂)
  have hmeet : ∀ (v : T.complement) (x : openUnitBall (k + 1)) (y : HandleSphere (k + 1)),
      old v = new (x, y) ↔ x.1 ≠ 0 ∧ ∃ s : HandleSphere (k + 1), x.1 = ‖x.1‖ • s.1 ∧
        v.1 = T.toFun (s, ‖x.1‖ • y.1) := by
    intro v x y
    have key : ∀ s : HandleSphere (k + 1), x.1 = ‖x.1‖ • s.1 → x.1 ≠ 0 →
        (D.H (shapeMap (x.1, y.1)), a) ∈ levelFlowDomain g η a b D.p ∧
        D.Ψ (D.H (shapeMap (x.1, y.1)), a) = j (T.toFun (s, ‖x.1‖ • y.1)) := by
      intro s hs hx0
      have hn := norm_pos_iff.2 hx0
      set w := ‖x.1‖ • y.1 with hw
      have hwn : ‖w‖ = ‖x.1‖ := by
        rw [hw, norm_smul, norm_norm, hsph y, mul_one]
      have hsq : tubeSqueeze w = w := tubeSqueeze_of_norm_le (by rw [hwn]; exact (hbx x).le)
      have hq := hsm (x.1, y.1) (hsph y) (hbx x)
      have hP := hPD s w
      set q := tubePoint s w with hqd
      set q' := shapeMap (x.1, y.1) with hq'd
      have hB := shapeB_pos (x.1, y.1)
      have hA := shapeA_pos (x.1, y.1)
      have hAB : shapeA (x.1, y.1) * shapeB (x.1, y.1) = 1 / 2 := by
        change 1 / ((1 + ‖y.1‖ ^ 2) * shapeB (x.1, y.1)) * shapeB (x.1, y.1) = 1 / 2
        rw [hsph y]
        field_simp
        ring
      have hr := one_le_tubeRadius w
      set r := tubeRadius w with hrd
      set α := shapeA (x.1, y.1) * ‖x.1‖ with hα
      have hα0 : 0 < α := mul_pos hA hn
      have hq1 : q'.1 = α • s.1 := by
        change shapeA (x.1, y.1) • x.1 = α • s.1
        conv_lhs => arg 2; rw [hs]
        rw [smul_smul]
      have hq2 : q'.2 = shapeB (x.1, y.1) • y.1 := rfl
      have hτ : q' = (Real.exp (-Real.log (r / α)) • q.1, Real.exp (Real.log (r / α)) • q.2) := by
        have hr0 : (0 : ℝ) < r := by linarith
        have hαr : 0 < r / α := div_pos hr0 hα0
        rw [Real.exp_neg, Real.exp_log hαr, inv_div]
        refine Prod.ext ?_ ?_
        · change q'.1 = (α / r) • (r • s.1)
          rw [hq1, smul_smul, div_mul_cancel₀ α hr0.ne']
        · change q'.2 = (r / α) • ((2 * r)⁻¹ • tubeSqueeze w)
          rw [hq2, hsq, hw, smul_smul, smul_smul]
          have h : α * shapeB (x.1, y.1) = ‖x.1‖ / 2 := by
            rw [hα, mul_right_comm, hAB]
            ring
          have e : r / α * (2 * r)⁻¹ * ‖x.1‖ = shapeB (x.1, y.1) := by
            have h' : ‖x.1‖ = 2 * (α * shapeB (x.1, y.1)) := by
              rw [h]
              ring
            have hα' : α ≠ 0 := hα0.ne'
            have hr' : r ≠ 0 := hr0.ne'
            conv_lhs => arg 2; rw [h']
            field_simp
          rw [e]
      have horb := D.orbit q q' (Real.log (r / α)) (tubePoint_mem s w) hq.1 hτ
        (tubePoint_ne_zero s w)
      rw [hq.2.1] at horb
      have h₁ : (D.H q, g D.p + D.d) ∈ levelFlowDomain g η a b D.p := by
        have hgq : g (D.H q) ∈ Icc a b := hP.2.2.symm ▸ hlI
        refine ⟨hgq, huI, hP.1.2.2.1, fun h => ?_, fun _ => hgt⟩
        have hL : D.H q ∈ η.leftHandSet D.p → False := by
          refine D.not_left q (tubePoint_mem s w) fun h₂ => ?_
          have h₃ : (2 * r)⁻¹ • tubeSqueeze w = 0 := h₂
          rw [hsq] at h₃
          have hw0 : w = 0 :=
            (smul_eq_zero.1 h₃).resolve_left (inv_ne_zero (by positivity))
          rw [hw0, norm_zero] at hwn
          exact hn.ne hwn
        exact (hL h).elim
      have h₂ : (D.H q', a) ∈ levelFlowDomain g η a b D.p := by
        rw [← horb]
        exact (D.mem_Ψ _ h₁ a).2 hP.1
      refine ⟨h₂, ?_⟩
      rw [hjT]
      change D.Ψ (D.H q', a) = D.Ψ (D.H q, a)
      rw [← horb, D.Ψ_Ψ _ h₁ _ hP.1]
    constructor
    · intro h
      have hq := hsm (x.1, y.1) (hsph y) (hbx x)
      have h₁ := (holdback v).1
      have h₂ := (holdback v).2
      have hjn' : j' (old v) = D.Ψ (D.H (shapeMap (x.1, y.1)), b) := by rw [h, hjnew]
      rw [hjn'] at h₁ h₂
      have h₃ := (D.mem_Ψ _ hq.2.2.1 a).1 h₁
      have hx0 : x.1 ≠ 0 := by
        intro hx0
        have hmem : D.H (shapeMap (x.1, y.1)) ∈ η.rightHandSet D.p := by
          have e : shapeMap (x.1, y.1) = (0, y.1) := by
            have hB : shapeB (x.1, y.1) = 1 := by
              unfold shapeB
              rw [hx0]
              norm_num
            unfold shapeMap
            rw [hB, one_smul]
            change (shapeA (x.1, y.1) • x.1, y.1) = (0, y.1)
            rw [hx0, smul_zero]
          rw [e]
          exact D.mem_right y.1 (norm_ne_zero_iff.1 (by rw [hsph y]; exact one_ne_zero))
            (by rw [hsph y]; norm_num)
        exact hap.not_gt (h₃.2.2.2.2 hmem)
      have hn := norm_pos_iff.2 hx0
      set s : HandleSphere (k + 1) := ⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.2
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩ with hs
      have hsx : x.1 = ‖x.1‖ • s.1 := by
        rw [hs]
        change x.1 = ‖x.1‖ • ‖x.1‖⁻¹ • x.1
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      refine ⟨hx0, s, hsx, hjinj ?_⟩
      rw [← h₂, D.Ψ_Ψ _ hq.2.2.1 _ h₃]
      exact (key s hsx hx0).2
    · rintro ⟨hx0, s, hs, hv⟩
      have h := key s hs hx0
      have hq := hsm (x.1, y.1) (hsph y) (hbx x)
      refine hj'inj ?_
      rw [hjold, hjnew, hv, ← h.2, D.Ψ_Ψ _ h.1 _ hq.2.2.1]
  exact ⟨{
    T := T
    s := { old := old, new := new, old_isSmoothOpenEmbedding := hoemb,
           new_isSmoothOpenEmbedding := hnemb, covers := hcovers, old_eq_new := hmeet }
    coord := coord
    j_T := hjT
    j'_old := hjold
    j'_new := fun x y => hjnew (x, y)
    coord_T := hcT
    mem_upper := fun v => by
      refine mem_high D ((hlev v.1).symm ▸ haI) (fun e => ?_) (fun h => v.2 ((hcore v.1).2 h))
        hbI hpb
      have := hlev v.1
      rw [e] at this
      exact hap.ne' this
    contMDiffOn_coord := hcs }⟩

end Tube

end Novikov.WallSurgery.Odd
