module

public import Novikov.WallSurgery.Odd.HandleTube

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

theorem exists_slabOld (D : SlabData g η a b) (j : V → c.total) (j' : W → c.total)
    (hj : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ j)
    (hj' : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞
      j')
    (hr : range j = g ⁻¹' {a}) (hr' : range j' = g ⁻¹' {b}) (T : SurgeryTube V (k + 1) k)
    (hcore : ∀ v : V, v ∈ T.core ↔ j v ∈ η.leftHandSet D.p) :
    ∃ old : T.complement → W,
      (∀ v : T.complement, j' (old v) = D.Ψ (j v.1, b)) ∧
      IsSmoothOpenEmbedding (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) old ∧
      (∀ w : W, (j' w, a) ∈ levelFlowDomain g η a b D.p → ∃ v, old v = w) ∧
      ∀ v : T.complement, (j' (old v), a) ∈ levelFlowDomain g η a b D.p ∧
        D.Ψ (j' (old v), a) = j v.1 := by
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
  have hHs : ContMDiffOn 𝓘(ℝ, HandleSpace k × HandleSpace k) (cobordismModel (2 * k + 1)) ∞ D.H
      (handleBox k) := D.smooth_H
  have hboxo : IsOpen (handleBox k) := isOpen_ball.prod isOpen_ball
  have hup : ∀ v : V, v ∈ T.complement → (j v, b) ∈ levelFlowDomain g η a b D.p := by
    intro v hv
    refine mem_high D ((hlev v).symm ▸ haI) (fun e => ?_) (fun h => hv ((hcore v).2 h)) hbI hpb
    have := hlev v
    rw [e] at this
    exact hap.ne' this
  have hjo : ∀ v : T.complement, D.Ψ (j v.1, b) ∈ range j' := fun v => by
    rw [hr']
    exact D.value_Ψ _ (hup v.1 v.2)
  set old : T.complement → W := fun v => Classical.choose (hjo v) with hold
  have hjold : ∀ v, j' (old v) = D.Ψ (j v.1, b) := fun v => Classical.choose_spec (hjo v)
  have hsph : ∀ y : HandleSphere (k + 1), ‖y.1‖ = 1 := fun y => mem_sphere_zero_iff_norm.1 y.2
  have hRS : ∀ w : W, (j' w, g D.p + D.d) ∈ levelFlowDomain g η a b D.p := fun w =>
    mem_level_high D (hlev' w) huI hgt
  have hflow' : ContMDiff (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ fun w => D.Ψ
      (j' w, g D.p + D.d) :=
    contMDiffOn_univ.1 (contMDiff_flow_level D hj'.contMDiff.contMDiffOn contMDiffOn_const
      fun w _ => hRS w)
  have holdback : ∀ v : T.complement, (j' (old v), a) ∈ levelFlowDomain g η a b D.p ∧
      D.Ψ (j' (old v), a) = j v.1 := by
    intro v
    have h₁ := hup v.1 v.2
    have h₂ := mem_level_low D (hlev v.1) haI hap
    have hm := (D.mem_Ψ _ h₁ a).2 h₂
    rw [← hjold] at hm
    refine ⟨hm, ?_⟩
    rw [hjold, D.Ψ_Ψ _ h₁ _ h₂]
    exact (congrArg (fun t => D.Ψ (j v.1, t)) (hlev v.1).symm).trans (D.Ψ_self _ h₂)
  have hfromlow : ∀ w : W, (j' w, a) ∈ levelFlowDomain g η a b D.p →
      ∃ v : T.complement, old v = w := by
    intro w h
    have hg : g (D.Ψ (j' w, a)) = a := D.value_Ψ _ h
    have hm : D.Ψ (j' w, a) ∈ range j := by
      rw [hr]
      exact hg
    obtain ⟨v, hv⟩ := hm
    have hbb := mem_level_high D (hlev' w) hbI hpb
    have h₁ : (j v, b) ∈ levelFlowDomain g η a b D.p := by
      rw [hv]
      exact (D.mem_Ψ _ h b).2 hbb
    have hvc : v ∈ T.complement := fun hc =>
      hpb.not_gt (h₁.2.2.2.1 ((hcore v).1 hc))
    refine ⟨⟨v, hvc⟩, hj'inj ?_⟩
    rw [hjold]
    change D.Ψ (j v, b) = j' w
    rw [hv, D.Ψ_Ψ _ h _ hbb]
    exact (congrArg (fun t => D.Ψ (j' w, t)) (hlev' w).symm).trans (D.Ψ_self _ hbb)
  have holds : ContMDiff (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ old := by
    have h : ContMDiff (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ (j' ∘ old) := by
      rw [show j' ∘ old = fun v : T.complement => D.Ψ (j v.1, b) from funext hjold]
      exact contMDiffOn_univ.1 (contMDiff_flow_level D
        (hj.contMDiff.comp contMDiff_subtype_val).contMDiffOn contMDiffOn_const
        fun v _ => hup v.1 v.2)
    exact Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding hj' h
  have holdinj : Injective old := by
    intro v v' h
    have e := (holdback v).2
    rw [h, (holdback v').2] at e
    exact Subtype.ext (hjinj e.symm)
  set tgt : Set W := {w | (j' w, a) ∈ levelFlowDomain g η a b D.p} with htgt
  have htgto : IsOpen tgt := by
    have e : tgtᶜ = (fun w => D.Ψ (j' w, g D.p + D.d)) ⁻¹'
        (range fun y : HandleSphere (k + 1) => D.H (0, y.1)) := by
      ext w
      have hbox : ∀ y : HandleSphere (k + 1), ((0 : HandleSpace k), y.1) ∈ handleBox k :=
        fun y => ⟨mem_ball_self (by norm_num),
          mem_ball_zero_iff.2 (by rw [hsph y]; norm_num)⟩
      have hiff : w ∈ tgt ↔ j' w ∈ η.rightHandSet D.p → False := by
        constructor
        · intro h hR
          exact hap.not_gt (h.2.2.2.2 hR)
        · intro h
          refine mem_low D ((hlev' w).symm ▸ hbI) (fun e => ?_) h haI hap
          have := hlev' w
          rw [e] at this
          exact hpb.ne this
      change w ∉ tgt ↔ D.Ψ (j' w, g D.p + D.d) ∈
        range fun y : HandleSphere (k + 1) => D.H (0, y.1)
      rw [hiff]
      constructor
      · intro h
        have hR : j' w ∈ η.rightHandSet D.p := by
          by_contra hR
          exact h fun h' => hR h'
        obtain ⟨y, hy⟩ := D.right _ hR (hlev' w)
        exact ⟨y, hy.symm⟩
      · rintro ⟨y, hy⟩ h
        have hy' : D.H (0, y.1) = D.Ψ (j' w, g D.p + D.d) := hy
        have hym : D.H (0, y.1) ∈ η.rightHandSet D.p :=
          D.mem_right y.1 (norm_ne_zero_iff.1 (by rw [hsph y]; exact one_ne_zero))
            (by rw [hsph y]; norm_num)
        have h₁ := hRS w
        have haD : (j' w, a) ∈ levelFlowDomain g η a b D.p := hiff.2 h
        have h₂ := (D.mem_Ψ _ h₁ a).2 haD
        rw [← hy'] at h₂
        exact hap.not_gt (h₂.2.2.2.2 hym)
    rw [← isClosed_compl_iff, e]
    refine IsClosed.preimage hflow'.continuous (IsCompact.isClosed ?_)
    refine isCompact_range (hHs.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun y => ?_)
    exact ⟨mem_ball_self (by norm_num), mem_ball_zero_iff.2 (by rw [hsph y]; norm_num)⟩
  have holdld : IsLocalDiffeomorph (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ old :=
      by
    intro v
    have hex : ∀ w ∈ tgt, ∃ u : T.complement, old u = w := fun w hw => hfromlow w hw
    set inv : W → T.complement := fun w => if h : ∃ u, old u = w then h.choose else v with hinv
    have hinvold : ∀ u, inv (old u) = u := by
      intro u
      have h : ∃ u', old u' = old u := ⟨u, rfl⟩
      change (if h : ∃ u', old u' = old u then h.choose else v) = u
      rw [dite_eq_left h]
      exact holdinj h.choose_spec
    have holdinv : ∀ w ∈ tgt, old (inv w) = w := by
      intro w hw
      obtain ⟨u, hu⟩ := hex w hw
      rw [← hu, hinvold]
    have hmaps : ∀ u, old u ∈ tgt := fun u => (holdback u).1
    have hinvs : ContMDiffOn (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ inv tgt := by
      intro w hw
      refine ContMDiffAt.contMDiffWithinAt ?_
      set U : TopologicalSpace.Opens W := ⟨tgt, htgto⟩ with hU
      have hsub : ContMDiff (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ fun y : U =>
          (inv y.1).1 := by
        have h : ContMDiff (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ (j ∘ fun y :
            U => (inv y.1).1) := by
          have e : (j ∘ fun y : U => (inv y.1).1) = fun y : U => D.Ψ (j' y.1, a) := by
            funext y
            have h₁ := (holdback (inv y.1)).2
            rw [holdinv _ y.2] at h₁
            exact h₁.symm
          rw [e]
          exact contMDiffOn_univ.1 (contMDiff_flow_level D
            (hj'.contMDiff.comp contMDiff_subtype_val).contMDiffOn contMDiffOn_const
            fun y _ => y.2)
        exact Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding hj h
      have h₁ : ContMDiffAt (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ (fun y =>
          (inv y).1) w :=
        (contMDiffAt_subtype_iff (U := U) (x := ⟨w, hw⟩)).1 (hsub.contMDiffAt)
      exact contMDiffAt_codRestrict_opens h₁ T.complement fun y => (inv y).2
    let Φ : PartialDiffeomorph (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) T.complement
        W ∞ :=
      { toFun := old
        invFun := inv
        source := univ
        target := tgt
        map_source' := fun u _ => hmaps u
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun u _ => hinvold u
        right_inv' := fun w hw => holdinv w hw
        open_source := isOpen_univ
        open_target := htgto
        contMDiffOn_toFun := holds.contMDiffOn
        contMDiffOn_invFun := hinvs }
    exact Φ.isLocalDiffeomorphAt (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞
      (mem_univ v)
  have holdo : IsOpenEmbedding old :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap holds.continuous holdinj holdld.isOpenMap
  exact ⟨old, hjold, ⟨holdo, holdld⟩, hfromlow, holdback⟩

end Tube

end Novikov.WallSurgery.Odd
