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

theorem exists_slabTube (D : SlabData g η a b) (j : V → c.total)
    (hj : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ j)
    (hr : range j = g ⁻¹' {a}) :
    ∃ (T : SurgeryTube V (k + 1) k) (coord : V → HandleSpace k × HandleSpace k),
      (∀ x w, j (T.toFun (x, w)) = D.Ψ (D.H (tubePoint x w), a)) ∧
      (∀ x w, coord (T.toFun (x, w)) = (x.1, tubeSqueeze w)) ∧
      ContMDiffOn (manifoldModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ coord
        (range T.toFun) ∧
      ∀ v : V, v ∈ T.core ↔ j v ∈ η.leftHandSet D.p := by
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
  have hjinj : Injective j := hj.isEmbedding.injective
  have hHs : ContMDiffOn 𝓘(ℝ, HandleSpace k × HandleSpace k) (cobordismModel (2 * k + 1)) ∞ D.H
      (handleBox k) := D.smooth_H
  have hboxo : IsOpen (handleBox k) := isOpen_ball.prod isOpen_ball
  have hPD : ∀ x w, (D.H (tubePoint x w), a) ∈ levelFlowDomain g η a b D.p ∧
      (D.H (tubePoint x w), g D.p - D.d) ∈ levelFlowDomain g η a b D.p ∧
      g (D.H (tubePoint x w)) = g D.p - D.d := tubePoint_mem_level D
  have hjx : ∀ x w, D.Ψ (D.H (tubePoint x w), a) ∈ range j := fun x w => by
    rw [hr]
    exact D.value_Ψ _ (hPD x w).1
  set Tf : HandleSphere (k + 1) × HandleSpace k → V := fun z =>
    Classical.choose (hjx z.1 z.2) with hTf
  have hjT : ∀ z, j (Tf z) = D.Ψ (D.H (tubePoint z.1 z.2), a) := fun z =>
    Classical.choose_spec (hjx z.1 z.2)
  have hTs : ContMDiff ((𝓡 k).prod (𝓡 (k + 1))) (manifoldModel (2 * k + 1)) ∞ Tf := by
    have hH : ContMDiff ((𝓡 k).prod (𝓡 (k + 1))) (cobordismModel (2 * k + 1)) ∞
        fun z : HandleSphere (k + 1) × HandleSpace k => D.H (tubePoint z.1 z.2) :=
      hHs.comp_contMDiff contMDiff_tubePoint fun z => tubePoint_mem z.1 z.2
    have h : ContMDiff ((𝓡 k).prod (𝓡 (k + 1))) (cobordismModel (2 * k + 1)) ∞ (j ∘ Tf) := by
      rw [show j ∘ Tf = fun z => D.Ψ (D.H (tubePoint z.1 z.2), a) from funext hjT]
      exact contMDiffOn_univ.1 (contMDiff_flow_level D hH.contMDiffOn contMDiffOn_const
        fun z _ => (hPD z.1 z.2).1)
    exact Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding hj h
  set coord : V → HandleSpace k × HandleSpace k := fun v =>
    tubeDecode (D.K (D.Ψ (j v, g D.p - D.d))) with hcoord
  have hback : ∀ z, D.Ψ (j (Tf z), g D.p - D.d) = D.H (tubePoint z.1 z.2) := by
    intro z
    rw [hjT, D.Ψ_Ψ _ (hPD z.1 z.2).1 _ (hPD z.1 z.2).2.1]
    have h := D.Ψ_self _ (hPD z.1 z.2).2.1
    exact (congrArg (fun t => D.Ψ (D.H (tubePoint z.1 z.2), t))
      (hPD z.1 z.2).2.2.symm).trans h
  have hcT : ∀ z, coord (Tf z) = (z.1.1, tubeSqueeze z.2) := by
    intro z
    change tubeDecode (D.K (D.Ψ (j (Tf z), g D.p - D.d))) = _
    rw [hback, D.K_H _ (tubePoint_mem z.1 z.2), tubeDecode_tubePoint]
  have hflow : ContMDiff (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ fun v => D.Ψ (j
      v, g D.p - D.d) :=
    contMDiffOn_univ.1 (contMDiff_flow_level D hj.contMDiff.contMDiffOn contMDiffOn_const
      fun v _ => mem_level_low D (hlev v) hlI hlt)
  have hcs : ∀ z, ContMDiffAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞
      coord (Tf z) := by
    intro z
    have hO : D.Ψ (j (Tf z), g D.p - D.d) ∈ D.O := by
      rw [hback]
      exact D.map_H (tubePoint_mem z.1 z.2)
    have hK : ContMDiffAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞
        (fun v => D.K (D.Ψ (j v, g D.p - D.d))) (Tf z) :=
      (D.smooth_K.contMDiffAt (D.isOpen_O.mem_nhds hO)).comp (Tf z) hflow.contMDiffAt
    have h1 : (D.K (D.Ψ (j (Tf z), g D.p - D.d))).1 ≠ 0 := by
      rw [hback, D.K_H _ (tubePoint_mem z.1 z.2)]
      intro h
      have h' := norm_tubePoint_fst z.1 z.2
      rw [h, norm_zero] at h'
      linarith [one_le_tubeRadius z.2]
    have hopen : IsOpen {q : HandleSpace k × HandleSpace k | q.1 ≠ 0} :=
      isOpen_ne.preimage continuous_fst
    have hd := (contDiffOn_tubeDecode (k := k)).contDiffAt (hopen.mem_nhds h1)
    exact hd.contMDiffAt.comp (Tf z) hK
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × HandleSpace k) =
      Module.finrank ℝ (Fin (2 * k + 1) → ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]
    omega
  have hTinj : Injective Tf := by
    intro z z' h
    have h' := congrArg coord h
    rw [hcT, hcT] at h'
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (Subtype.ext h₁) (injective_tubeSqueeze h₂)
  have hTd : ∀ z, Injective (mfderiv ((𝓡 k).prod (𝓡 (k + 1))) (manifoldModel (2 * k + 1)) Tf z) :=
      by
    intro z u v huv
    have : Fact (Module.finrank ℝ (HandleSpace k) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hT := hTs.mdifferentiableAt (x := z) (by simp)
    have key : ∀ (L : HandleSpace k × HandleSpace k →L[ℝ] HandleSpace k)
        (f : HandleSphere (k + 1) × HandleSpace k → HandleSpace k),
        (fun y => L (coord (Tf y))) = f →
        mfderiv ((𝓡 k).prod (𝓡 (k + 1))) 𝓘(ℝ, HandleSpace k) f z u =
          mfderiv ((𝓡 k).prod (𝓡 (k + 1))) 𝓘(ℝ, HandleSpace k) f z v := by
      intro L f hf
      have hg : MDifferentiableAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k)
          (fun x => L (coord x)) (Tf z) :=
        L.differentiableAt.mdifferentiableAt.comp (Tf z) ((hcs z).mdifferentiableAt (by simp))
      have h₁ := mfderiv_comp (I' := manifoldModel (2 * k + 1)) z hg hT
      have e : (fun x => L (coord x)) ∘ Tf = f := hf
      rw [e] at h₁
      have hu := DFunLike.congr_fun h₁ u
      have hv := DFunLike.congr_fun h₁ v
      exact hu.trans ((congrArg _ huv).trans hv.symm)
    have h₁ := key (ContinuousLinearMap.fst ℝ _ _) (Subtype.val ∘ Prod.fst)
      (funext fun y => congrArg Prod.fst (hcT y))
    have h₂ := key (ContinuousLinearMap.snd ℝ _ _) (tubeSqueeze ∘ Prod.snd)
      (funext fun y => congrArg Prod.snd (hcT y))
    have hs : MDifferentiableAt (𝓡 k) 𝓘(ℝ, HandleSpace k)
        (Subtype.val : HandleSphere (k + 1) → HandleSpace k) z.1 :=
      (contMDiff_coe_sphere (n := k) (E := HandleSpace k) (m := ∞)).mdifferentiableAt (by simp)
    have hq : MDifferentiableAt (𝓡 (k + 1)) 𝓘(ℝ, HandleSpace k) (tubeSqueeze (E := HandleSpace k))
        z.2 := (contDiff_tubeSqueeze.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have d₁ := mfderiv_comp (I' := 𝓡 k) z hs
      (mdifferentiableAt_fst : MDifferentiableAt ((𝓡 k).prod (𝓡 (k + 1)))
        (𝓡 k) Prod.fst z)
    have d₂ := mfderiv_comp (I' := 𝓡 (k + 1)) z hq
      (mdifferentiableAt_snd : MDifferentiableAt ((𝓡 k).prod (𝓡 (k + 1)))
        (𝓡 (k + 1)) Prod.snd z)
    rw [mfderiv_fst] at d₁
    rw [mfderiv_snd] at d₂
    have e₁ := (DFunLike.congr_fun d₁ u).symm.trans (h₁.trans (DFunLike.congr_fun d₁ v))
    have e₂ := (DFunLike.congr_fun d₂ u).symm.trans (h₂.trans (DFunLike.congr_fun d₂ v))
    refine Prod.ext (injective_mvfderiv_subtypeVal_sphere z.1 e₁) ?_
    have hinj : Injective (mfderiv (𝓡 (k + 1)) 𝓘(ℝ, HandleSpace k)
        (tubeSqueeze (E := HandleSpace k)) z.2) := by
      rw [mfderiv_eq_fderiv]
      exact injective_fderiv_tubeSqueeze z.2
    exact hinj e₂
  have hTb : ∀ z, Bijective (mfderiv ((𝓡 k).prod (𝓡 (k + 1))) (manifoldModel (2 * k + 1)) Tf z) :=
      by
    intro z
    refine ⟨hTd z, ?_⟩
    set L : (EuclideanSpace ℝ (Fin k) × HandleSpace k) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
      mfderiv ((𝓡 k).prod (𝓡 (k + 1))) (manifoldModel (2 * k + 1)) Tf z with hL
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      hfr).1 (hTd z)
  have hTint : ∀ z, (manifoldModel (2 * k + 1)).IsInteriorPoint (Tf z) := fun z =>
    isInteriorPoint_of_surjective BoundarylessManifold.isInteriorPoint (hTs.mdifferentiableAt (by
        simp)) (hTb z).2
  have hTld : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 (k + 1))) (manifoldModel (2 * k + 1)) ∞ Tf := by
    exact isLocalDiffeomorph_of_bijective_mfderiv hTs hTb hTint
  have hTo : IsOpenEmbedding Tf :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hTs.continuous hTinj hTld.isOpenMap
  set T : SurgeryTube V (k + 1) k :=
    { dim_eq := by omega, toFun := Tf, isSmoothOpenEmbedding := ⟨hTo, hTld⟩ } with hT
  have hcore : ∀ v : V, v ∈ T.core ↔ j v ∈ η.leftHandSet D.p := by
    intro v
    have h0 : ∀ x : HandleSphere (k + 1), tubePoint x 0 = (x.1, 0) := by
      intro x
      have hz : tubeSqueeze (0 : HandleSpace k) = 0 := tubeSqueeze_of_norm_le (by simp)
      have hr1 : tubeRadius (0 : HandleSpace k) = 1 := by
        unfold tubeRadius
        rw [hz, norm_zero]
        norm_num
      unfold tubePoint
      rw [hr1, hz, one_smul, smul_zero]
    constructor
    · rintro ⟨x, rfl⟩
      change j (Tf (x, 0)) ∈ _
      have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
      have hmem : D.H (x.1, 0) ∈ η.leftHandSet D.p :=
        D.mem_left x.1 (norm_ne_zero_iff.1 (by rw [hx1]; exact one_ne_zero)) (by rw [hx1]; norm_num)
      have hP := hPD x 0
      rw [h0] at hP
      have hΨ : D.Ψ (D.H (x.1, 0), a) ∈ η.leftHandSet D.p := by
        by_contra hn
        have hgΨ : g (D.Ψ (D.H (x.1, 0), a)) = a := D.value_Ψ _ hP.1
        have hD' := (D.mem_Ψ _ hP.1 b).1
          (mem_high D (hgΨ.symm ▸ haI) (fun e => by rw [e] at hgΨ; exact hap.ne' hgΨ)
            (fun h => hn h) hbI hpb)
        exact (hpb.not_gt (hD'.2.2.2.1 hmem)).elim
      have e : j (Tf (x, 0)) = D.Ψ (D.H (x.1, 0), a) := by
        rw [hjT]
        change D.Ψ (D.H (tubePoint x 0), a) = _
        rw [h0]
      rw [e]
      exact hΨ
    · intro h
      obtain ⟨x, hx⟩ := D.left _ h (hlev v)
      refine ⟨x, hjinj ?_⟩
      change j (Tf (x, 0)) = j v
      rw [hjT]
      change D.Ψ (D.H (tubePoint x 0), a) = _
      rw [h0, ← hx]
      have h₁ := mem_level_low D (hlev v) hlI hlt
      have h₂ := mem_level_low D (hlev v) haI hap
      rw [D.Ψ_Ψ _ h₁ _ h₂]
      exact (congrArg (fun t => D.Ψ (j v, t)) (hlev v).symm).trans (D.Ψ_self _ h₂)
  refine ⟨T, coord, fun x w => hjT (x, w), fun x w => hcT (x, w), ?_, hcore⟩
  rintro _ ⟨z, rfl⟩
  exact (hcs z).contMDiffWithinAt

end Tube

end Novikov.WallSurgery.Odd
