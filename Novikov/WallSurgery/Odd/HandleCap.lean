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

open Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
  (hasMFDerivAt_opens_val)

universe u

open Novikov.SmoothCobordism (IsSmoothOpenEmbedding)

section Tube

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}
  {g : c.MorseFunction} {η : g.GradientLikeField} {a b : ℝ}
  {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

theorem shapeMap_mem_level (D : SlabData g η a b) (q : HandleSpace k × HandleSpace k)
    (h2 : ‖q.2‖ = 1) (h1 : ‖q.1‖ < 1) :
    shapeMap q ∈ handleBox k ∧ g (D.H (shapeMap q)) = g D.p + D.d ∧
        (D.H (shapeMap q), b) ∈ levelFlowDomain g η a b D.p ∧
        (D.H (shapeMap q), g D.p + D.d) ∈ levelFlowDomain g η a b D.p := by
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
  have hB := shapeB_pos q
  have hBsq := shapeB_sq q
  have hB2 : shapeB q < 2 := by
    have h₁ : Real.sqrt (1 + 4 * ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num), h2]
      have : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1]
      norm_num
      linarith
    nlinarith
  have hn2 : ‖(shapeMap q).2‖ = shapeB q := by
    change ‖shapeB q • q.2‖ = _
    rw [norm_smul, Real.norm_of_nonneg hB.le, h2, mul_one]
  have hn1 : ‖(shapeMap q).1‖ < 4 := by
    have h := shapeB_eq_sqrt q
    have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖(shapeMap q).1‖ ^ 2 by positivity)
    rw [← h] at h₁
    nlinarith [norm_nonneg (shapeMap q).1]
  have hm : shapeMap q ∈ handleBox k :=
    ⟨mem_ball_zero_iff.2 hn1, mem_ball_zero_iff.2 (by rw [hn2]; linarith)⟩
  have hv : g (D.H (shapeMap q)) = g D.p + D.d := by
    rw [D.value_H _ hm]
    have h := shapeLevel_eq q
    rw [h2] at h
    unfold shapeLevel at h
    rw [h]
    ring
  have hne : D.H (shapeMap q) ≠ D.p := fun e => by
    rw [e] at hv
    exact hgt.ne hv
  have hL : D.H (shapeMap q) ∈ η.leftHandSet D.p → False := fun h => by
    have := Novikov.SmoothCobordism.Slide.apply_le_of_mem_leftHandSet' η h
    rw [hv] at this
    exact hgt.not_ge this
  have hI' : g (D.H (shapeMap q)) ∈ Icc a b := hv.symm ▸ huI
  exact ⟨hm, hv, mem_high D hI' hne hL hbI hpb, mem_high D hI' hne hL huI hgt⟩

theorem exists_slabCap (D : SlabData g η a b) (j' : W → c.total)
    (hj' : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞
      j')
    (hr' : range j' = g ⁻¹' {b}) :
    ∃ new : openUnitBall (k + 1) × HandleSphere (k + 1) → W,
      (∀ z, j' (new z) = D.Ψ (D.H (shapeMap (z.1.1, z.2.1)), b)) ∧
      IsSmoothOpenEmbedding ((𝓡 (k + 1)).prod (𝓡 k)) (manifoldModel (2 * k + 1)) new := by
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
  have hlev' : ∀ w, g (j' w) = b := fun w => by
    have h : j' w ∈ g ⁻¹' {b} := hr' ▸ mem_range_self w
    exact h
  have hj'inj : Injective j' := hj'.isEmbedding.injective
  have hHs : ContMDiffOn 𝓘(ℝ, HandleSpace k × HandleSpace k) (cobordismModel (2 * k + 1)) ∞ D.H
      (handleBox k) := D.smooth_H
  have hboxo : IsOpen (handleBox k) := isOpen_ball.prod isOpen_ball
  have hsm := shapeMap_mem_level D
  have hRS : ∀ w : W, (j' w, g D.p + D.d) ∈ levelFlowDomain g η a b D.p := fun w =>
    mem_level_high D (hlev' w) huI hgt
  have : Fact (Module.finrank ℝ (HandleSpace k) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsph : ∀ y : HandleSphere (k + 1), ‖y.1‖ = 1 := fun y => mem_sphere_zero_iff_norm.1 y.2
  have hbx : ∀ x : openUnitBall (k + 1), ‖x.1‖ < 1 := fun x => mem_ball_zero_iff.1 x.2
  have hjn : ∀ z : openUnitBall (k + 1) × HandleSphere (k + 1),
      D.Ψ (D.H (shapeMap (z.1.1, z.2.1)), b) ∈ range j' := fun z => by
    rw [hr']
    exact D.value_Ψ _ (hsm (z.1.1, z.2.1) (hsph z.2) (hbx z.1)).2.2.1
  set new : openUnitBall (k + 1) × HandleSphere (k + 1) → W := fun z =>
    Classical.choose (hjn z) with hnew
  have hjnew : ∀ z, j' (new z) = D.Ψ (D.H (shapeMap (z.1.1, z.2.1)), b) := fun z =>
    Classical.choose_spec (hjn z)
  have hbacknew : ∀ z, D.Ψ (j' (new z), g D.p + D.d) = D.H (shapeMap (z.1.1, z.2.1)) := by
    intro z
    have h := hsm (z.1.1, z.2.1) (hsph z.2) (hbx z.1)
    rw [hjnew, D.Ψ_Ψ _ h.2.2.1 _ h.2.2.2]
    exact (congrArg (fun t => D.Ψ (D.H (shapeMap (z.1.1, z.2.1)), t)) h.2.1.symm).trans
      (D.Ψ_self _ h.2.2.2)
  have hnews : ContMDiff ((𝓡 (k + 1)).prod (𝓡 k)) (manifoldModel (2 * k + 1)) ∞ new := by
    have h₁ : ContMDiff ((𝓡 (k + 1)).prod (𝓡 k)) 𝓘(ℝ, HandleSpace k) ∞
        fun z : openUnitBall (k + 1) × HandleSphere (k + 1) => z.1.1 :=
      contMDiff_subtype_val.comp contMDiff_fst
    have h₂ : ContMDiff ((𝓡 (k + 1)).prod (𝓡 k)) 𝓘(ℝ, HandleSpace k) ∞
        fun z : openUnitBall (k + 1) × HandleSphere (k + 1) => z.2.1 :=
      (contMDiff_coe_sphere (n := k) (E := HandleSpace k) (m := ∞)).comp
        (contMDiff_snd (I := 𝓡 (k + 1)) (J := 𝓡 k))
    have hq : ContMDiff ((𝓡 (k + 1)).prod (𝓡 k)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞
        fun z : openUnitBall (k + 1) × HandleSphere (k + 1) => (z.1.1, z.2.1) :=
      h₁.prodMk_space h₂
    have hshape : ContMDiff 𝓘(ℝ, HandleSpace k × HandleSpace k)
        𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ (shapeMap (E := HandleSpace k)) :=
      (contDiff_shapeMap (E := HandleSpace k)).contMDiff
    have hq2 : ContMDiff ((𝓡 (k + 1)).prod (𝓡 k)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞
        fun z : openUnitBall (k + 1) × HandleSphere (k + 1) => shapeMap (z.1.1, z.2.1) :=
      hshape.comp hq
    have hmem : ∀ z : openUnitBall (k + 1) × HandleSphere (k + 1),
        shapeMap (z.1.1, z.2.1) ∈ handleBox k := fun z =>
      (hsm (z.1.1, z.2.1) (hsph z.2) (hbx z.1)).1
    have hH : ContMDiff ((𝓡 (k + 1)).prod (𝓡 k)) (cobordismModel (2 * k + 1)) ∞
        fun z : openUnitBall (k + 1) × HandleSphere (k + 1) =>
          D.H (shapeMap (z.1.1, z.2.1)) :=
      hHs.comp_contMDiff hq2 hmem
    have h : ContMDiff ((𝓡 (k + 1)).prod (𝓡 k)) (cobordismModel (2 * k + 1)) ∞ (j' ∘ new) := by
      rw [show j' ∘ new = fun z => D.Ψ (D.H (shapeMap (z.1.1, z.2.1)), b) from funext hjnew]
      exact contMDiffOn_univ.1 (contMDiff_flow_level D hH.contMDiffOn contMDiffOn_const
        fun z _ => (hsm (z.1.1, z.2.1) (hsph z.2) (hbx z.1)).2.2.1)
    exact Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding hj' h
  set dec : W → HandleSpace k × HandleSpace k := fun w =>
    shapeInv (D.K (D.Ψ (j' w, g D.p + D.d))) with hdec
  have hdecnew : ∀ z, dec (new z) = (z.1.1, z.2.1) := by
    intro z
    have h := hsm (z.1.1, z.2.1) (hsph z.2) (hbx z.1)
    change shapeInv (D.K (D.Ψ (j' (new z), g D.p + D.d))) = _
    rw [hbacknew, D.K_H _ h.1, shapeInv_shapeMap]
  have hflow' : ContMDiff (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ fun w => D.Ψ
      (j' w, g D.p + D.d) :=
    contMDiffOn_univ.1 (contMDiff_flow_level D hj'.contMDiff.contMDiffOn contMDiffOn_const
      fun w _ => hRS w)
  have hdecs : ∀ z, ContMDiffAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞
      dec (new z) := by
    intro z
    have hO : D.Ψ (j' (new z), g D.p + D.d) ∈ D.O := by
      rw [hbacknew]
      exact D.map_H (hsm (z.1.1, z.2.1) (hsph z.2) (hbx z.1)).1
    have hK : ContMDiffAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞
        (fun w => D.K (D.Ψ (j' w, g D.p + D.d))) (new z) :=
      (D.smooth_K.contMDiffAt (D.isOpen_O.mem_nhds hO)).comp (new z) hflow'.contMDiffAt
    have hinv : ContMDiff 𝓘(ℝ, HandleSpace k × HandleSpace k)
        𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ (shapeInv (E := HandleSpace k)) :=
      (contDiff_shapeInv (E := HandleSpace k)).contMDiff
    exact (hinv.contMDiffAt (x := D.K (D.Ψ (j' (new z), g D.p + D.d)))).comp (new z) hK
  have hninj : Injective new := by
    intro z z' h
    have h' := congrArg dec h
    rw [hdecnew, hdecnew] at h'
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  have hnd : ∀ z, Injective (mfderiv ((𝓡 (k + 1)).prod (𝓡 k)) (manifoldModel (2 * k + 1)) new z) :=
      by
    intro z u v huv
    have : Fact (Module.finrank ℝ (HandleSpace k) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hT := hnews.mdifferentiableAt (x := z) (by simp)
    have key : ∀ (L : HandleSpace k × HandleSpace k →L[ℝ] HandleSpace k)
        (f : openUnitBall (k + 1) × HandleSphere (k + 1) → HandleSpace k),
        (fun y => L (dec (new y))) = f →
        mfderiv ((𝓡 (k + 1)).prod (𝓡 k)) 𝓘(ℝ, HandleSpace k) f z u =
          mfderiv ((𝓡 (k + 1)).prod (𝓡 k)) 𝓘(ℝ, HandleSpace k) f z v := by
      intro L f hf
      have hg : MDifferentiableAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k)
          (fun x => L (dec x)) (new z) :=
        L.differentiableAt.mdifferentiableAt.comp (new z) ((hdecs z).mdifferentiableAt (by simp))
      have h₁ := mfderiv_comp (I' := manifoldModel (2 * k + 1)) z hg hT
      have e : (fun x => L (dec x)) ∘ new = f := hf
      rw [e] at h₁
      have hu := DFunLike.congr_fun h₁ u
      have hv := DFunLike.congr_fun h₁ v
      exact hu.trans ((congrArg _ huv).trans hv.symm)
    have h₁ := key (ContinuousLinearMap.fst ℝ _ _) (Subtype.val ∘ Prod.fst)
      (funext fun y => congrArg Prod.fst (hdecnew y))
    have h₂ := key (ContinuousLinearMap.snd ℝ _ _) (Subtype.val ∘ Prod.snd)
      (funext fun y => congrArg Prod.snd (hdecnew y))
    have hb : MDifferentiableAt (𝓡 (k + 1)) 𝓘(ℝ, HandleSpace k)
        (Subtype.val : openUnitBall (k + 1) → HandleSpace k) z.1 :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have hs : MDifferentiableAt (𝓡 k) 𝓘(ℝ, HandleSpace k)
        (Subtype.val : HandleSphere (k + 1) → HandleSpace k) z.2 :=
      (contMDiff_coe_sphere (n := k) (E := HandleSpace k) (m := ∞)).mdifferentiableAt (by simp)
    have d₁ := mfderiv_comp (I' := 𝓡 (k + 1)) z hb
      (mdifferentiableAt_fst : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 k))
        (𝓡 (k + 1)) Prod.fst z)
    have d₂ := mfderiv_comp (I' := 𝓡 k) z hs
      (mdifferentiableAt_snd : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 k))
        (𝓡 k) Prod.snd z)
    rw [mfderiv_fst] at d₁
    rw [mfderiv_snd] at d₂
    have e₁ := (DFunLike.congr_fun d₁ u).symm.trans (h₁.trans (DFunLike.congr_fun d₁ v))
    have e₂ := (DFunLike.congr_fun d₂ u).symm.trans (h₂.trans (DFunLike.congr_fun d₂ v))
    refine Prod.ext ?_ (injective_mvfderiv_subtypeVal_sphere z.2 e₂)
    have h₃ :=
        hasMFDerivAt_opens_val
      (openUnitBall (k + 1)) z.1
    rw [h₃.mfderiv] at e₁
    exact e₁
  have hfr' : Module.finrank ℝ (HandleSpace k × EuclideanSpace ℝ (Fin k)) =
      Module.finrank ℝ (Fin (2 * k + 1) → ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]
    omega
  have hnb : ∀ z, Bijective (mfderiv ((𝓡 (k + 1)).prod (𝓡 k)) (manifoldModel (2 * k + 1)) new z) :=
      by
    intro z
    refine ⟨hnd z, ?_⟩
    set L : (HandleSpace k × EuclideanSpace ℝ (Fin k)) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
      mfderiv ((𝓡 (k + 1)).prod (𝓡 k)) (manifoldModel (2 * k + 1)) new z with hL
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      hfr').1 (hnd z)
  have hnint : ∀ z, (manifoldModel (2 * k + 1)).IsInteriorPoint (new z) := fun z =>
    isInteriorPoint_of_surjective BoundarylessManifold.isInteriorPoint (hnews.mdifferentiableAt (by
        simp)) (hnb z).2
  have hnld : IsLocalDiffeomorph ((𝓡 (k + 1)).prod (𝓡 k)) (manifoldModel (2 * k + 1)) ∞ new := by
    exact isLocalDiffeomorph_of_bijective_mfderiv hnews hnb hnint
  have hno : IsOpenEmbedding new :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hnews.continuous hninj hnld.isOpenMap
  exact ⟨new, hjnew, hno, hnld⟩

end Tube

end Novikov.WallSurgery.Odd
