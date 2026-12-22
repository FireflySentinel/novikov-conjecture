module

public import Novikov.SmoothCobordism.Flow
public import Novikov.SmoothCobordism.Extension
public import Novikov.SmoothCobordism.Whitney.GlobalFlow
public import OAI.GeometricTopology.SmoothEmbedding.ClosedSets
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism OAI.GeometricTopology.SmoothEmbedding

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem range_cobordismModel_eq_quadrant :
    range (cobordismModel (k + 1)) =
      {w | 0 ≤ faceCoordinate k 0 w ∧ 0 ≤ faceCoordinate k 1 w} := by
  rw [range_cobordismModel]
  exact Set.ext fun w => Fin.forall_fin_two

theorem exists_chart_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : c.total → F) (hG : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, F) ∞ G) (y : c.total) :
    ∃ P : cobordismSpace (k + 1) → F, ContDiff ℝ ∞ P ∧
      ∀ᶠ z in 𝓝[range (cobordismModel (k + 1))] (extChartAt (cobordismModel (k + 1)) y y),
        P z = G ((extChartAt (cobordismModel (k + 1)) y).symm z) := by
  set I := cobordismModel (k + 1) with hI
  set φ := extChartAt I y with hφ
  set z₀ := φ y
  obtain ⟨r, hr, hgood⟩ : ∃ r > 0, ∀ w ∈ ball z₀ r, w ∈ range I → w ∈ φ.target := by
    have h : ∀ᶠ w in 𝓝[range I] z₀, w ∈ φ.target := extChartAt_target_mem_nhdsWithin y
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp h
    exact ⟨r, hr, fun w hw hwr => h ⟨hw, hwr⟩⟩
  have hGs : ContDiffOn ℝ ∞ (G ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.mp (hG.comp_contMDiffOn (contMDiffOn_extChartAt_symm y))
  set χ : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hχ
  set h : cobordismSpace (k + 1) → F := fun w => χ w • G (φ.symm w) with hh
  have hout : ∀ w ∉ closedBall z₀ (r / 2), h w = 0 := by
    intro w hw
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hw))
    simp [hh, this]
  have hhs : ContDiffOn ℝ ∞ h {w | 0 ≤ faceCoordinate k 0 w ∧ 0 ≤ faceCoordinate k 1 w} := by
    rw [← range_cobordismModel_eq_quadrant]
    intro w hw
    by_cases hwb : w ∈ ball z₀ r
    · have ht : φ.target ∈ 𝓝[range I] w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hwb),
          self_mem_nhdsWithin] with v hv hvr using hgood v hv hvr
      exact χ.contDiff.contDiffWithinAt.smul
        ((hGs w (hgood w hwb hw)).mono_of_mem_nhdsWithin ht)
    · have hw' : w ∉ closedBall z₀ (r / 2) := fun hc =>
        hwb (closedBall_subset_ball (by linarith) hc)
      have he : h =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with v hv using hout v hv
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨P, hP, heq⟩ := exists_contDiff_quadrant_extension (faceCoordinate k 0)
    (faceCoordinate k 1) (faceVector k 0) (faceVector k 1) (by simp [faceCoordinate_faceVector])
    (by simp [faceCoordinate_faceVector]) (by simp [faceCoordinate_faceVector]) h hhs
    (isCompact_closedBall z₀ (r / 2)) hout
  refine ⟨P, hP, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z₀ (show 0 < r / 4 by linarith)),
    self_mem_nhdsWithin] with w hw hwr
  rw [heq (range_cobordismModel_eq_quadrant ▸ hwr)]
  change χ w • G (φ.symm w) = G (φ.symm w)
  rw [χ.one_of_mem_closedBall hw, one_smul]

theorem tendsto_extChartAt_nhdsWithin_range (y : c.total) :
    Tendsto (extChartAt (cobordismModel (k + 1)) y) (𝓝 y)
      (𝓝[range (cobordismModel (k + 1))] (extChartAt (cobordismModel (k + 1)) y y)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt y, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := cobordismModel (k + 1)) y] with w hw
  exact extChartAt_target_subset_range y ((extChartAt (cobordismModel (k + 1)) y).map_source hw)

theorem exists_chart_retraction {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hinj : ∀ x, Injective (mfderiv (cobordismModel (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)) (y : c.total) :
    ∃ ρ : EuclideanSpace ℝ (Fin N) → cobordismSpace (k + 1),
      ∃ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O ∧ e y ∈ O ∧ ContDiffOn ℝ ∞ ρ O ∧
        ∀ᶠ w in 𝓝 y, ρ (e w) = extChartAt (cobordismModel (k + 1)) y w := by
  set I := cobordismModel (k + 1) with hI
  set φ := extChartAt I y with hφ
  set z₀ := φ y with hz₀
  have hz₀r : z₀ ∈ range I := extChartAt_target_subset_range y (mem_extChartAt_target y)
  have hmd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e y :=
    he.mdifferentiableAt (by simp)
  set d : cobordismSpace (k + 1) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fderivWithin ℝ (e ∘ φ.symm) (range I) z₀ with hd
  have hdm : (show cobordismSpace (k + 1) →L[ℝ] EuclideanSpace ℝ (Fin N) from
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e y) = d := hmd.mfderiv
  have hdd : HasFDerivWithinAt (e ∘ φ.symm) d (range I) z₀ :=
    hmd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective d.toLinearMap
    (LinearMap.ker_eq_bot.2 (by
      have h := hinj y
      rw [← hdm]
      exact h))
  set L : EuclideanSpace ℝ (Fin N) →L[ℝ] cobordismSpace (k + 1) := L₀.toContinuousLinearMap
  have hLd : L.comp d = ContinuousLinearMap.id ℝ (cobordismSpace (k + 1)) :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL₀ v
  obtain ⟨H, hH, hHe⟩ := exists_chart_extension (fun w => L (e w)) (L.contMDiff.comp he) y
  have hH0 : H z₀ = L (e y) := by
    rw [hHe.self_of_nhdsWithin hz₀r]
    change L (e (φ.symm (φ y))) = L (e y)
    rw [extChartAt_to_inv]
  have hfd : fderiv ℝ H z₀ = ContinuousLinearMap.id ℝ (cobordismSpace (k + 1)) := by
    have h1 : HasFDerivWithinAt H (L.comp d) (range I) z₀ :=
      (L.hasFDerivAt.comp_hasFDerivWithinAt z₀ hdd).congr_of_eventuallyEq hHe
        (hHe.self_of_nhdsWithin hz₀r)
    have h2 : HasFDerivWithinAt H (fderiv ℝ H z₀) (range I) z₀ :=
      ((hH.differentiable (by simp)) z₀).hasFDerivAt.hasFDerivWithinAt
    exact ((I.uniqueDiffOn z₀ hz₀r).eq h2 h1).trans hLd
  have hsm : ContDiffAt ℝ ∞ H z₀ := hH.contDiffAt
  have hfd' : HasFDerivAt H
      (ContinuousLinearEquiv.refl ℝ (cobordismSpace (k + 1)) :
        cobordismSpace (k + 1) →L[ℝ] cobordismSpace (k + 1)) z₀ := by
    have h := ((hH.differentiable (by simp)) z₀).hasFDerivAt
    rw [hfd] at h
    exact h
  set θ := hsm.toOpenPartialHomeomorph H hfd' (by simp) with hθ
  have hθc : (θ : cobordismSpace (k + 1) → cobordismSpace (k + 1)) = H :=
    hsm.toOpenPartialHomeomorph_coe hfd' (by simp)
  have hz₀θ : z₀ ∈ θ.source := hsm.mem_toOpenPartialHomeomorph_source hfd' (by simp)
  set G : Set (cobordismSpace (k + 1)) := {u | fderiv ℝ H u ∈ range
    ((↑) : (cobordismSpace (k + 1) ≃L[ℝ] cobordismSpace (k + 1)) →
      cobordismSpace (k + 1) →L[ℝ] cobordismSpace (k + 1))} with hG
  have hGo : IsOpen G :=
    ContinuousLinearEquiv.isOpen.preimage (hH.continuous_fderiv (by simp))
  have hz₀G : z₀ ∈ G := ⟨ContinuousLinearEquiv.refl ℝ _, by rw [hfd]; rfl⟩
  set T : Set (cobordismSpace (k + 1)) := θ.target ∩ θ.symm ⁻¹' G with hT
  have hTo : IsOpen T := θ.isOpen_inter_preimage_symm hGo
  have hHz : θ z₀ = L (e y) := by rw [hθc, hH0]
  have hmemT : L (e y) ∈ T := by
    rw [← hHz]
    refine ⟨θ.map_source hz₀θ, ?_⟩
    change θ.symm (θ z₀) ∈ G
    rw [θ.left_inv hz₀θ]
    exact hz₀G
  refine ⟨θ.symm ∘ L, L ⁻¹' T, hTo.preimage L.continuous, hmemT, ?_, ?_⟩
  · intro q hq
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.comp q ?_ L.contDiff.contDiffAt)
    obtain ⟨A, hA⟩ := hq.2
    have hder : HasFDerivAt θ (A : cobordismSpace (k + 1) →L[ℝ] cobordismSpace (k + 1))
        (θ.symm (L q)) := by
      rw [hθc, hA]
      exact ((hH.differentiable (by simp)) _).hasFDerivAt
    exact θ.contDiffAt_symm hq.1 hder (hθc ▸ hH.contDiffAt)
  · have h1 := tendsto_extChartAt_nhdsWithin_range (c := c) y
    have h2 : ∀ᶠ u in 𝓝[range I] z₀, u ∈ θ.source :=
      mem_nhdsWithin_of_mem_nhds (θ.open_source.mem_nhds hz₀θ)
    filter_upwards [h1.eventually (h2.and hHe), extChartAt_source_mem_nhds (I := I) y]
      with w hw hws
    change θ.symm (L (e w)) = φ w
    have h3 : H (φ w) = L (e w) := by
      rw [hw.2]
      change L (e (φ.symm (φ w))) = L (e w)
      rw [φ.left_inv hws]
    rw [← h3, ← hθc]
    exact θ.left_inv hw.1

theorem exists_ambient_extension {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hemb : IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv (cobordismModel (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : c.total → F)
    (hG : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, F) ∞ G) :
    ∃ Gm : EuclideanSpace ℝ (Fin N) → F,
      ContDiff ℝ ∞ Gm ∧ HasCompactSupport Gm ∧ ∀ x, Gm (e x) = G x := by
  rcases isEmpty_or_nonempty c.total with h | h
  · exact ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, fun x => isEmptyElim x⟩
  have hK : IsCompact (range e) := isCompact_range hemb.continuous
  obtain ⟨g, hg, heq⟩ := OAI.GeometricTopology.SmoothEmbedding.exists_smooth_extension hK
      (f := fun q => G (invFun e q)) fun q hq => by
    obtain ⟨y, rfl⟩ := hq
    obtain ⟨P, hP, hPe⟩ := exists_chart_extension G hG y
    obtain ⟨ρ, O, hO, hyO, hρ, hρe⟩ := exists_chart_retraction he hinj y
    refine ⟨P ∘ ρ, ?_, ?_⟩
    · filter_upwards [hO.mem_nhds hyO] with q hq
      exact hP.contDiffAt.comp q (hρ.contDiffAt (hO.mem_nhds hq))
    · change ∀ᶠ q in 𝓝[range e] (e y), P (ρ q) = G (invFun e q)
      rw [← hemb.isEmbedding.map_nhds_eq y, eventually_map]
      filter_upwards [hρe, (tendsto_extChartAt_nhdsWithin_range (c := c) y).eventually hPe,
        extChartAt_source_mem_nhds (I := cobordismModel (k + 1)) y] with w h1 h2 h3
      rw [h1, h2, (extChartAt (cobordismModel (k + 1)) y).left_inv h3,
        leftInverse_invFun hemb.injective w]
  obtain ⟨b, hb, -, hbc, hb1, -⟩ := exists_smooth_cutoff hK isOpen_univ (subset_univ _)
  refine ⟨fun q => b q • g q, hb.smul hg, hbc.smul_right, fun x => ?_⟩
  change b (e x) • g (e x) = G x
  rw [hb1.self_of_nhdsSet (e x) (mem_range_self x), one_smul, heq (mem_range_self x)]
  change G (invFun e (e x)) = G x
  rw [leftInverse_invFun hemb.injective x]

end Novikov.WallSurgery.Odd
