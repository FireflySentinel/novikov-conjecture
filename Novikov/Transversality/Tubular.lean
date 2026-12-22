module

public import Novikov.Transversality.Whitney
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section

open Set Function Topology Module Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Transversality

variable {k N : ℕ} {L : Type*} [TopologicalSpace L] [ChartedSpace (Fin k → ℝ) L]
  [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ L]

theorem exists_smooth_nearestPoint [Nonempty L] (j : L → EuclideanSpace ℝ (Fin N))
    (hj : IsClosedEmbedding j)
    (hs : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ j)
    (hd : ∀ y, Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) j y)) :
    ∃ π : EuclideanSpace ℝ (Fin N) → L, (∀ y, π (j y) = y) ∧
      ∀ y, ∀ᶠ w in 𝓝 (j y),
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin k → ℝ) ∞ π w := by
  have hclosest (w : EuclideanSpace ℝ (Fin N)) : ∃ y : L, ∀ x, dist (j y) w ≤ dist (j x) w := by
    obtain ⟨y₀⟩ := ‹Nonempty L›
    let K : Set L := j ⁻¹' closedBall w (dist (j y₀) w)
    have hK : IsCompact K := hj.isCompact_preimage (isCompact_closedBall _ _)
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨y₀, mem_closedBall.mpr le_rfl⟩
      (hs.continuous.dist continuous_const).continuousOn
    refine ⟨y, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact hmin hx
    · exact (mem_closedBall.mp hy).trans (le_of_lt (not_le.mp hx))
  choose π hπ using hclosest
  have hπj (y : L) : π (j y) = y :=
    hj.injective (dist_le_zero.mp (by simpa using hπ (j y) y))
  have hcont (y : L) : ContinuousAt π (j y) := by
    refine hj.isInducing.continuousAt_iff.mpr (Metric.continuousAt_iff.mpr fun ε hε => ?_)
    refine ⟨ε / 2, half_pos hε, fun w hw => ?_⟩
    simp only [comp_apply, hπj]
    linarith [dist_triangle (j (π w)) w (j y), hπ w y, dist_comm w (j y)]
  refine ⟨π, hπj, fun x => ?_⟩
  let c := chartAt (Fin k → ℝ) x
  let ψ : (Fin k → ℝ) → EuclideanSpace ℝ (Fin N) := j ∘ c.symm
  have hxc : x ∈ c.source := mem_chart_source _ x
  let z := c x
  have hz : z ∈ c.target := c.map_source hxc
  have hψz : ψ z = j x := congrArg j (c.left_inv hxc)
  have hψ : ContDiffOn ℝ ∞ ψ c.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hs.comp_contMDiffOn contMDiffOn_chart_symm
  have hψa {u} (hu : u ∈ c.target) : ContDiffAt ℝ ∞ ψ u := hψ.contDiffAt (c.open_target.mem_nhds hu)
  let A : ((Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
      (Fin N → ℝ) →L[ℝ] (Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun T => LinearMap.toContinuousLinearMap
          { toFun := fun w i => inner ℝ (T (Pi.single i 1)) (WithLp.toLp 2 w)
            map_add' := fun a b => funext fun i => by
              simp [inner_add_right]
            map_smul' := fun r a => funext fun i => by
              simp [inner_smul_right] }
        map_add' := fun S T => by
          ext w i
          simp [inner_add_left]
        map_smul' := fun r T => by
          ext w i
          simp [inner_smul_left] }
  have hA (T : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin N))
      (i : Fin k) : A T w.ofLp i = inner ℝ (T (Pi.single i 1)) w := rfl
  have hAinj (T : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)) (u : Fin k → ℝ)
      (hu : A T (T u).ofLp = 0) : T u = 0 := by
    have h₁ : inner ℝ (T u) (T u) = (0 : ℝ) := by
      have e : T u = ∑ i, u i • T (Pi.single i 1) := by
        conv_lhs => rw [pi_eq_sum_univ' u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      conv_lhs => arg 2; rw [e]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_smul_left, ← hA, hu, Pi.zero_apply, mul_zero]
    exact inner_self_eq_zero.mp h₁
  let eq (p : (Fin N → ℝ) × (Fin k → ℝ)) : Fin k → ℝ :=
    A (fderiv ℝ ψ p.2) ((ψ p.2).ofLp - p.1)
  let Φ (p : (Fin N → ℝ) × (Fin k → ℝ)) : (Fin N → ℝ) × (Fin k → ℝ) := (p.1, eq p)
  have hof : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin N) => w.ofLp :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℝ).contDiff
  have hΦ {p : (Fin N → ℝ) × (Fin k → ℝ)} (hp : p.2 ∈ c.target) : ContDiffAt ℝ ∞ Φ p := by
    have h₁ : ContDiffAt ℝ ∞ (fun q : (Fin N → ℝ) × (Fin k → ℝ) => A (fderiv ℝ ψ q.2)) p :=
      A.contDiff.contDiffAt.comp p
        (((hψa hp).fderiv_right (m := ∞) (by simp)).comp p contDiffAt_snd)
    have h₂ : ContDiffAt ℝ ∞ (fun q : (Fin N → ℝ) × (Fin k → ℝ) => (ψ q.2).ofLp - q.1) p :=
      (hof.contDiffAt.comp p ((hψa hp).comp p contDiffAt_snd)).sub contDiffAt_fst
    exact contDiffAt_fst.prodMk (h₁.clm_apply h₂)
  let p₀ : (Fin N → ℝ) × (Fin k → ℝ) := ((j x).ofLp, z)
  have hinj : Injective (fderiv ℝ ψ z) := by
    have hcd : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) c.symm z :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hz
    have h₁ : fderiv ℝ ψ z = (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) j
        (c.symm z)).comp (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) c.symm z) := by
      exact mfderiv_eq_fderiv.symm.trans (mfderiv_comp z (hs.mdifferentiableAt (by simp)) hcd)
    rw [h₁]
    refine (hd _).comp ?_
    have h₂ := (mdifferentiable_chart (I := 𝓘(ℝ, Fin k → ℝ)) x).symm
    exact h₂.mfderiv_injective hz
  have hsw : A (fderiv ℝ ψ z) ((ψ z).ofLp - (j x).ofLp) = 0 := by
    rw [hψz, sub_self, map_zero]
  let D : (Fin N → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin k → ℝ) := fderiv ℝ Φ p₀
  have hDinj : Injective D := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨a, b⟩ hab => ?_
    have hΦd : HasFDerivAt Φ D p₀ :=
      ((hΦ hz).differentiableAt (by simp)).hasFDerivAt
    have ha : a = 0 := by
      have h₁ : HasFDerivAt (fun p => (Φ p).1) ((ContinuousLinearMap.fst ℝ _ _).comp D) p₀ :=
        hΦd.fst
      have h₂ := h₁.unique (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)).hasFDerivAt
      have h₃ := DFunLike.congr_fun h₂ (a, b)
      exact h₃.symm.trans (congrArg Prod.fst hab)
    have h₁ : DifferentiableAt ℝ (fun u => A (fderiv ℝ ψ u)) z :=
      (A.contDiff.contDiffAt.comp z ((hψa hz).fderiv_right (m := 1)
        (by norm_num))).differentiableAt one_ne_zero
    have h₂ : HasFDerivAt (fun u => (ψ u).ofLp - (j x).ofLp)
        (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℝ) :
          EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)).comp (fderiv ℝ ψ z)) z := by
      refine HasFDerivAt.sub_const _ ?_
      exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℝ).hasFDerivAt.comp z
        ((hψa hz).differentiableAt (by simp)).hasFDerivAt
    have h₃ := h₁.hasFDerivAt.clm_apply h₂
    have h₄ : HasFDerivAt (fun u => ((j x).ofLp, u)) (ContinuousLinearMap.inr ℝ _ _) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h₅ := (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)).hasFDerivAt.comp z
      (hΦd.comp z h₄)
    have h₆ := DFunLike.congr_fun (h₅.unique h₃) b
    rw [show (ψ z).ofLp - (j x).ofLp = 0 by rw [hψz, sub_self]] at h₆
    have h₇ : (D (0, b)).2 = A (fderiv ℝ ψ z) (fderiv ℝ ψ z b).ofLp :=
      h₆.trans (by
        simp
        rfl)
    rw [ha] at hab
    rw [hab] at h₇
    have h₈ := hinj ((hAinj _ _ h₇.symm).trans (map_zero _).symm)
    rw [ha, h₈]
    rfl
  let De : ((Fin N → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((Fin N → ℝ) × (Fin k → ℝ)) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hDinj).toContinuousLinearEquiv
  have hDe : HasFDerivAt Φ (De : ((Fin N → ℝ) × (Fin k → ℝ)) →L[ℝ] _) p₀ :=
    ((hΦ hz).differentiableAt (by simp)).hasFDerivAt
  have hΦ₀ : ContDiffAt ℝ ∞ Φ p₀ := hΦ hz
  let e := hΦ₀.toOpenPartialHomeomorph Φ hDe (by simp)
  have he : ⇑e = Φ := hΦ₀.toOpenPartialHomeomorph_coe hDe (by simp)
  have hp₀ : p₀ ∈ e.source := hΦ₀.mem_toOpenPartialHomeomorph_source hDe (by simp)
  have hΦp₀ : Φ p₀ = ((j x).ofLp, 0) := Prod.ext rfl hsw
  have h0t : ((j x).ofLp, (0 : Fin k → ℝ)) ∈ e.target := by
    rw [← hΦp₀, ← he]
    exact e.map_source hp₀
  have h0s : e.symm ((j x).ofLp, 0) = p₀ := by
    rw [← hΦp₀, ← he]
    exact e.left_inv hp₀
  let good : Set ((Fin N → ℝ) × (Fin k → ℝ)) := Prod.snd ⁻¹' c.target ∩ (fderiv ℝ Φ) ⁻¹'
    range (fun E : ((Fin N → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((Fin N → ℝ) × (Fin k → ℝ)) =>
      (E : ((Fin N → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin k → ℝ))))
  have hgood : IsOpen good := by
    have hc : ContinuousOn (fderiv ℝ Φ) (Prod.snd ⁻¹' c.target) := fun q hq =>
      ((hΦ hq).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage (c.open_target.preimage continuous_snd)
      ContinuousLinearEquiv.isOpen
  have hp₀good : p₀ ∈ good := ⟨hz, De, hDe.fderiv.symm⟩
  have hw : ContinuousAt (fun w : EuclideanSpace ℝ (Fin N) => (w.ofLp, (0 : Fin k → ℝ))) (j x) :=
    (hof.continuous.prodMk continuous_const).continuousAt
  let F (w : EuclideanSpace ℝ (Fin N)) : L := c.symm (e.symm (w.ofLp, 0)).2
  have hz' : (e.symm ((j x).ofLp, 0)).2 = z := congrArg Prod.snd h0s
  have hF : ∀ᶠ w in 𝓝 (j x),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin k → ℝ) ∞ F w := by
    have h₁ : Tendsto (fun w : EuclideanSpace ℝ (Fin N) => (e.symm (w.ofLp, 0)).2) (𝓝 (j x))
        (𝓝 z) :=
      hz' ▸ (continuous_snd.continuousAt.comp ((e.continuousAt_symm h0t).comp
        (f := fun w : EuclideanSpace ℝ (Fin N) => (w.ofLp, (0 : Fin k → ℝ))) hw)).tendsto
    have h₂ : ∀ᶠ q in 𝓝 ((j x).ofLp, (0 : Fin k → ℝ)), ContDiffAt ℝ ∞ e.symm q := by
      filter_upwards [e.open_target.mem_nhds h0t,
        (e.continuousAt_symm h0t).preimage_mem_nhds (hgood.mem_nhds (h0s.symm ▸ hp₀good))]
        with q hq hg
      obtain ⟨E', hE'⟩ := hg.2
      have h : (E' : ((Fin N → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin k → ℝ))) =
          fderiv ℝ Φ (e.symm q) := hE'
      refine e.contDiffAt_symm hq (f₀' := E') ?_ ?_
      · rw [he, h]
        exact ((hΦ hg.1).differentiableAt (by simp)).hasFDerivAt
      · rw [he]
        exact hΦ hg.1
    filter_upwards [h₁.eventually (c.open_target.eventually_mem hz), hw.eventually h₂]
      with w hw₁ hw₂
    have h₃ : ContDiffAt ℝ ∞
        (fun u : EuclideanSpace ℝ (Fin N) => (e.symm (u.ofLp, 0)).2) w :=
      contDiffAt_snd.comp w (hw₂.comp w (f := fun u : EuclideanSpace ℝ (Fin N) =>
        (u.ofLp, (0 : Fin k → ℝ))) (hof.contDiffAt.prodMk contDiffAt_const))
    exact (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hw₁)).comp w
      h₃.contMDiffAt
  have hFπ : F =ᶠ[𝓝 (j x)] π := by
    have h₁ : ContinuousAt (fun w : EuclideanSpace ℝ (Fin N) => (w.ofLp, c (π w))) (j x) := by
      refine hof.continuous.continuousAt.prodMk
        ((c.continuousAt ?_).comp (hcont x))
      rw [hπj]
      exact hxc
    have h₂ : ∀ᶠ w in 𝓝 (j x), (w.ofLp, c (π w)) ∈ e.source := by
      refine h₁.eventually (e.open_source.eventually_mem ?_)
      change ((j x).ofLp, c (π (j x))) ∈ e.source
      rw [hπj]
      exact hp₀
    have h₃ : ∀ᶠ w in 𝓝 (j x), π w ∈ c.source := by
      refine (hcont x).eventually (c.open_source.eventually_mem ?_)
      rw [hπj]
      exact hxc
    filter_upwards [h₂, h₃] with w hw₁ hw₂
    have hu : c (π w) ∈ c.target := c.map_source hw₂
    have hmin : IsLocalMin (fun u => ‖ψ u - w‖ ^ 2) (c (π w)) := by
      refine Eventually.of_forall fun u => ?_
      change ‖j (c.symm (c (π w))) - w‖ ^ 2 ≤ ‖j (c.symm u) - w‖ ^ 2
      rw [c.left_inv hw₂, ← dist_eq_norm, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hπ w _) 2
    have hder : HasFDerivAt (fun u => ‖ψ u - w‖ ^ 2)
        ((2 • innerSL ℝ (ψ (c (π w)) - w)).comp (fderiv ℝ ψ (c (π w)))) (c (π w)) :=
      (hasStrictFDerivAt_norm_sq _).hasFDerivAt.comp _
        (((hψa hu).differentiableAt (by simp)).hasFDerivAt.sub_const w)
    have h0 := IsLocalMin.hasFDerivAt_eq_zero hmin hder
    have hΦw : Φ (w.ofLp, c (π w)) = (w.ofLp, 0) := by
      refine Prod.ext rfl (funext fun i => ?_)
      change A (fderiv ℝ ψ (c (π w))) (ψ (c (π w)) - w).ofLp i = 0
      rw [hA, real_inner_comm]
      have h₄ := DFunLike.congr_fun h0 (Pi.single i 1)
      simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
        zero_apply] at h₄
      simpa using h₄
    change c.symm (e.symm (w.ofLp, 0)).2 = π w
    rw [← hΦw, ← he, e.left_inv hw₁]
    exact c.left_inv hw₂
  filter_upwards [hF, eventually_eventually_nhds.mpr hFπ] with w h₁ h₂
  exact h₁.congr_of_eventuallyEq (show π =ᶠ[𝓝 w] F from Filter.EventuallyEq.symm h₂)

end Novikov.Transversality
