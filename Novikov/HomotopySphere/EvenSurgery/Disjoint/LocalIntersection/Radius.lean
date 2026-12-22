module

public import Novikov.SmoothCobordism.Slide.InverseSphere
public import Novikov.SmoothCobordism.Whitney.Statements

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

theorem exists_radius_of_transverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {B : E →L[ℝ] F} {β : E → F} (hβ : HasStrictFDerivAt β B 0) (A : C(I, E →L[ℝ] F))
    (hA : ∀ t, Injective ((A t).coprod B)) (Γ : I × E → F)
    (hΓ : ∀ c > (0 : ℝ), ∀ᶠ v in 𝓝 0, ∀ t, ‖Γ (t, v) - A t v‖ ≤ c * ‖v‖) :
    ∃ δ > (0 : ℝ), ∀ (t : I) (v u u' : E), ‖v‖ < δ → ‖u‖ < δ → ‖u'‖ < δ →
      Γ (t, v) = β u - β u' → v = 0 := by
  have hbound : ∃ κ > (0 : ℝ), ∀ (t : I) (z : E × E), κ * ‖z‖ ≤ ‖(A t).coprod B z‖ := by
    rcases subsingleton_or_nontrivial (E × E) with h | h
    · refine ⟨1, one_pos, fun t z => ?_⟩
      rw [Subsingleton.elim z 0, norm_zero, mul_zero]
      exact norm_nonneg _
    have : ProperSpace (E × E) := FiniteDimensional.proper ℝ (E × E)
    have hc : IsCompact ((univ : Set I) ×ˢ sphere (0 : E × E) 1) :=
      isCompact_univ.prod (isCompact_sphere _ _)
    have hne : ((univ : Set I) ×ˢ sphere (0 : E × E) 1).Nonempty :=
      univ_nonempty.prod (NormedSpace.sphere_nonempty.2 zero_le_one)
    have hf : Continuous fun p : I × (E × E) => ‖A p.1 p.2.1 + B p.2.2‖ :=
      (((A.continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).add
        (B.continuous.comp (continuous_snd.comp continuous_snd))).norm
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hf.continuousOn
    refine ⟨‖A p.1 p.2.1 + B p.2.2‖, ?_, fun t z => ?_⟩
    · refine norm_pos_iff.2 fun h0 => ?_
      have h1 : p.2 = 0 := hA p.1 (by
        rw [map_zero]
        exact h0)
      have h2 := mem_sphere_zero_iff_norm.1 hp.2
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hm : (t, ‖z‖⁻¹ • z) ∈ (univ : Set I) ×ˢ sphere (0 : E × E) 1 := by
      refine ⟨mem_univ _, mem_sphere_zero_iff_norm.2 ?_⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne']
    have h := isMinOn_iff.1 hmin _ hm
    have e : A t (‖z‖⁻¹ • z).1 + B (‖z‖⁻¹ • z).2 = ‖z‖⁻¹ • (A t).coprod B z := by
      change A t (‖z‖⁻¹ • z.1) + B (‖z‖⁻¹ • z.2) = ‖z‖⁻¹ • (A t z.1 + B z.2)
      rw [map_smul, map_smul, smul_add]
    change _ ≤ ‖A t (‖z‖⁻¹ • z).1 + B (‖z‖⁻¹ • z).2‖ at h
    rw [e, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hz'] at h
    exact h
  obtain ⟨κ, hκ, hb⟩ := hbound
  have h₁ := hΓ (κ / 4) (by positivity)
  have h₂ : ∀ᶠ p in 𝓝 ((0, 0) : E × E),
      ‖β p.1 - β p.2 - B (p.1 - p.2)‖ ≤ κ / 4 * ‖p.1 - p.2‖ :=
    hβ.isLittleO.def (by positivity)
  obtain ⟨δ₁, hδ₁, k₁⟩ := Metric.eventually_nhds_iff.1 h₁
  obtain ⟨δ₂, hδ₂, k₂⟩ := Metric.eventually_nhds_iff.1 h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t v u u' hv hu hu' e => ?_⟩
  have e₁ := k₁ (show dist v 0 < δ₁ by
    rw [dist_zero_right]
    exact hv.trans_le (min_le_left _ _)) t
  have e₂ := k₂ (show dist (u, u') (0, 0) < δ₂ by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt (hu.trans_le (min_le_right _ _)) (hu'.trans_le (min_le_right _ _)))
  have h := hb t (v, -(u - u'))
  have ev : (A t).coprod B (v, -(u - u')) =
      (β u - β u' - B (u - u')) - (Γ (t, v) - A t v) := by
    change A t v + B (-(u - u')) = _
    rw [map_neg, e]
    abel
  rw [ev] at h
  have h3 := h.trans ((norm_sub_le _ _).trans (add_le_add e₂ e₁))
  have h4 : ‖u - u'‖ ≤ ‖(v, -(u - u'))‖ := by
    rw [Prod.norm_def, norm_neg]
    exact le_max_right _ _
  have h5 : ‖v‖ ≤ ‖(v, -(u - u'))‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have h6 : ‖(v, -(u - u'))‖ ≤ 0 := by
    have h7 := h3.trans (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
      (mul_le_mul_of_nonneg_left h5 (by positivity)))
    nlinarith [norm_nonneg (v, -(u - u'))]
  exact norm_le_zero_iff.1 (h5.trans h6)

end Novikov.HomotopySphere.EvenSurgery
