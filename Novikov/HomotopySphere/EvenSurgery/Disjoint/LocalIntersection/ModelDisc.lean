module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection.Radius
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection.Sheet

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

section Local

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

local notation "ℙ" => Fin (q + 2) → ℝ

local notation "𝒮" => HandleSphere (q + 3)

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  {Y : Type u} [TopologicalSpace Y] (ι : C(V, Y)) {f : HandleSphere (q + 3) → V}
  (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f)

include hf

theorem exists_radius_modelDisc (hι : IsOpenEmbedding ι) (y : 𝒮) (A : C(I, 𝔼 →L[ℝ] EV))
    (hA : ∀ t, Injective ((A t).coprod (sheetDerivative q (EV := EV) f y))) (Γ : I × 𝔼 → EV) {ρ : ℝ}
    (hρ : 0 < ρ) (hΓc : ContinuousOn Γ (univ ×ˢ ball 0 ρ))
    (hΓ : ∀ c > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ t, ‖Γ (t, w) - A t w‖ ≤ c * ‖w‖) :
    ∃ δ > (0 : ℝ), ∀ (ε : C(I, ℝ)) (u : C(I, 𝔼)), (∀ t, ε t ∈ Ioc 0 δ) → (∀ t, ‖u t‖ ≤ δ) →
      (∀ t, Continuous (modelDisc q ι f y (ε t) (fun w => Γ (t, w)) (u t)) ∧
        MapsTo (modelDisc q ι f y (ε t) (fun w => Γ (t, w)) (u t)) ({0}ᶜ : Set ℙ)
          (range (ι ∘ f))ᶜ) ∧
      discClass q (range (ι ∘ f))ᶜ (modelDisc q ι f y (ε 0) (fun w => Γ (0, w)) (u 0)) =
        discClass q (range (ι ∘ f))ᶜ (modelDisc q ι f y (ε 1) (fun w => Γ (1, w)) (u 1)) := by
  set c := chartAt EV (f y) with hc
  have h00 : chartSheet q (EV := EV) f y 0 = c (f y) := by
    change c (f (sphereParam q y 0)) = c (f y)
    rw [sphereParam_zero]
  have hβ : HasStrictFDerivAt (fun u => chartSheet q (EV := EV) f y u - c (f y))
      (sheetDerivative q (EV := EV) f y) 0 := (hasStrictFDerivAt_chartSheet q hf y).sub_const _
  obtain ⟨δ₁, hδ₁, hsep⟩ := exists_radius_of_transverse hβ A hA Γ hΓ
  have hN : sphereParam q y '' ball 0 δ₁ ∈ 𝓝 y := by
    have h := (isOpenEmbedding_sphereParam q y).isOpenMap _ (isOpen_ball (x := (0 : 𝔼)) (ε := δ₁))
    exact h.mem_nhds ⟨0, mem_ball_self hδ₁, sphereParam_zero q y⟩
  rw [hf.isEmbedding.isInducing.nhds_eq_comap, mem_comap] at hN
  obtain ⟨N, hN, hNs⟩ := hN
  have hT : ∀ᶠ z in 𝓝 (c (f y)), z ∈ c.target ∧ c.symm z ∈ N := by
    have h₁ : c (f y) ∈ c.target := mem_chart_target _ _
    have h₂ : c.symm (c (f y)) = f y := c.left_inv (mem_chart_source _ _)
    refine Filter.Eventually.and (c.open_target.mem_nhds h₁ : ∀ᶠ z in 𝓝 (c (f y)), z ∈ c.target)
      ((c.continuousAt_symm h₁).preimage_mem_nhds ?_)
    rwa [h₂]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hT
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (A.continuous.continuousOn (s := univ))
  have hM0 : 0 ≤ M := (norm_nonneg (A 0)).trans (hM 0 (mem_univ _))
  have hΓs : ∀ᶠ w in 𝓝 (0 : 𝔼), ∀ t, ‖Γ (t, w)‖ < r / 2 := by
    have h₁ : ∀ᶠ w in 𝓝 (0 : 𝔼), (M + 1) * ‖w‖ < r / 2 := by
      have h : Tendsto (fun w : 𝔼 => (M + 1) * ‖w‖) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_norm_zero (E := 𝔼)).const_mul (M + 1)
      exact h.eventually_lt_const (half_pos hr)
    filter_upwards [hΓ 1 one_pos, h₁] with w h₂ h₃ t
    refine lt_of_le_of_lt ?_ h₃
    have h₄ := (norm_le_norm_add_norm_sub' (Γ (t, w)) (A t w)).trans
      (add_le_add (((A t).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hM t (mem_univ _)) (norm_nonneg _))) (h₂ t))
    linarith
  have hβs : ∀ᶠ u in 𝓝 (0 : 𝔼), ‖chartSheet q (EV := EV) f y u - c (f y)‖ < r / 2 := by
    have h := hβ.hasFDerivAt.continuousAt.norm
    refine h.eventually_lt_const ?_
    change ‖chartSheet q (EV := EV) f y 0 - c (f y)‖ < r / 2
    rw [h00, sub_self, norm_zero]
    exact half_pos hr
  obtain ⟨r₁, hr₁, k⟩ := Metric.eventually_nhds_iff.1
    (hΓs.and (hβs.and (eventually_contDiffAt_chartSheet q hf y)))
  set C := ‖((chartEquiv q).symm : ℙ →L[ℝ] 𝔼)‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  set m := min (min r₁ δ₁) ρ with hm
  have hm0 : 0 < m := lt_min (lt_min hr₁ hδ₁) hρ
  set δ := m / (2 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδm : δ < m := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    nlinarith
  have hCδ : C * δ < m := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hmr : m ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hmδ : m ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hmρ : m ≤ ρ := min_le_right _ _
  refine ⟨δ, hδ0, fun ε u hε hu => ?_⟩
  have hw (t : I) (v : ℙ) : ‖shrink q (ε t) v‖ < m :=
    ((norm_shrink_le q (hε t).1.le v).trans
      (mul_le_mul_of_nonneg_left (hε t).2 hC0)).trans_lt hCδ
  have hu' (t : I) : ‖u t‖ < m := (hu t).trans_lt hδm
  have hz (t : I) (v : ℙ) : chartSheet q (EV := EV) f y (u t) + Γ (t, shrink q (ε t) v) ∈ c.target ∧
      c.symm (chartSheet q (EV := EV) f y (u t) + Γ (t, shrink q (ε t) v)) ∈ N := by
    refine hball ?_
    have h₁ := (k (show dist (shrink q (ε t) v) 0 < r₁ by
      rw [dist_zero_right]
      exact (hw t v).trans_le hmr)).1 t
    have h₂ := (k (show dist (u t) 0 < r₁ by
      rw [dist_zero_right]
      exact (hu' t).trans_le hmr)).2.1
    rw [dist_eq_norm, show chartSheet q (EV := EV) f y (u t) + Γ (t, shrink q (ε t) v) - c (f y) =
      (chartSheet q (EV := EV) f y (u t) - c (f y)) + Γ (t, shrink q (ε t) v) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hmaps (t : I) : MapsTo (modelDisc q ι f y (ε t) (fun w => Γ (t, w)) (u t))
      ({0}ᶜ : Set ℙ) (range (ι ∘ f))ᶜ := by
    rintro v hv ⟨s, hs⟩
    have h₁ : f s = c.symm (chartSheet q (EV := EV) f y (u t) + Γ (t, shrink q (ε t) v)) :=
      hι.injective hs
    have h₂ : s ∈ sphereParam q y '' ball 0 δ₁ := hNs (show f s ∈ N from h₁ ▸ (hz t v).2)
    obtain ⟨u₂, hu₂, rfl⟩ := h₂
    have h₃ : chartSheet q (EV := EV) f y u₂ = chartSheet q (EV := EV) f y (u t) + Γ (t, shrink q (ε t) v) := by
      change c (f (sphereParam q y u₂)) = _
      rw [h₁, c.right_inv (hz t v).1]
    refine shrink_ne_zero q (hε t).1 hv (hsep t _ u₂ (u t) ((hw t v).trans_le hmδ)
      (mem_ball_zero_iff.1 hu₂) ((hu' t).trans_le hmδ) ?_)
    rw [h₃]
    abel
  have hshrink : Continuous fun p : I × ℙ => shrink q (ε p.1) p.2 := by
    refine (chartEquiv q).symm.continuous.comp (Continuous.smul
      (Continuous.div (ε.continuous.comp continuous_fst) (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_snd.norm.pow 2))) fun p => ?_) continuous_snd)
    exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne'
  have hsheet : Continuous fun p : I × ℙ => chartSheet q (EV := EV) f y (u p.1) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h := (k (show dist (u p.1) 0 < r₁ by
      rw [dist_zero_right]
      exact (hu' p.1).trans_le hmr)).2.2.2.continuousAt
    exact h.comp (f := fun p : I × ℙ => u p.1) (u.continuous.comp continuous_fst).continuousAt
  have hΓ' : Continuous fun p : I × ℙ => Γ (p.1, shrink q (ε p.1) p.2) :=
    hΓc.comp_continuous (continuous_fst.prodMk hshrink) fun p =>
      ⟨mem_univ _, mem_ball_zero_iff.2 ((hw p.1 p.2).trans_le hmρ)⟩
  let D : C(I × ℙ, Y) :=
    ⟨fun p => modelDisc q ι f y (ε p.1) (fun w => Γ (p.1, w)) (u p.1) p.2,
      ι.continuous.comp (c.continuousOn_symm.comp_continuous (hsheet.add hΓ')
        fun p => (hz p.1 p.2).1)⟩
  have hDt (t : I) : Continuous (modelDisc q ι f y (ε t) (fun w => Γ (t, w)) (u t)) := by
    have e : (fun v => D (t, v)) = modelDisc q ι f y (ε t) (fun w => Γ (t, w)) (u t) :=
      funext fun _ => rfl
    rw [← e]
    exact D.continuous.comp (Continuous.prodMk_right t)
  refine ⟨fun t => ⟨hDt t, hmaps t⟩, ?_⟩
  exact discClass_eq_of_homotopy q (range (ι ∘ f))ᶜ D (fun t v hv => hmaps t hv)
    (fun _ => rfl) (fun _ => rfl)

end Local

end Novikov.HomotopySphere.EvenSurgery
