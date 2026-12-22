module

public import Novikov.HomotopySphere.ArcTubeBasic

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney
open Novikov.WallSurgery
open Novikov.EndCollar (isLocalDiffeomorphAt_of_injective_fderiv)

variable {n : ℕ}


theorem isLocalDiffeomorphAt_collarArc
    (W : CompactManifold.{u} (manifoldModel (n + 1))) {M₀ M₁ : Type u} [TopologicalSpace M₀]
    [CompactSpace M₀] [ChartedSpace (Fin n → ℝ) M₀] [IsManifold (closedModel n) ∞ M₀]
    [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace (Fin n → ℝ) M₁]
    [IsManifold (closedModel n) ∞ M₁]
    (κ₀ : M₀ × EuclideanHalfSpace 1 → W) (κ₁ : M₁ × EuclideanHalfSpace 1 → W)
    (h₀ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₀)
    (h₁ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₁)
    (T : (Fin n → ℝ) × ℝ → W) {e₀ : OpenPartialHomeomorph M₀ (Fin n → ℝ)}
    {e₁ : OpenPartialHomeomorph M₁ (Fin n → ℝ)} (u₀ u₁ : Fin n → ℝ)
    (A₀ A₁ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁) {r t₀ t₁ η m₀ m₁ : ℝ}
    (hη0 : 0 < η) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (htη : t₀ + η < t₁ - η)
    (hA₀ : ∀ v ∈ ball (0 : Fin n → ℝ) r, u₀ + A₀ v ∈ e₀.target)
    (hA₁ : ∀ v ∈ ball (0 : Fin n → ℝ) r, u₁ + A₁ v ∈ e₁.target)
    (hlin₀ : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t < t₀ + η,
      T (v, t) = κ₀ (e₀.symm (u₀ + A₀ v), Collaring.atTime (m₀ * (t - t₀))))
    (hlin₁ : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t, t₁ - η < t →
      T (v, t) = κ₁ (e₁.symm (u₁ + A₁ v), Collaring.atTime (m₁ * (t₁ - t))))
    (hloc : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t ∈ Icc (t₀ + η) (t₁ - η),
      IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞ T (v, t))
    (L : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {Δ : ℝ} (hΔ : Δ = t₁ - t₀)
    (z : EuclideanSpace ℝ (Fin n)) (s : I) (hz : L.symm z ∈ ball (0 : Fin n → ℝ) r) :
    IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
      (fun p : EuclideanSpace ℝ (Fin n) × I => T (L.symm p.1, t₀ + (p.2 : ℝ) * Δ)) (z, s) := by
  have hΔ0 : 0 < Δ := by
    rw [hΔ]
    linarith
  have hnear : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × I in 𝓝 (z, s),
      L.symm p.1 ∈ ball (0 : Fin n → ℝ) r :=
    (L.symm.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hz)
  have htime : Continuous fun p : EuclideanSpace ℝ (Fin n) × I => t₀ + (p.2 : ℝ) * Δ :=
    continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
  have hs01 := s.2
  rcases lt_or_ge (t₀ + (s : ℝ) * Δ) (t₀ + η) with h | h
  · have hs1 : (s : ℝ) < 1 := by
      by_contra hc
      have e : (s : ℝ) = 1 := le_antisymm hs01.2 (not_lt.1 hc)
      rw [e, one_mul, hΔ] at h
      linarith
    have hc := isLocalDiffeomorphAt_collarProduct h₀ he₀ u₀ A₀ L
      (fun q : I => Collaring.atTime (m₀ * Δ * q)) z s (hA₀ _ hz)
      (isLocalDiffeomorphAt_scaleCollarTime (mul_pos hm₀ hΔ0) s hs1)
    refine WallSurgery.Tori.isLocalDiffeomorphAt_congr hc ?_
    filter_upwards [hnear, htime.continuousAt.eventually_lt continuousAt_const h] with p hp hp'
    have e : m₀ * (t₀ + (p.2 : ℝ) * Δ - t₀) = m₀ * Δ * (p.2 : ℝ) := by ring
    rw [hlin₀ _ hp _ hp', e]
  rcases lt_or_ge (t₁ - η) (t₀ + (s : ℝ) * Δ) with h' | h'
  · have hs0 : 0 < (s : ℝ) := by
      refine lt_of_le_of_ne hs01.1 fun e => ?_
      rw [← e, zero_mul, add_zero] at h'
      linarith
    have hc := isLocalDiffeomorphAt_collarProduct h₁ he₁ u₁ A₁ L
      (fun q : I => Collaring.atTime (m₁ * Δ * (1 - q))) z s (hA₁ _ hz)
      (isLocalDiffeomorphAt_reverseScaleTime (mul_pos hm₁ hΔ0) s hs0)
    refine WallSurgery.Tori.isLocalDiffeomorphAt_congr hc ?_
    filter_upwards [hnear, continuousAt_const.eventually_lt htime.continuousAt h'] with p hp hp'
    have e : m₁ * (t₁ - (t₀ + (p.2 : ℝ) * Δ)) = m₁ * Δ * (1 - (p.2 : ℝ)) := by
      rw [hΔ]
      ring
    rw [hlin₁ _ hp _ hp', e]
  have hs0 : 0 < (s : ℝ) := by
    refine lt_of_le_of_ne hs01.1 fun e => ?_
    rw [← e, zero_mul, add_zero] at h
    linarith
  have hs1 : (s : ℝ) < 1 := by
    by_contra hc
    have e : (s : ℝ) = 1 := le_antisymm hs01.2 (not_lt.1 hc)
    rw [e, one_mul, hΔ] at h'
    linarith
  have hLs : IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ L.symm z := by
    refine isLocalDiffeomorphAt_of_injective_fderiv ?_ isOpen_univ
      L.symm.contDiff.contDiffOn (mem_univ z) ?_
    · rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]
    · rw [L.symm.fderiv]
      exact L.symm.injective
  have haff : IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞
      (Prod.map L.symm fun q : I => t₀ + (q : ℝ) * Δ) (z, s) := by
    have k := WallSurgery.Normal.isLocalDiffeomorphAt_prodMap hLs
      (isLocalDiffeomorphAt_affineTime t₀ hΔ0 s hs0 hs1)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact k
  have key := hloc (L.symm z) hz (t₀ + (s : ℝ) * Δ) ⟨h, h'⟩
  exact IsLocalDiffeomorphAt.comp (hf := haff) (hg := key)

end Novikov.HomotopySphere
