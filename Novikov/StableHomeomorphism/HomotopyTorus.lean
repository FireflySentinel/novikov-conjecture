module

public import Novikov.StableHomeomorphism.Torus
public import Mathlib.Geometry.Manifold.Diffeomorph
import Novikov.WallSurgery.Tori.TorusCover

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace Novikov

theorem exists_diffeomorph_torus_cover (n : ℕ) (hn : 6 ≤ n) (τ : Type) [TopologicalSpace τ]
    [ChartedSpace (Fin n → ℝ) τ] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ τ]
    (h : τ ≃ₜ UnitAddTorus (Fin n)) :
    ∃ (k : ℕ) (hk : k ≠ 0),
      letI := pullbackChartedSpace (H := Fin n → ℝ)
        (isLocalHomeomorph_pullback_fst (f := ⇑h) h.continuous
          (isLocalHomeomorph_torusCovering n hk))
      Nonempty (UnitAddTorus (Fin n) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯
        Function.Pullback h (torusCovering n k)) :=
  WallSurgery.Tori.exists_diffeomorph_torus_cover_of_homeomorph n hn τ h

end Novikov
