module

public import Novikov.WallSurgery.Immersion.Unstable
public import Novikov.WallSurgery.Immersion.Destabilize

@[expose] public section

noncomputable section

open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

section Tube

variable {n q m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]

theorem exists_immersion_tube (hqm : q + m = n) (hm : 0 < m) {k : ℕ}
    (Φ : BundleMonomorphism (tubeModel q m) (closedModel n)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M k) :
    ∃ (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M)
      (hg : IsSmoothImmersion (tubeModel q m) (closedModel n) g),
      hg.differential.StablyHomotopic Φ := by
  obtain ⟨Ψ, hΨ⟩ := exists_unstable_tube hqm hm Φ
  obtain ⟨g, hg, h⟩ := exists_immersion_tube_unstable hqm hm Ψ
  obtain ⟨N, hk, hl, hN⟩ := hΨ.exists_stabilization
  exact ⟨g, hg, ⟨⟨N, hk, hl, BundleMonomorphism.homotopic_trans
    (BundleMonomorphism.homotopic_stabilize h N hk) hN⟩⟩⟩

theorem regularlyHomotopic_tube (hqm : q + m = n) (hm : 0 < m)
    {g₀ g₁ : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M}
    (h₀ : IsSmoothImmersion (tubeModel q m) (closedModel n) g₀)
    (h₁ : IsSmoothImmersion (tubeModel q m) (closedModel n) g₁)
    (h : h₀.differential.StablyHomotopic h₁.differential) :
    RegularlyHomotopic (tubeModel q m) (closedModel n) g₀ g₁ :=
  regularlyHomotopic_tube_unstable hqm hm h₀ h₁
    (homotopic_of_stablyHomotopic_tube hqm hm _ _ h)

end Tube

end Novikov.WallSurgery
