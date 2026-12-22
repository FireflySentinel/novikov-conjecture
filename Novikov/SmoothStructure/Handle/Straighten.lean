module

public import Novikov.SmoothStructure.Smooth
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Novikov.SmoothStructure.Handle.Solved
import Novikov.SmoothStructure.Handle.Alexander

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov

abbrev HandleSpace (k n : ℕ) := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)

def DiffStructure.handleSpace (k n : ℕ) : DiffStructure 𝓘(ℝ, HandleSpace k n) (HandleSpace k n) :=
  DiffStructure.ofChartedSpace _ _

open DiffStructure

theorem exists_isotopy_straightening_handle {k n m : ℕ} (hm : 5 ≤ k + n)
    (τ σ : DiffStructure (manifoldModel m) (HandleSpace k n))
    (hτ : (handleSpace k n).SmoothOn τ id univ) (hτ' : τ.SmoothOn (handleSpace k n) id univ)
    (Γ : τ.Concordance σ)
    (hΓ : Γ.total.AgreeNear (τ.prod interval) {x | 1 ≤ ‖x.1.1‖ ∨ x.2 = 0}) :
    ∃ h : Isotopy (HandleSpace k n × unitInterval) (HandleSpace k n × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (τ.prod interval).IsImbeddingNear Γ.total (h.slice 1)
        ((closedBall 0 1 ×ˢ closedBall 0 1) ×ˢ univ) ∧
      h.IsRel {x | 1 ≤ ‖x.1.1‖ ∨ x.2 = 0} ∧
      h.Respects (univ ×ˢ {1}) ∧
      ∃ r : ℝ, ∀ t x, r ≤ ‖x.1.2‖ → h.slice t x = x := by
  have dim : m = k + n := dim_eq_of_smooth_id τ hτ hτ'
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 + 1 := ⟨m - 2, by omega⟩
  have hk : k + n = q + 1 + 1 := dim.symm
  have hq : 3 ≤ q := by omega
  obtain ⟨α, αs, αp, αi, αid⟩ := exists_torus_data n
  obtain ⟨G, δ, δ0, hrel, htop, hC, hnorm, hemb⟩ :=
    exists_solved_handle hk hq hτ hτ' Γ hΓ α αs αp αi αid
  exact exists_isotopy_of_solution τ Γ G δ0 hrel htop hC hnorm hemb

end Novikov
