module

public import Novikov.StableHomeomorphism.End.Cut.Defs
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Novikov.StableHomeomorphism.End.Cut.HCobordism
public import Novikov.StableHomeomorphism.End.Simply.Cut
public import Novikov.StableHomeomorphism.End.Middle.Top
public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open Set Function Topology
open Novikov.SmoothCobordism OAI.Topology.SingularHomology
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

variable [IsManifold (closedModel (m + 2)) ∞ W]
  (h : W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)

include h

theorem exists_end_cut (r : ℝ) : ∃ c : Cut m W, c.IsEnd (fun x => (h x).2) r := by
  obtain ⟨S, β, side, hβ, hc, hpre, hfr, hr, hb⟩ := exists_initial_level h r
  exact ⟨⟨S, β, hβ, side, hc, hpre, hfr⟩, hr, hb⟩

theorem exists_connected_cut (hm : 4 ≤ m) (r : ℝ) :
    ∃ c : Cut m W, c.IsEnd (fun x => (h x).2) r ∧ c.IsSimplyConnected ∧
      ∀ i < m, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i) :=
  Cut.exists_connected h hm (exists_simplyConnected_cut h hm) m (by omega) le_rfl r

theorem exists_acyclic_cut (hm : 4 ≤ m) (r : ℝ) :
    ∃ c : Cut m W, c.IsEnd (fun x => (h x).2) r ∧ c.IsSimplyConnected ∧
      ∀ i, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i) :=
  Cut.exists_acyclic h hm (exists_connected_cut h hm) r

theorem exists_homotopyCut (hm : 4 ≤ m) (r : ℝ) :
    ∃ c : Cut m W, c.IsHomotopyCut ∧ c.side ⊆ {x | r ≤ (h x).2} ∧
      ∃ b : ℝ, {x | b ≤ (h x).2} ⊆ c.side := by
  obtain ⟨c, hc, hs, hH⟩ := exists_acyclic_cut h hm r
  exact ⟨c, c.isHomotopyCut_of_acyclic h hc hs hH, hc⟩

end Novikov.EndCollar
