module

public import Novikov.WallSurgery.Tori.Signature.SurgeryRadial

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

variable {r q : ℕ}

theorem comp_eq_comp_radial {M Y V : Type} [TopologicalSpace M] [TopologicalSpace Y]
    [TopologicalSpace V] (a : C(M, V)) (c : C(Y, V))
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M)) (hj : IsOpenEmbedding j)
    (f : C(↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), Y))
    (cO : ∀ u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), u.1 ∉ j '' (univ ×ˢ ball 0 2) →
      c (f u) = a u.1)
    (cN : ∀ (u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) t w, u.1 = j (t, w) → ‖w‖ < 2 →
      c (f u) = a (j (t, (2 / ‖w‖) • w)))
    (ρ : C(↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), M))
    (H : ContinuousMap.Homotopy ρ ⟨Subtype.val, continuous_subtype_val⟩)
    (hH : ∀ (s : unitInterval) (u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) t w, u.1 = j (t, w) →
      H (s, u) = j (t, radialStretch (s : ℝ) w))
    (hρ : ∀ u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), u.1 ∉ range j → ρ u = u.1) :
    c.comp f = a.comp ρ := by
  refine ContinuousMap.ext fun u => ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  by_cases h : u.1 ∈ range j
  · obtain ⟨⟨t, w⟩, hw⟩ := h
    have hρu := hH 0 u t w hw.symm
    rw [H.apply_zero, Set.Icc.coe_zero] at hρu
    have h1 : 1 < ‖w‖ := by
      by_contra h
      exact u.2 ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩, hw⟩
    rcases lt_or_ge ‖w‖ 2 with h2 | h2
    · rw [cN u t w hw.symm h2, hρu, radialStretch_zero (zero_lt_one.trans h1) h2.le]
    · have ho : u.1 ∉ j '' (univ ×ˢ ball 0 2) := by
        rintro ⟨p, hp, e⟩
        rw [← hw] at e
        rw [hj.injective e] at hp
        exact absurd (mem_ball_zero_iff.mp hp.2) (not_lt.mpr h2)
      rw [cO u ho, hρu, radialStretch_of_two_le _ h2, hw]
  · rw [cO u fun ⟨p, _, e⟩ => h ⟨p, e⟩, hρ u h]

end Novikov.WallSurgery.Tori
