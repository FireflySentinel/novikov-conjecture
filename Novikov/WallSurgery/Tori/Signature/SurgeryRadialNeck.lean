module

public import Novikov.WallSurgery.Tori.Signature.SurgeryNeck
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

theorem radialHomotopy_neck {M : Type} [TopologicalSpace M]
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M)) (hj : IsOpenEmbedding j)
    (ρ : C(↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), M))
    (H : ContinuousMap.Homotopy ρ ⟨Subtype.val, continuous_subtype_val⟩)
    (hH : ∀ (s : unitInterval) (u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) t w, u.1 = j (t, w) →
      H (s, u) = j (t, radialStretch (s : ℝ) w)) :
    ρ.comp (neckBox j hj) = j.comp neckStretch := by
  refine ContinuousMap.ext fun x => ?_
  have h := hH 0 (neckBox j hj x) x.1 x.2.1 rfl
  rw [H.apply_zero, Set.Icc.coe_zero,
    radialStretch_zero (zero_lt_one.trans x.2.2.1) x.2.2.2.le] at h
  exact h

theorem radialHomotopy_neck_mem {M : Type} [TopologicalSpace M]
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M)) (hj : IsOpenEmbedding j)
    (ρ : C(↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), M))
    (H : ContinuousMap.Homotopy ρ ⟨Subtype.val, continuous_subtype_val⟩)
    (hH : ∀ (s : unitInterval) (u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) t w, u.1 = j (t, w) →
      H (s, u) = j (t, radialStretch (s : ℝ) w))
    (t : unitInterval) (x : Torus r × neck q) :
    H (t, neckBox j hj x) ∈ j '' (univ ×ˢ closedBall 0 2) := by
  rw [hH t (neckBox j hj x) x.1 x.2.1 rfl]
  exact mem_image_of_mem j (mk_mem_prod (mem_univ x.1) (mem_closedBall_zero_iff.mpr
    (norm_radialStretch_le t.2.1 t.2.2 (zero_lt_one.trans x.2.2.1) x.2.2.2.le)))

end Novikov.WallSurgery.Tori
