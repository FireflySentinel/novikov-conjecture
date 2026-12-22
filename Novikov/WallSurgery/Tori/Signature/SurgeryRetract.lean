module

public import Novikov.WallSurgery.Tori.Signature.SurgeryRadialNeck
public import Novikov.WallSurgery.Tori.Signature.SurgeryRadialComp
public import Novikov.WallSurgery.Tori.Signature.SurgeryPrism

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

variable {r q : ℕ}

theorem exists_surgeryRetraction {m : ℕ} (M Y : ClosedOrientedManifold.{0} (m + 1)) {V : TopCat.{0}}
    (a : M.space ⟶ V) (c : Y.space ⟶ V)
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M.space)) (hj : IsOpenEmbedding j)
    (f : C(boxComplement M j, Y.space))
    (cO : ∀ u : boxComplement M j, u.1 ∉ openBox M j 2 → c (f u) = a u.1)
    (cN : ∀ (u : boxComplement M j) t w, u.1 = j (t, w) → ‖w‖ < 2 →
      c (f u) = a (j (t, (2 / ‖w‖) • w)))
    (z : Chains ℤ M.space (m + 1))
    (s : Chains ℤ (boxComplement M j) (m + 1)) (τ : Chains ℤ (Torus r × neck q) m)
    (zi : Chains ℤ M.space (m + 1)) (y₁ : Chains ℤ M.space (m + 1 + 1))
    (hzi : zi ∈ supportedIn ℤ (openBox M j 2) (m + 1))
    (hsplit : z = push ℤ ⟨Subtype.val, continuous_subtype_val⟩ (m + 1) s + zi +
      boundary ℤ (m + 1) y₁)
    (hτ : boundary ℤ m s = push ℤ (neckBox j hj) m τ)
    (hz : boundary ℤ m z = 0) :
    ∃ α : Chains ℤ (Torus r × EuclideanSpace ℝ (Fin q)) (m + 1),
      α ∈ supportedIn ℤ (univ ×ˢ closedBall 0 2) (m + 1) ∧
      boundary ℤ m α = push ℤ neckStretch m τ ∧
      push ℤ (c.hom.comp f) (m + 1) s - push ℤ a.hom (m + 1) z - push ℤ (a.hom.comp j) (m + 1) α ∈
        LinearMap.range (boundary ℤ (m + 1)) := by
  have := M.hausdorff
  obtain ⟨ρ, H, hH, hρ⟩ := exists_radialHomotopy j hj
  exact exists_chain_of_retraction H (neckBox j hj) j hj.isInducing hj.injective neckStretch
    (radialHomotopy_neck j hj ρ H hH) (univ ×ˢ closedBall 0 2) (radialHomotopy_neck_mem j hj ρ H hH)
    f c.hom a.hom (comp_eq_comp_radial a.hom c.hom j hj f cO cN ρ H hH hρ) s τ zi z y₁
    (chains_supportedIn_mono (image_mono (prod_mono subset_rfl ball_subset_closedBall)) hzi)
    hsplit hτ hz

end Novikov.WallSurgery.Tori
