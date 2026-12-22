module

public import Novikov.HomotopySphere.EvenSurgery.Closing.BottFamily
public import Novikov.HomotopySphere.EvenSurgery.Closing.BottStabilized

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

theorem exists_bott_rotation (j s k : ℕ) (hs : 0 < s) [NeZero s] (hsj : 4 * (j + 1) = s + 1)
    (hk : s < k) (hK : 4 * (j + 1) + 1 < k + 1) :
    ∃ b : C(HandleSphere (s + 1), Rotations (k + 1)),
      IsSmoothRotationMap b ∧ b (basePoint (s) hs) = 1 ∧
      (collapseMap b).HomotopicRel (ContinuousMap.const _ OnePoint.infty)
        {(OnePoint.infty : Ambient (s) (k))} ∧
      ∀ (N : ℕ) (Em : Matrix (Fin N) (Fin (k + 1)) ℝ), Emᵀ * Em = 1 →
        ∀ (D : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
          (hD : D (basePoint (s) hs) = 1),
          (∀ u, (D u : Matrix (Fin N) (Fin N) ℝ) =
            Em * (b u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) * Emᵀ +
              (1 - Em * Emᵀ)) →
          ∀ c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1)),
            (∀ i, IsLinearStableCocycle (c i)) → (∀ i, LinearNormalizedPontryagin i (c i)) →
            planeClass c (Nat.le_add_left N N) ((cubeSphereModel (s)).descLoop
              (clutchLoop hs D hD (cubeLoop hs))) j ≠ 0 := by
  obtain ⟨N0, hN0, ℓ, φ, a', ha', C, hφℓ, hℓ, na', C0, Cb, Csmooth, bnull⟩ :=
    exists_bott_family j s k hs hsj hk hK
  exact ⟨C.comp ⟨fun u => ((1 : unitInterval), u), continuous_const.prodMk continuous_id⟩,
    Csmooth, Cb 1, bnull, fun N Em hEm D Db hD c hc hn =>
      bott_stabilized_ne_zero j s k hs hsj N0 hN0 ℓ φ a' ha' C hφℓ hℓ C0 Cb N Em hEm D Db hD c hc hn
        (na' c hc hn)⟩

end Novikov.HomotopySphere.EvenSurgery.Closing
