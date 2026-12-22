module

public import Novikov.WallSurgery.Odd.LagrangianFormCoefficientAlgebra

@[expose] public section

noncomputable section

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality

universe u

theorem exists_capAt_torus_decomposition {k : ℕ} (c : ℤ)
    (τ τ' : Chains ℤ (TubeTorus k) (2 * k)) (v : Chains ℤ (TubeTorus k) (2 * k + 1))
    (hv : boundary ℤ (2 * k) v = τ' - τ) (φ : Cochain ℤ (TubeTorus k) k)
    (hφ : φ ∘ₗ boundary ℤ k = 0)
    (hτ : ∃ v, boundary ℤ k v = capAt ℤ k k (2 * k) (by omega) φ τ -
        ((c * φ (torusMeridianChain k)) • torusParallelChain k +
          ((-1) ^ k * c * φ (torusParallelChain k)) • torusMeridianChain k)) :
    ∃ W, capAt ℤ k k (2 * k) (by omega) φ τ' =
      (c * φ (torusMeridianChain k)) • torusParallelChain k +
        ((-1) ^ k * c * φ (torusParallelChain k)) • torusMeridianChain k + boundary ℤ k W := by
  obtain ⟨v', hv'⟩ := hτ
  refine ⟨v' + capAt ℤ (k + 1) k (2 * k + 1) (by omega) φ v, ?_⟩
  have e : τ' = τ + boundary ℤ (2 * k) v := by
    rw [hv]
    abel
  have h1 : capAt ℤ k k (2 * k) (by omega) φ (boundary ℤ (2 * k) v) =
      boundary ℤ k (capAt ℤ (k + 1) k (2 * k + 1) (by omega) φ v) :=
    capAt_boundary_of_cocycle k k (2 * k) (by omega) hφ v
  have h2 : capAt ℤ k k (2 * k) (by omega) φ τ =
      ((c * φ (torusMeridianChain k)) • torusParallelChain k +
        ((-1) ^ k * c * φ (torusParallelChain k)) • torusMeridianChain k) + boundary ℤ k v' := by
    rw [hv']
    exact (add_sub_cancel _ _).symm
  rw [map_add (boundary ℤ k)]
  conv_lhs => rw [e]
  rw [map_add (capAt ℤ k k (2 * k) _ φ), h1, h2]
  abel

theorem push_capAt_torus_term {π : Type} [CommGroup π] {E : Type u} [TopologicalSpace E]
    [MulAction π E] [ContinuousConstSMul π E] {k : ℕ} (g : C(TubeTorus k, E)) (a : π)
    (κ μ : ℤ) (x y : Chains ℤ (TubeTorus k) k) (W : Chains ℤ (TubeTorus k) (k + 1))
    (s t : ℤ) (C : Chains ℤ (TubeTorus k) k)
    (hC : C = (κ * s) • x + (μ * t) • y + boundary ℤ k W) :
    push ℤ ((translate π a⁻¹).comp g) k C =
      κ • (s • push ℤ (translate π a⁻¹) k (push ℤ g k x)) +
        μ • (t • push ℤ (translate π a⁻¹) k (push ℤ g k y)) +
        boundary ℤ k (push ℤ ((translate π a⁻¹).comp g) (k + 1) W) := by
  have hcomp : ∀ u : Chains ℤ (TubeTorus k) k, push ℤ ((translate π a⁻¹).comp g) k u =
      push ℤ (translate π a⁻¹) k (push ℤ g k u) := fun u => (push_comp ℤ g _ k u).symm
  have hbd : push ℤ ((translate π a⁻¹).comp g) k (boundary ℤ k W) =
      boundary ℤ k (push ℤ ((translate π a⁻¹).comp g) (k + 1) W) :=
    push_boundary ℤ ((translate π a⁻¹).comp g) k W
  rw [hC, map_add, map_add, map_zsmul, map_zsmul, hbd, hcomp x, hcomp y, mul_smul, mul_smul]

end Novikov.WallSurgery.Odd
