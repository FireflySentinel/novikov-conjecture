module

public import Novikov.WallSurgery.Odd.LagrangianFormCoefficientSum
public import Novikov.WallSurgery.Odd.LagrangianFormCoefficientSupport
public import Novikov.WallSurgery.Odd.LagrangianFormGeometry
public import Novikov.WallSurgery.Odd.LagrangianCellsFront
public import Novikov.WallSurgery.Odd.LagrangianCellsSheets
public import Novikov.WallSurgery.Even.Duality

@[expose] public section

noncomputable section

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality

universe u

theorem exists_cap_torus_push {π : Type} [CommGroup π] {E : Type u} [TopologicalSpace E]
    [MulAction π E] [ContinuousConstSMul π E] {k : ℕ} (g : C(TubeTorus k, E)) (c : ℤ)
    (τ τ' : Chains ℤ (TubeTorus k) (2 * k))
    (hτ : ∀ φ : Cochain ℤ (TubeTorus k) k, φ ∘ₗ boundary ℤ k = 0 →
      ∃ v, boundary ℤ k v = capAt ℤ k k (2 * k) (by omega) φ τ -
          ((c * φ (torusMeridianChain k)) • torusParallelChain k +
            ((-1) ^ k * c * φ (torusParallelChain k)) • torusMeridianChain k))
    (hτ' : ∃ v, boundary ℤ (2 * k) v = τ' - τ)
    (ψ : Chains ℤ E k →ₗ[ℤ] MonoidAlgebra ℤ π)
    (hψ : ∀ x, ψ (push ℤ g k (boundary ℤ k x)) = 0) (S : Set E)
    (hS : ∀ (a : π) t, a • g t ∈ S) :
    ∃ Y' ∈ supportedIn ℤ S (k + 1),
      groupCapAt ℤ π k k (2 * k) (by omega) ψ (push ℤ g (2 * k) τ') =
        c • deckSum ℤ π k (ψ (push ℤ g k (torusMeridianChain k)))
              (push ℤ g k (torusParallelChain k)) +
          ((-1) ^ k * c) •
            deckSum ℤ π k (ψ (push ℤ g k (torusParallelChain k)))
              (push ℤ g k (torusMeridianChain k)) +
          boundary ℤ k Y' := by
  obtain ⟨v, hv⟩ := hτ'
  obtain ⟨F, hF, hMS, hQS⟩ := exists_finset_supports g τ' ψ
  have hcoc : ∀ a, ((coefficientAt a).comp (ψ ∘ₗ push ℤ g k)) ∘ₗ boundary ℤ k = 0 := by
    intro a
    refine LinearMap.ext fun x => ?_
    change coefficientAt a (ψ (push ℤ g k (boundary ℤ k x))) = 0
    rw [hψ, map_zero]
  have hex : ∀ a, ∃ W, capAt ℤ k k (2 * k) (by omega)
        ((coefficientAt a).comp (ψ ∘ₗ push ℤ g k)) τ' =
      (c * coefficientAt a (ψ (push ℤ g k (torusMeridianChain k)))) • torusParallelChain k +
        ((-1) ^ k * c * coefficientAt a (ψ (push ℤ g k (torusParallelChain k)))) •
          torusMeridianChain k + boundary ℤ k W := fun a =>
    exists_capAt_torus_decomposition c τ τ' v hv _ (hcoc a) (hτ _ (hcoc a))
  choose W hW using hex
  refine ⟨∑ a ∈ F, push ℤ ((translate π a⁻¹).comp g) (k + 1) (W a),
    Submodule.sum_mem _ fun a _ => push_supportedIn ℤ ((translate π a⁻¹).comp g) (A := Set.univ)
      (fun t _ => hS a⁻¹ t) _ (mem_supportedIn_univ _), ?_⟩
  exact groupCapAt_eq_sum_capAt_torus g c τ' ψ F hF hMS hQS W hW

end Novikov.WallSurgery.Odd
