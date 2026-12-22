module

public import Novikov.WallSurgery.Odd.LagrangianFormCoefficientDecomp

@[expose] public section

noncomputable section

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality

universe u

theorem groupCapAt_eq_sum_capAt_torus {π : Type} [CommGroup π] {E : Type u} [TopologicalSpace E]
    [MulAction π E] [ContinuousConstSMul π E] {k : ℕ} (g : C(TubeTorus k, E)) (c : ℤ)
    (τ' : Chains ℤ (TubeTorus k) (2 * k)) (ψ : Chains ℤ E k →ₗ[ℤ] MonoidAlgebra ℤ π)
    (F : Finset π)
    (hF : ∀ σ ∈ τ'.support,
      (ψ (generator (g.comp (σ.comp
        (LefschetzDuality.backFace k (2 * k) (by omega)))))).coeff.support ⊆ F)
    (hMS : (ψ (push ℤ g k (torusMeridianChain k))).coeff.support ⊆ F)
    (hQS : (ψ (push ℤ g k (torusParallelChain k))).coeff.support ⊆ F)
    (W : π → Chains ℤ (TubeTorus k) (k + 1))
    (hW : ∀ a, capAt ℤ k k (2 * k) (by omega) ((coefficientAt a).comp (ψ ∘ₗ push ℤ g k)) τ' =
      (c * coefficientAt a (ψ (push ℤ g k (torusMeridianChain k)))) • torusParallelChain k +
        ((-1) ^ k * c * coefficientAt a (ψ (push ℤ g k (torusParallelChain k)))) •
          torusMeridianChain k + boundary ℤ k (W a)) :
    groupCapAt ℤ π k k (2 * k) (by omega) ψ (push ℤ g (2 * k) τ') =
      c • deckSum ℤ π k (ψ (push ℤ g k (torusMeridianChain k)))
            (push ℤ g k (torusParallelChain k)) +
        ((-1) ^ k * c) •
          deckSum ℤ π k (ψ (push ℤ g k (torusParallelChain k)))
            (push ℤ g k (torusMeridianChain k)) +
        boundary ℤ k (∑ a ∈ F, push ℤ ((translate π a⁻¹).comp g) (k + 1) (W a)) := by
  have h1 : groupCapAt ℤ π k k (2 * k) (by omega) ψ (push ℤ g (2 * k) τ') =
      ∑ a ∈ F, push ℤ ((translate π a⁻¹).comp g) k
        (capAt ℤ k k (2 * k) (by omega) ((coefficientAt a).comp (ψ ∘ₗ push ℤ g k)) τ') :=
    groupCapAt_push_eq_sum g _ ψ τ' F hF
  have hterm := fun a => push_capAt_torus_term g a c ((-1) ^ k * c) (torusParallelChain k)
    (torusMeridianChain k) (W a) (coefficientAt a (ψ (push ℤ g k (torusMeridianChain k))))
    (coefficientAt a (ψ (push ℤ g k (torusParallelChain k)))) _ (hW a)
  refine h1.trans ((Finset.sum_congr rfl fun a _ => hterm a).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    ← map_sum]
  simp only [coefficientAt_apply]
  rw [← deckSum_eq_sum _ _ F hMS, ← deckSum_eq_sum _ _ F hQS]

end Novikov.WallSurgery.Odd
