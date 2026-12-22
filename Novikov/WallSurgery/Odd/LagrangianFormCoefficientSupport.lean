module

public import Novikov.WallSurgery.Odd.LagrangianFormCoefficientAlgebra
public import Novikov.WallSurgery.Odd.LagrangianFormCoefficientFinset

@[expose] public section

noncomputable section

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality

universe u

theorem exists_finset_supports {π : Type} [CommGroup π] {E : Type u} [TopologicalSpace E]
    {k : ℕ} (g : C(TubeTorus k, E)) (τ' : Chains ℤ (TubeTorus k) (2 * k))
    (ψ : Chains ℤ E k →ₗ[ℤ] MonoidAlgebra ℤ π) :
    ∃ S : Finset π,
      (∀ σ ∈ τ'.support,
        (ψ (generator (g.comp (σ.comp
          (LefschetzDuality.backFace k (2 * k) (by omega)))))).coeff.support ⊆ S) ∧
      (ψ (push ℤ g k (torusMeridianChain k))).coeff.support ⊆ S ∧
      (ψ (push ℤ g k (torusParallelChain k))).coeff.support ⊆ S :=
  exists_finset_support_three τ'.support (fun σ => ψ (generator (g.comp (σ.comp
    (LefschetzDuality.backFace k (2 * k) (by omega)))))) _ _

end Novikov.WallSurgery.Odd
