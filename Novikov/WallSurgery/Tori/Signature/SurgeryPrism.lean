module

public import Novikov.WallSurgery.Tori.Signature.SurgeryChains

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

theorem boundary_mem_cycles_chains {X : Type} [TopologicalSpace X] (m : ℕ)
    (s : Chains ℤ X (m + 1)) : boundary ℤ m s ∈ (singularComplex ℤ X).cycles m :=
  (singularComplex ℤ X).d_mem_cycles m s

theorem exists_chain_of_retraction {X U W E Y V : Type} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace V]
    {ρ val : C(U, X)} (H : ContinuousMap.Homotopy ρ val) (jW : C(W, U)) (j : C(E, X))
    (hji : IsInducing j) (hj : Injective j) (σ : C(W, E)) (hρ : ρ.comp jW = j.comp σ) (S : Set E)
    (hS : ∀ (t : unitInterval) (w : W), H (t, jW w) ∈ j '' S) (f : C(U, Y)) (c : C(Y, V))
    (a : C(X, V)) (hcf : c.comp f = a.comp ρ) {m : ℕ} (s : Chains ℤ U (m + 1))
    (τ : Chains ℤ W m) (zi z : Chains ℤ X (m + 1)) (y₁ : Chains ℤ X (m + 1 + 1))
    (hzi : zi ∈ supportedIn ℤ (j '' S) (m + 1))
    (hsplit : z = push ℤ val (m + 1) s + zi + boundary ℤ (m + 1) y₁)
    (hτ : boundary ℤ m s = push ℤ jW m τ) (hz : boundary ℤ m z = 0) :
    ∃ α : Chains ℤ E (m + 1), α ∈ supportedIn ℤ S (m + 1) ∧ boundary ℤ m α = push ℤ σ m τ ∧
      push ℤ (c.comp f) (m + 1) s - push ℤ a (m + 1) z - push ℤ (a.comp j) (m + 1) α ∈
        LinearMap.range (boundary ℤ (m + 1)) := by
  have hdz : boundary ℤ m (push ℤ val (m + 1) s) = -boundary ℤ m zi := by
    have e : boundary ℤ m z = 0 := hz
    rw [hsplit, map_add, map_add] at e
    have d : boundary ℤ m (boundary ℤ (m + 1) y₁) = 0 := (singularComplex ℤ X).d_sq m y₁
    rw [d, add_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  have hds : boundary ℤ m s ∈ supportedIn ℤ (range jW) m := by
    rw [hτ]
    exact push_supportedIn ℤ jW (fun w _ => mem_range_self w) m (mem_supportedIn_univ τ)
  have hprism := prismHomotopy_boundary H m s
  have hcycle := prismHomotopy_boundary_cycle H m (boundary ℤ m s) (boundary_mem_cycles_chains m s)
  have hmem : prismOperator H m (boundary ℤ m s) - zi ∈ supportedIn ℤ (j '' S) (m + 1) := by
    refine Submodule.sub_mem _ ?_ hzi
    refine prismHomotopy_supportedIn H (range jW) _ ?_ m _ hds
    rintro t _ ⟨w, rfl⟩
    exact hS t w
  obtain ⟨α, hα, hαe⟩ := exists_push_eq j hji _ hmem
  refine ⟨α, hα, ?_, ?_⟩
  · refine injective_push ℤ j hj m ?_
    have e₂ : push ℤ ρ m (boundary ℤ m s) = push ℤ j m (push ℤ σ m τ) := by
      rw [hτ, push_comp, push_comp, hρ]
    have l : push ℤ j m (boundary ℤ m α) = boundary ℤ m (push ℤ j (m + 1) α) :=
      push_boundary ℤ j m α
    rw [l, hαe, map_sub, hcycle, ← e₂]
    have e₁ : push ℤ val m (boundary ℤ m s) = -boundary ℤ m zi :=
      (push_boundary ℤ val m s).trans hdz
    rw [e₁]
    abel
  · have e₁ : push ℤ ρ (m + 1) s = push ℤ val (m + 1) s +
        boundary ℤ (m + 1) (prismOperator H (m + 1) s) + prismOperator H m (boundary ℤ m s) := by
      rw [add_assoc, hprism, add_sub_cancel]
    have e₂ : push ℤ (c.comp f) (m + 1) s = push ℤ a (m + 1) (push ℤ ρ (m + 1) s) := by
      rw [hcf, push_comp]
    have e₃ : push ℤ (a.comp j) (m + 1) α =
        push ℤ a (m + 1) (prismOperator H m (boundary ℤ m s) - zi) := by
      rw [← hαe, push_comp]
    have e₄ : push ℤ ρ (m + 1) s - z - (prismOperator H m (boundary ℤ m s) - zi) =
        boundary ℤ (m + 1) (prismOperator H (m + 1) s - y₁) := by
      rw [e₁, hsplit, map_sub]
      abel
    refine ⟨push ℤ a (m + 1 + 1) (prismOperator H (m + 1) s - y₁), ?_⟩
    have l : boundary ℤ (m + 1) (push ℤ a (m + 1 + 1) (prismOperator H (m + 1) s - y₁)) =
        push ℤ a (m + 1) (boundary ℤ (m + 1) (prismOperator H (m + 1) s - y₁)) :=
      (push_boundary ℤ a (m + 1) _).symm
    rw [l, ← e₄, e₂, e₃, map_sub, map_sub]

end Novikov.WallSurgery.Tori
