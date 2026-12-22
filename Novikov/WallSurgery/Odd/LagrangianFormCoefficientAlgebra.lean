module

public import Novikov.WallSurgery.Odd.LagrangianFormGeometry
public import Novikov.WallSurgery.Odd.LagrangianCellsFront
public import Novikov.WallSurgery.Odd.LagrangianCellsSheets
public import Novikov.WallSurgery.Even.Duality

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant chainBoundary
  twistedCap underlyingCochain equivariantCochainMap single_smul_chains)
open Novikov.SmoothCobordism (HandleSphere)

universe u

section Algebra

variable {π : Type} [Group π] {E : Type u} {T : Type*} [TopologicalSpace E] [TopologicalSpace T]
  [MulAction π E] [ContinuousConstSMul π E]

def coefficientAt (a : π) : MonoidAlgebra ℤ π →ₗ[ℤ] ℤ :=
  (Finsupp.lapply a).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

omit [Group π] in
theorem coefficientAt_apply (a : π) (x : MonoidAlgebra ℤ π) : coefficientAt a x = x.coeff a := rfl

theorem deckSum_eq_sum {n : ℕ} (a : MonoidAlgebra ℤ π) (x : Chains ℤ E n) (S : Finset π)
    (hS : a.coeff.support ⊆ S) :
    deckSum ℤ π n a x = ∑ h ∈ S, a.coeff h • push ℤ (translate π h⁻¹) n x := by
  change Finsupp.linearCombination ℤ (fun g : π => push ℤ (translate (E := E) π g⁻¹) n)
    a.coeff x = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_subset hS fun h _ hh => ?_
  rw [Finsupp.notMem_support_iff.1 hh, zero_smul]
  rfl

theorem groupCapAt_push_eq_sum (g : C(T, E)) {p q r : ℕ} (h : p + q = r)
    (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) (c : Chains ℤ T r) (S : Finset π)
    (hS : ∀ σ ∈ c.support,
      (ψ (generator (g.comp (σ.comp (LefschetzDuality.backFace q r (by omega)))))).coeff.support ⊆ S) :
    groupCapAt ℤ π p q r h ψ (push ℤ g r c) =
      ∑ a ∈ S, push ℤ ((translate π a⁻¹).comp g) p
        (capAt ℤ p q r h ((coefficientAt a).comp (ψ ∘ₗ push ℤ g q)) c) := by
  have key : ∀ σ ∈ c.support, groupCapAt ℤ π p q r h ψ (push ℤ g r (generator σ)) =
      ∑ a ∈ S, push ℤ ((translate π a⁻¹).comp g) p
        (capAt ℤ p q r h ((coefficientAt a).comp (ψ ∘ₗ push ℤ g q)) (generator σ)) := by
    intro σ hσ
    rw [push_generator, groupCapAt_generator, deckSum_eq_sum _ _ S
      (by rw [ContinuousMap.comp_assoc]; exact hS σ hσ)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : capAt ℤ p q r h ((coefficientAt a).comp (ψ ∘ₗ push ℤ g q)) (generator σ) =
        coefficientAt a (ψ (generator (g.comp (σ.comp (LefschetzDuality.backFace q r (by omega)))))) •
          generator (σ.comp (LefschetzDuality.frontFace p r (by omega))) := by
      refine (linearExtend_generator _ _).trans ?_
      change coefficientAt a (ψ (push ℤ g q (generator (σ.comp (LefschetzDuality.backFace q r (by omega)))))) • _ = _
      rw [push_generator]
    rw [e, map_smul, push_generator, push_generator]
    rfl
  have hc : c = ∑ σ ∈ c.support, c σ • generator σ := by
    conv_lhs => rw [← Finsupp.sum_single c]
    exact Finset.sum_congr rfl fun σ _ => (Finsupp.smul_single_one σ (c σ)).symm
  conv_lhs => rw [hc]
  conv_rhs => rw [hc]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [key σ hσ, Finset.smul_sum]

theorem toEquivariant_deckSum {π : Type} [CommGroup π] {E : Type u} [TopologicalSpace E]
    [MulAction π E] [ContinuousConstSMul π E] {n : ℕ} (a : MonoidAlgebra ℤ π) (x : Chains ℤ E n) :
    toEquivariant π E n (deckSum ℤ π n a x) = bar a • toEquivariant π E n x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, map_zero, zero_smul]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, add_smul]
  | single g r =>
    rw [deckSum_single, bar_single, single_smul_chains]
    rfl

theorem cochain_push_const_sphereChain {X : Type} [TopologicalSpace X] {k : ℕ} (hk : 1 ≤ k)
    (μ : Cochain ℤ X k) (hμ : μ ∘ₗ boundary ℤ k = 0) (p : X) :
    μ (push ℤ (ContinuousMap.const (HandleSphere (k + 1)) p) k (sphereChain k)) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let a : C(HandleSphere (j + 1 + 1), PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  let b : C(PUnit.{1}, X) := ContinuousMap.const _ p
  have e : ContinuousMap.const (HandleSphere (j + 1 + 1)) p = b.comp a := rfl
  have hc : push ℤ a (j + 1) (sphereChain (j + 1)) ∈
      (singularComplex ℤ PUnit.{1}).cycles (j + 1) :=
    (inducedMap ℤ a).maps_cycles (sphereChain_spec (j + 1)).1
  have : Subsingleton (Homology ℤ PUnit.{1} (j + 1)) := subsingleton_of_contractible ℤ j
  obtain ⟨d, hd⟩ := ((singularComplex ℤ PUnit.{1}).cycleClass_eq_zero_iff hc).1
    (Subsingleton.elim _ _)
  have hd' : boundary ℤ (j + 1) (d : Chains ℤ PUnit.{1} (j + 1 + 1)) =
      push ℤ a (j + 1) (sphereChain (j + 1)) := hd
  rw [e, ← push_comp, ← hd']
  exact (congrArg μ (push_boundary ℤ b (j + 1) d)).trans (LinearMap.congr_fun hμ _)

end Algebra

end Novikov.WallSurgery.Odd
