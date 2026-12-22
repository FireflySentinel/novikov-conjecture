module

public import Novikov.WallSurgery.Even.Kernel51
public import Novikov.WallSurgery.Normal.Boundary
public import Novikov.LefschetzDuality.Statements

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.SmoothCobordism (CompactManifold)

universe u

theorem twistCoefficients_one {π : Type} [Group π] :
    twistCoefficients (1 : π →* ℤˣ) = LinearMap.id := by
  refine LinearMap.ext fun a => ?_
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g n =>
    rw [twistCoefficients_single, MonoidHom.one_apply, Units.val_one, one_mul,
      LinearMap.id_apply]

theorem twistedCap_one {π : Type} [Group π] {E : Type*} [TopologicalSpace E] [MulAction π E]
    [ContinuousConstSMul π E] (p q n : ℕ) (h : p + q = n)
    (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) :
    twistedCap (1 : π →* ℤˣ) p q n h ψ = groupCapAt ℤ π p q n h ψ := by
  rw [twistedCap_eq, twistCoefficients_one, LinearMap.id_comp]

theorem intCast_int {X : Type*} [TopologicalSpace X] (n : ℕ) (c : Chains ℤ X n) :
    intCast ℤ n c = c := by
  exact Finsupp.ext fun _ => Int.cast_id

theorem isCapDuality_of_isFundamentalChain {π : Type} [Group π] {n : ℕ}
    (M : CompactManifold.{u} (manifoldModel (n + 1))) {E : Type u} [TopologicalSpace E]
    [MulAction π E] [ContinuousConstSMul π E] (f : C(E, M)) (hf : IsQuotientCoveringMap f π)
    (z : Chains ℤ E (n + 1))
    (hz : IsFundamentalChain ((manifoldModel (n + 1)).boundary M) n (push ℤ f (n + 1) z))
    (hv : ∀ p, n + 1 < p → Subsingleton (Homology ℤ E p) ∧
      Subsingleton (Relative.Homology ℤ (f ⁻¹' (manifoldModel (n + 1)).boundary M) p) ∧
      Subsingleton (EquivariantCohomology ℤ π (∅ : Set E) p) ∧
      Subsingleton (EquivariantCohomology ℤ π (f ⁻¹' (manifoldModel (n + 1)).boundary M) p)) :
    IsCapDuality (1 : π →* ℤˣ) (f ⁻¹' (manifoldModel (n + 1)).boundary M) (n + 1) z := by
  obtain ⟨B, ⟨β⟩⟩ := Normal.exists_boundaryManifold M
  have hcol : IsCollaredManifold n ((manifoldModel (n + 1)).boundary M) := by
    rw [← β.range_eq]
    exact isCollaredManifold_range_boundaryParametrization β
  refine ⟨hv, fun p q h => ?_, fun p q h => ?_⟩
  · obtain ⟨D, hD⟩ := exists_groupRingDuality_absolute ℤ hcol hz f hf z rfl p q h
    refine ⟨D, fun ψ => ?_⟩
    have e : twistedCap (1 : π →* ℤˣ) p q (n + 1) h ψ.1 z =
        groupCapAt ℤ π p q (n + 1) h ψ.1 (intCast ℤ (n + 1) z) := by
      rw [twistedCap_one, intCast_int]
    obtain ⟨hc, hDc⟩ := hD ψ
    refine ⟨e ▸ hc, hDc.trans (congrArg _ (Subtype.ext ?_))⟩
    exact congrArg ((supportedComplex ℤ
      (f ⁻¹' (manifoldModel (n + 1)).boundary M)).projection.f p) e.symm
  · obtain ⟨D, hD⟩ := exists_groupRingDuality_relative ℤ hcol hz f hf z rfl p q h
    refine ⟨D, fun ψ => ?_⟩
    have e : twistedCap (1 : π →* ℤˣ) p q (n + 1) h ψ.1 z =
        groupCapAt ℤ π p q (n + 1) h ψ.1 (intCast ℤ (n + 1) z) := by
      rw [twistedCap_one, intCast_int]
    obtain ⟨hc, hDc⟩ := hD ψ
    refine ⟨e ▸ hc, hDc.trans (congrArg _ (Subtype.ext ?_))⟩
    exact e.symm

end Novikov.WallSurgery.Even
