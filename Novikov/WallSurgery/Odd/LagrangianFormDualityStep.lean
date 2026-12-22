module

public import Novikov.WallSurgery.Even.Duality

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Even (intCast_int)

universe u

theorem exists_relative_cocycle {π : Type} [CommGroup π] {E W : Type u} [TopologicalSpace E]
    [TopologicalSpace W] [T2Space W] [CompactSpace W] [MulAction π E] [ContinuousConstSMul π E]
    {B : Set W} {n r q : ℕ} (hcol : IsCollaredManifold n B)
    (z0 : Chains ℤ W (n + 1)) (hz0 : IsFundamentalChain B n z0) (f0 : C(E, W))
    (hf0 : IsQuotientCoveringMap f0 π) (z1 : Chains ℤ E (n + 1))
    (hz1 : push ℤ f0 (n + 1) z1 = z0) (h : r + 1 + q = n + 1) (s1 : Chains ℤ E (r + 1))
    (hs1 : boundary ℤ r s1 ∈ supportedIn ℤ (f0 ⁻¹' B) r) :
    ∃ (ψ0 : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) (b : Chains ℤ E (r + 1 + 1))
      (t : Chains ℤ E (r + 1)),
      IsEquivariantCochain ψ0 ∧ ψ0 ∘ₗ boundary ℤ q = 0 ∧
      t ∈ supportedIn ℤ (f0 ⁻¹' B) (r + 1) ∧
      s1 = groupCapAt ℤ π (r + 1) q (n + 1) h ψ0 z1 + t - boundary ℤ (r + 1) b := by
  obtain ⟨D, hD⟩ := exists_groupRingDuality_absolute ℤ hcol hz0 f0 hf0 z1 hz1 (r + 1) q h
  have hs1c : (supportedComplex ℤ (f0 ⁻¹' B)).projection.f (r + 1) s1 ∈
      (Relative.complex ℤ (f0 ⁻¹' B)).cycles (r + 1) :=
    (OAI.Topology.SingularHomology.Subcomplex.projection_mem_cycles _).2 hs1
  obtain ⟨v, hv⟩ := D.surjective ((Relative.complex ℤ (f0 ⁻¹' B)).cycleClass _ hs1c)
  obtain ⟨ψ0, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨hc0, e0⟩ := hD ψ0
  have h' := e0.symm.trans hv
  have hb := ((Relative.complex ℤ (f0 ⁻¹' B)).cycleClass_eq_iff hc0 hs1c).1 h'
  have hb' : (supportedComplex ℤ (f0 ⁻¹' B)).projection.f (r + 1)
      (groupCapAt ℤ π (r + 1) q (n + 1) h ψ0.1 (intCast ℤ (n + 1) z1) - s1) ∈
      (Relative.complex ℤ (f0 ⁻¹' B)).boundaries (r + 1) := hb
  obtain ⟨b, hb⟩ := (OAI.Topology.SingularHomology.Subcomplex.projection_mem_boundaries _).1 hb'
  rw [intCast_int] at hb
  obtain ⟨c0, hc⟩ : ∃ c0, c0 = groupCapAt ℤ π (r + 1) q (n + 1) h ψ0.1 z1 := ⟨_, rfl⟩
  rw [← hc] at hb
  refine ⟨ψ0.1, b, s1 - c0 + boundary ℤ (r + 1) b, ψ0.2.1.1, ψ0.2.2, ?_, by rw [← hc]; abel⟩
  have e : s1 - c0 + boundary ℤ (r + 1) b = -(c0 - s1 - boundary ℤ (r + 1) b) := by
    abel
  rw [e]
  exact neg_mem hb

end Novikov.WallSurgery.Odd
