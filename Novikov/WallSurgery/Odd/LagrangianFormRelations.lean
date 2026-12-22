module

public import Novikov.WallSurgery.Odd.LagrangianFormExists

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant chainBoundary
  twistedCap twistedCap_one intCast_int push_twistedCap twistedCap_boundary
  twistedCap_eq_zero_of_supported twistedCap_mem_supported underlyingCochain
  underlyingCochain_equivariant equivariantCochainMap)
open Novikov.SmoothCobordism (HandleSphere)

universe u

section

variable {d m : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * (m + 2) + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ
  (m + 2) z) (f : ι → FramedTube U P.map (m + 2))

omit [T2Space Y] in
theorem extendedCoefficient_mem_tubeRelations (hf : P.IsTubeSystem f) (c : ℤ)
    (τ : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτ : ∀ φ : Cochain ℤ (TubeTorus (m + 2)) (m + 2), φ ∘ₗ boundary ℤ (m + 2) = 0 →
      ∃ v, boundary ℤ (m + 2) v =
        capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) φ τ -
          ((c * φ (torusMeridianChain (m + 2))) • torusParallelChain (m + 2) +
            ((-1) ^ (m + 2) * c * φ (torusParallelChain (m + 2))) •
              torusMeridianChain (m + 2)))
    (τi : ι → Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτi : ∀ i, ∃ v, boundary ℤ (2 * (m + 2)) v = τi i - τ)
    (z1 : Chains ℤ (exteriorTotal P f) (2 * (m + 2) + 1))
    (ec : Chains ℤ (Cover U P.map) (2 * (m + 2)))
    (hec : ec ∈ supportedIn ℤ (boundaryCover P) (2 * (m + 2)))
    (hbd : push ℤ (Cover.base U P.map) (2 * (m + 2))
        (push ℤ (exteriorIncl P f) (2 * (m + 2)) (boundary ℤ (2 * (m + 2)) z1)) =
      push ℤ (Cover.base U P.map) (2 * (m + 2))
        (ec + ∑ i, push ℤ (tubeTorusMap P f i) (2 * (m + 2)) (τi i)))
    (α : EquivariantChains π (Cover U P.map) (m + 2) →ₗ[R] R)
    (hα : ∀ v ∈ exteriorChains P f (m + 2 + 1), α (chainBoundary (m + 2) v) = 0)
    (hB : ∀ b ∈ supportedChains (boundaryCover P) (smul_mem_boundaryCover P) (m + 2), α b = 0) :
    extendedCoefficient P f c α ∈ tubeRelations P f := by
  obtain ⟨Y', hY, hG⟩ := exists_cap_exterior_boundary P f hf c τ hτ τi hτi _ ec hbd α hα
  set ψ := underlyingCochain α with hψ
  set ι0 := exteriorIncl P f with hι0
  have hcoc : (ψ ∘ₗ push ℤ ι0 (m + 2)) ∘ₗ boundary ℤ (m + 2) = 0 := by
    refine LinearMap.ext fun v => ?_
    change ψ (push ℤ ι0 (m + 2) (boundary ℤ (m + 2) v)) = 0
    rw [push_boundary]
    exact hα (toEquivariant π (Cover U P.map) (m + 2 + 1) (push ℤ ι0 (m + 2 + 1) v))
      (push_supportedIn ℤ ι0 (A := univ) (fun x _ => x.2) _ (mem_supportedIn_univ v))
  set s0 := groupCapAt ℤ π (m + 2 + 1) (m + 2) (2 * (m + 2) + 1) (by omega)
    (ψ ∘ₗ push ℤ ι0 (m + 2)) z1 with hs0
  have hbound : boundary ℤ (m + 2) (push ℤ ι0 (m + 2 + 1) s0) =
      groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) ψ
        (push ℤ ι0 (2 * (m + 2)) (boundary ℤ (2 * (m + 2)) z1)) := by
    have h1 := twistedCap_boundary w (m + 2) (m + 2) (2 * (m + 2)) (by omega)
      (ψ ∘ₗ push ℤ ι0 (m + 2)) hcoc z1
    have h2 := push_twistedCap w ι0 (fun _ _ => rfl) (m + 2) (m + 2) (2 * (m + 2)) (by omega)
      ψ (boundary ℤ (2 * (m + 2)) z1)
    rw [twistedCap_one, twistedCap_one] at h1 h2
    refine (push_boundary ℤ ι0 (m + 2) s0).symm.trans ?_
    exact (congrArg (push ℤ ι0 (m + 2)) h1).trans h2
  have h0 : groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) ψ ec = 0 := by
    have h := twistedCap_eq_zero_of_supported w (boundaryCover P) (m + 2) (m + 2)
      (2 * (m + 2)) (by omega) ψ
      (fun b hb => hB (toEquivariant π (Cover U P.map) (m + 2) b) hb) hec
    rwa [twistedCap_one] at h
  refine ⟨toEquivariant π (Cover U P.map) (m + 2 + 1) (push ℤ ι0 (m + 2 + 1) s0 - Y'), ?_, ?_⟩
  · refine Submodule.sub_mem _
      (push_supportedIn ℤ ι0 (A := univ) (fun x _ => x.2) _ (mem_supportedIn_univ s0)) ?_
    exact supportedComplex_mono (layerSet_subset_exteriorCover P f hf) _ hY
  · have h : boundary ℤ (m + 2) (push ℤ ι0 (m + 2 + 1) s0 - Y') =
        (toEquivariant π (Cover U P.map) (m + 2)).symm
          ((∑ i, extendedCoefficient P f c α (.inl i) • meridianChain P f i) +
            ∑ i, extendedCoefficient P f c α (.inr i) • parallelChain P f i) := by
      rw [map_sub (boundary ℤ (m + 2)), hbound, hG, h0, zero_add]
      exact add_sub_cancel_right _ _
    exact ((toEquivariant π (Cover U P.map) (m + 2)).apply_symm_apply _).symm.trans
      (congrArg (toEquivariant π (Cover U P.map) (m + 2)) h.symm)

end

end Novikov.WallSurgery.Odd
