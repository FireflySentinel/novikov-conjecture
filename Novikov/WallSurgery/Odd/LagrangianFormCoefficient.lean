module

public import Novikov.WallSurgery.Odd.LagrangianFormCoefficientTorus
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

section Tubes

variable {d m : ℕ} {Y : Type u} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * (m + 2) + 1)} {ξ : ProjectionBundle Y} {ι : Type}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ
  (m + 2) z) (f : ι → FramedTube U P.map (m + 2))

def layerSet : Set (Cover U P.map) :=
  Cover.base U P.map ⁻¹' ⋃ i, tubeInBase P f i '' (univ ×ˢ sphere 0 1)

def tubeTorusMap (i : ι) : C(TubeTorus (m + 2), Cover U P.map) :=
  (f i).comp (torusIncl (m + 2))

theorem smul_tubeTorusMap_mem_layerSet (i : ι) (g : π) (t : TubeTorus (m + 2)) :
    g • tubeTorusMap P f i t ∈ layerSet P f :=
  mem_iUnion.2 ⟨i, torusIncl (m + 2) t, ⟨mem_univ _, t.2.2⟩, rfl⟩

theorem layerSet_subset_exteriorCover (hf : P.IsTubeSystem f) :
    layerSet P f ⊆ exteriorCover P f := by
  intro x hx h
  obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hx
  obtain ⟨g, hg⟩ := (Cover.isQuotientCoveringMap_base U P.map).apply_eq_iff_mem_orbit.1
    (show Cover.base U P.map x = Cover.base U P.map (f i q) from e.symm)
  have h1 : f i q ∈ exteriorCover P f :=
    tube_mem_exteriorCover P f hf i q.1 (mem_sphere_zero_iff_norm.1 hq.2).ge
  have h2 := smul_mem_exteriorCover P f g _ h1
  rw [show g • f i q = x from hg] at h2
  exact h2 h

theorem push_tubeTorusMap_meridian (i : ι) :
    push ℤ (tubeTorusMap P f i) (m + 2) (torusMeridianChain (m + 2)) =
      (toEquivariant π (Cover U P.map) (m + 2)).symm (meridianChain P f i) := by
  change push ℤ (tubeTorusMap P f i) (m + 2)
    (push ℤ (torusMeridian (m + 2)) (m + 2) (sphereChain (m + 2))) =
    push ℤ (f i) (m + 2) (push ℤ (meridian (m + 2)) (m + 2) (sphereChain (m + 2)))
  rw [push_comp, push_comp]
  rfl

theorem push_tubeTorusMap_parallel (i : ι) :
    push ℤ (tubeTorusMap P f i) (m + 2) (torusParallelChain (m + 2)) =
      (toEquivariant π (Cover U P.map) (m + 2)).symm (parallelChain P f i) := by
  change push ℤ (tubeTorusMap P f i) (m + 2)
    (push ℤ (torusParallel (m + 2)) (m + 2) (sphereChain (m + 2))) =
    push ℤ (f i) (m + 2) (push ℤ (parallel (m + 2)) (m + 2) (sphereChain (m + 2)))
  rw [push_comp, push_comp]
  rfl

theorem exists_cap_tube (hf : P.IsTubeSystem f) (c : ℤ)
    (τ : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτ : ∀ φ : Cochain ℤ (TubeTorus (m + 2)) (m + 2), φ ∘ₗ boundary ℤ (m + 2) = 0 →
      ∃ v, boundary ℤ (m + 2) v =
        capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) φ τ -
          ((c * φ (torusMeridianChain (m + 2))) • torusParallelChain (m + 2) +
            ((-1) ^ (m + 2) * c * φ (torusParallelChain (m + 2))) •
              torusMeridianChain (m + 2)))
    (τ' : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτ' : ∃ v, boundary ℤ (2 * (m + 2)) v = τ' - τ)
    (ψ : Chains ℤ (Cover U P.map) (m + 2) →ₗ[ℤ] R)
    (hψ : ∀ v ∈ supportedIn ℤ (exteriorCover P f) (m + 2 + 1), ψ (boundary ℤ (m + 2) v) = 0)
    (i : ι) :
    ∃ Y' ∈ supportedIn ℤ (layerSet P f) (m + 2 + 1),
      groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) ψ
          (push ℤ (tubeTorusMap P f i) (2 * (m + 2)) τ') =
        (toEquivariant π (Cover U P.map) (m + 2)).symm
          (c • (bar (ψ ((toEquivariant π (Cover U P.map) (m + 2)).symm (meridianChain P f i))) •
              parallelChain P f i) +
            ((-1) ^ (m + 2) * c) •
              (bar (ψ ((toEquivariant π (Cover U P.map) (m + 2)).symm (parallelChain P f i))) •
                meridianChain P f i)) +
          boundary ℤ (m + 2) Y' := by
  obtain ⟨Y', hY, e⟩ := exists_cap_torus_push (tubeTorusMap P f i) c τ τ' hτ hτ' ψ
    (fun x => by
      rw [push_boundary]
      exact hψ _ (push_supportedIn ℤ (tubeTorusMap P f i) (A := univ)
        (fun t _ => layerSet_subset_exteriorCover P f hf
          (by simpa only [one_smul] using smul_tubeTorusMap_mem_layerSet P f i 1 t)) _
        (mem_supportedIn_univ _)))
    (layerSet P f) (fun a t => smul_tubeTorusMap_mem_layerSet P f i a t)
  refine ⟨Y', hY, e.trans (congrArg (· + _) ?_)⟩
  refine (toEquivariant π (Cover U P.map) (m + 2)).injective ?_
  rw [AddEquiv.apply_symm_apply, map_add, map_zsmul, map_zsmul, toEquivariant_deckSum,
    toEquivariant_deckSum, push_tubeTorusMap_meridian, push_tubeTorusMap_parallel,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Tubes

end Novikov.WallSurgery.Odd
