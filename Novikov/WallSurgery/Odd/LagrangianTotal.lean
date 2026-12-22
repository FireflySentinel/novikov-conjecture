module

public import Novikov.WallSurgery.Odd.LagrangianSetup
public import Novikov.Fibering.Whitehead.Connected

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair EquivariantChains
  toEquivariant sphereClass chainBoundary chainPush ChainSurjective
  ChainInjective coneModule coneBoundary chainCycles)

universe u

section

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι] 

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z)
  (f : ι → FramedTube U P.map k)

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem isFundamentalChain_base_chain (hk : 2 ≤ k) :
    IsFundamentalChain ((manifoldModel (2 * k + 1)).boundary P.manifold) (2 * k)
      (push ℤ (Cover.base U P.map) (2 * k + 1) P.degreeOne.chain) := by
  have hf := Cover.isQuotientCoveringMap_base U P.map
  set q := Cover.base U P.map with hq
  have htw : ∀ c ∈ Novikov.WallSurgery.Even.twistRelations (E := Cover U P.map) w (2 * k),
      push ℤ q (2 * k) c = 0 := by
    intro c hc
    refine Submodule.span_induction (p := fun y _ => push ℤ q (2 * k) y = 0) ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hc
    rintro _ ⟨⟨g, c⟩, rfl⟩
    have e : q.comp (translate (Multiplicative (Fin d → ℤ)) g) = q := rfl
    rw [map_sub, map_zsmul, push_comp, e, MonoidHom.one_apply, Units.val_one, one_smul, sub_self]
  have hbd : boundary ℤ (2 * k) (push ℤ q (2 * k + 1) P.degreeOne.chain) ∈
      supportedIn ℤ ((manifoldModel (2 * k + 1)).boundary P.manifold) (2 * k) := by
    rw [← push_boundary]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 P.degreeOne.boundary_chain
    rw [← hab, map_add, htw b hb, add_zero]
    exact push_supportedIn ℤ q (mapsTo_preimage _ _) _ ha
  refine ⟨hbd, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hf.surjective x
  have hxi : (manifoldModel (2 * k + 1)).IsInteriorPoint (q y) :=
    ((manifoldModel (2 * k + 1)).isInteriorPoint_or_isBoundaryPoint (q y)).resolve_right hx
  obtain ⟨σ, ⟨s, hs, hσ⟩, hcen, hsum⟩ := P.degreeOne.isOrientationChain y hxi
  have hfib : ∀ a, q (σ a) = q y → σ a = y := by
    intro a ha
    refine hcen a ?_
    have h := (hσ a).2
    rw [show (σ a).1.1 = y.1.1 from ha, left_eq_add, smul_eq_zero] at h
    exact (ContinuousLinearEquiv.refl ℝ _).map_eq_zero_iff.1 (h.resolve_left hs.ne')
  refine Novikov.WallSurgery.Even.isLocalGenerator_push_of_sum hf P.degreeOne.chain σ y
    (P.degreeOne.orientation.sign y) ?_ hfib ?_ ?_
  · exact (Subcomplex.projection_mem_cycles _).2
      (supportedComplex_mono (subset_compl_singleton_iff.2 hx) _ hbd)
  · exact Novikov.WallSurgery.Even.isLocalGenerator_chart (manifoldModel (2 * k + 1)) (by omega)
      (ContinuousLinearEquiv.refl ℝ _) hxi (q.comp σ) hs hσ
  · filter_upwards [hsum] with S hS
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hS

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem isCapDuality_total (hk : 2 ≤ k) :
    Novikov.WallSurgery.Even.IsCapDuality w (boundaryCover P) (2 * k + 1) P.degreeOne.chain := by
  have hfund := isFundamentalChain_base_chain P hk
  refine Novikov.WallSurgery.Even.isCapDuality_of_isFundamentalChain P.manifold (Cover.base U P.map)
    (Cover.isQuotientCoveringMap_base U P.map) P.degreeOne.chain hfund fun p hp => ?_
  obtain ⟨B, ⟨β⟩⟩ := Novikov.WallSurgery.Normal.exists_boundaryManifold P.manifold
  have hcol : IsCollaredManifold (2 * k) ((manifoldModel (2 * k + 1)).boundary P.manifold) := by
    rw [← β.range_eq]
    exact isCollaredManifold_range_boundaryParametrization β
  exact subsingleton_above ℤ hcol hfund (Cover.isQuotientCoveringMap_base U P.map) p hp

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem mapsTo_boundaryCover :
    MapsTo (Cover.map U P.map) (boundaryCover P) (U.proj ⁻¹' (A : Set Y)) := fun x hx => by
  change U.proj x.1.2 ∈ (A : Set Y)
  rw [← x.2]
  exact P.degreeOne.maps_boundary hx

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem quasiIso_boundaryCover :
    (Novikov.WallSurgery.Even.boundaryMap (Cover.map U P.map)
      (mapsTo_boundaryCover P)).QuasiIso := by
  obtain ⟨h, hh⟩ := P.degreeOne.boundary_equiv
  exact Novikov.WallSurgery.Even.quasiIso_boundaryMap_of_homotopyEquiv U P.map _ _ h hh _

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem total_kernel_vanishing (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z) (hP : IsConnectedMap k P.map) :
    (∀ n, ChainSurjective (Cover.map U P.map) n) ∧
    (∀ n, n ≠ k → n ≠ k + 1 → ChainInjective (Cover.map U P.map) n) ∧
    (∀ q, ∀ β : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)),
      IsEquivariantCochain β → β ∘ₗ boundary ℤ q = 0 →
      β ∘ₗ push ℤ (Cover.map U P.map) q ∈ equivariantCoboundaries ℤ (Multiplicative (Fin d → ℤ))
        (∅ : Set (Cover U P.map)) q →
      β ∈ equivariantCoboundaries ℤ (Multiplicative (Fin d → ℤ)) (∅ : Set U.space) q) ∧
    (∀ q, k + 2 ≤ q → ∀ α : Chains ℤ (Cover U P.map) q →ₗ[ℤ]
      MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)), IsEquivariantCochain α →
      α ∘ₗ boundary ℤ q = 0 →
      ∃ δ : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)),
        IsEquivariantCochain δ ∧ δ ∘ₗ boundary ℤ q = 0 ∧ α - δ ∘ₗ push ℤ (Cover.map U P.map) q ∈
          equivariantCoboundaries ℤ (Multiplicative (Fin d → ℤ)) (∅ : Set (Cover U P.map)) q) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact kernel_vanishing_of_odd_duality w U P.map (j + 1) (mapsTo_boundaryCover P)
    (fun g x hx => by
      change U.proj (g • x) ∈ (A : Set Y)
      rw [U.proj_smul]
      exact hx)
    (isCapDuality_total P (by omega)) hX.toIsDualityPair.isCapDuality P.degreeOne.push_chain
    (quasiIso_boundaryCover P)
    (Novikov.Fibering.Whitehead.homology_injective_of_connectedMap U P.map j hP) fun _ _ => rfl

end

end Novikov.WallSurgery.Odd
