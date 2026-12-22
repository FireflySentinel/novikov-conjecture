module

public import Novikov.WallSurgery.Odd.LagrangianOrthogonalCycle

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair EquivariantChains
  toEquivariant chainBoundary chainPush ChainSurjective coneModule coneBoundary chainCycles
  twistedCap equivariantCochainMap underlyingCochain cocyclePullback surgeryKernel)

universe u

section

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z)
  (f : ι → FramedTube U P.map k)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_exterior_functional (hk : 2 ≤ k) (hP : IsConnectedMap k P.map)
    (hf : P.IsTubeSystem f)
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k)
    (hcore : D.core = coreChain P f) (hparallel : D.parallel = parallelChain P f)
    (hdisc : D.disc = discTubeChain P f) (hcollar : D.collar = collarTubeChain P f)
    (h : (ι ⊕ ι → R) →ₗ[R] R) (hh : ∀ x ∈ tubeRelations P f, h x = 0) :
    ∃ (a : EquivariantChains π (coverExterior P f) k →ₗ[R] R)
      (b : EquivariantChains π U.space (k + 1) →ₗ[R] R),
      (∀ s : EquivariantChains π U.space (k + 1 + 1), b (chainBoundary (k + 1) s) = 0) ∧
      (∀ s : EquivariantChains π (coverExterior P f) (k + 1),
        b (chainPush (coverExteriorMap P f) (coverExteriorMap_smul P f) (k + 1) s) =
          a (chainBoundary k s)) ∧
      (∀ (c : EquivariantChains π (boundarySheet P) k)
          (c' : EquivariantChains π (coverExterior P f) k),
        chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) k c' =
            chainPush (boundarySheetInclusion P) (boundarySheetInclusion_smul P) k c →
          a c' = 0) ∧
      (∀ c : EquivariantChains π (targetSheet (A := A) (U := U)) (k + 1),
        b (chainPush targetSheetInclusion targetSheetInclusion_smul (k + 1) c) = 0) ∧
      ∀ v : ι ⊕ ι → R, ∃ (m : EquivariantChains π (coverExterior P f) k)
        (y : EquivariantChains π U.space (k + 1)),
        chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) k m =
          boundaryCombination P f v ∧
        chainBoundary k y = chainPush (Cover.map U P.map) (coverMap_smul P) k
          (boundaryCombination P f v) ∧
        a m = h v + b y := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M₀, h', hJM, hh0, hhZ⟩ :=
    exists_cycle_functional n P f hk hf D hcore hparallel hdisc hcollar h hh
  let fX := coverExteriorMap P f
  let hfX := coverExteriorMap_smul P f
  have hdC := Novikov.WallSurgery.Even.coneBoundary_boundary fX hfX
  let fB : C(boundarySheet P, targetSheet (A := A) (U := U)) :=
    restrictedMap (Cover.map U P.map) (mapsTo_boundaryCover P)
  have hfB : ∀ (a : π) x, fB (a • x) = a • fB x := fun _ _ => rfl
  let αB : C(boundarySheet P, coverExterior P f) :=
    ⟨fun x => ⟨x.1, boundaryCover_subset_exteriorCover P f hf x.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hαB : ∀ (a : π) x, αB (a • x) = a • αB x := fun _ _ => rfl
  have hfreeF := U.eq_one_of_smul_eq
  have hfreeE : ∀ (a : π) (x : Cover U P.map), a • x = x → a = 1 := fun a x e =>
    hfreeF a x.1.2 (congrArg (fun y : Cover U P.map => y.1.2) e)
  have := fun i => projective_coneModule (E := coverExterior P f) (E' := U.space)
    (fun (a : π) x e => hfreeE a x.1 (congrArg Subtype.val e)) hfreeF i
  have := fun i => projective_coneModule (E := boundarySheet P)
    (E' := targetSheet (A := A) (U := U))
    (fun (a : π) x e => hfreeE a x.1 (congrArg Subtype.val e))
    (fun (a : π) x e => hfreeF a x.1 (congrArg Subtype.val e)) i
  have hBex : ∀ j < n + 1 + 1 + 1, chainCycles (coneBoundary fB hfB) j ≤
      LinearMap.range (coneBoundary fB hfB j) := fun j _ =>
    Novikov.WallSurgery.Even.chainCycles_le_range_of_degree fB hfB j
      (chainSurjective_restricted (Cover.map U P.map) (mapsTo_boundaryCover P)
        (quasiIso_boundaryCover P))
      (fun m _ => chainInjective_restricted (Cover.map U P.map) (mapsTo_boundaryCover P)
        (quasiIso_boundaryCover P) m)
  have hsqB : targetSheetInclusion.comp fB = fX.comp αB := rfl
  have hα : (coverExteriorInclusion P f).comp αB = boundarySheetInclusion P := rfl
  have hJα : ∀ (m : ℕ) (c : EquivariantChains π (boundarySheet P) m),
      chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) m
          (chainPush αB hαB m c) =
        chainPush (boundarySheetInclusion P) (boundarySheetInclusion_smul P) m c := fun m c =>
    chainPush_chainPush αB hαB (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f)
      (boundarySheetInclusion P) (boundarySheetInclusion_smul P) hα m c
  obtain ⟨t, htd, htφ, hth⟩ := exists_relative_extension (coneBoundary fX hfX)
    (coneBoundary fB hfB) hdC (Novikov.WallSurgery.Even.coneBoundary_boundary fB hfB)
    (coneMap αB hαB targetSheetInclusion targetSheetInclusion_smul)
    (coneMap_coneBoundary fB hfB fX hfX αB hαB targetSheetInclusion targetSheetInclusion_smul
      hsqB) (n + 1)
    (chainCycles_exteriorCone_le_range P f hk hf hP D) hBex
    (exists_cone_extension n P f αB hαB hα) h' hh0
  let a := t ∘ₗ coneInl (n + 1)
  let b := t ∘ₗ coneInr (n + 1)
  have hsplit : ∀ x y, t (coneInl (n + 1) x + coneInr (n + 1) y) = a x + b y := fun x y =>
    map_add t _ _
  have hφ0 : ∀ (c : EquivariantChains π (boundarySheet P) (n + 1))
      (c₂ : EquivariantChains π (targetSheet (A := A) (U := U)) (n + 1 + 1)),
      a (chainPush αB hαB (n + 1) c) +
        b (chainPush targetSheetInclusion targetSheetInclusion_smul (n + 1 + 1) c₂) = 0 :=
    fun c c₂ => by
      have h1 := htφ (coneInl (n + 1) c + coneInr (n + 1) c₂)
      rw [map_add (coneMap αB hαB targetSheetInclusion targetSheetInclusion_smul (n + 1 + 1)),
        coneMap_coneInl, coneMap_coneInr, hsplit] at h1
      exact h1
  refine ⟨a, b, fun s => ?_, fun s => ?_, fun c c' hc => ?_, fun c => ?_, fun v => ?_⟩
  · have h1 := htd (coneInr (n + 1 + 1) s)
    rw [coneBoundary_coneInr fX hfX (n + 1)] at h1
    exact h1
  · have h1 := htd (coneInl (n + 1 + 1) s)
    rw [coneBoundary_coneInl fX hfX (n + 1), map_sub t, sub_eq_zero] at h1
    exact h1
  · have e : c' = chainPush αB hαB (n + 1) c :=
      chainPush_exteriorInclusion_injective P f (n + 1) (hc.trans (hJα (n + 1) c).symm)
    have h1 := hφ0 c 0
    rw [map_zero, map_zero, add_zero] at h1
    rw [e]
    exact h1
  · have h1 := hφ0 0 c
    rwa [map_zero, map_zero, zero_add] at h1
  · refine ⟨M₀ v, fillingCombination P f D v, hJM v,
      chainBoundary_fillingCombination P f hk D hcore hparallel hcollar v, ?_⟩
    obtain ⟨hz, hzv⟩ := hhZ v
    have h1 := (hth ⟨_, hz⟩).trans hzv
    rw [map_sub t, sub_eq_iff_eq_add] at h1
    exact h1

end

end Novikov.WallSurgery.Odd
