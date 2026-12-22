module

public import Novikov.WallSurgery.Odd.LagrangianFormIndependence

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

def extendedCoefficient (c : ℤ)
    (α : EquivariantChains π (Cover U P.map) (m + 2) →ₗ[R] R) : ι ⊕ ι → R :=
  Sum.elim (fun i => ((-1) ^ (m + 2) * c) • bar (α (parallelChain P f i)))
    (fun i => c • bar (α (meridianChain P f i)))

def exteriorBase : Set P.manifold := (removedTubes P f)ᶜ

abbrev exteriorTotal : SubMulAction π (Cover U P.map) :=
  invariantPart (Cover.isQuotientCoveringMap_base U P.map) (exteriorBase P f)

abbrev exteriorIncl : C(exteriorTotal P f, Cover U P.map) :=
  inclTop (Cover.isQuotientCoveringMap_base U P.map) (exteriorBase P f)

omit [T2Space Y] [Fintype ι] in
theorem exists_exterior_lift
    (z0 : Chains ℤ (exteriorBase P f) (2 * (m + 2) + 1))
    (e : Chains ℤ P.manifold (2 * (m + 2)))
    (he : e ∈ supportedIn ℤ ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold) (2 * (m + 2)))
    [Fintype ι] (τi : ι → Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hrel : push ℤ (inclBase (exteriorBase P f)) (2 * (m + 2))
        (boundary ℤ (2 * (m + 2)) z0) =
      e + ∑ i, push ℤ ((tubeInBase P f i).comp (torusIncl (m + 2))) (2 * (m + 2)) (τi i)) :
    ∃ (z1 : Chains ℤ (exteriorTotal P f) (2 * (m + 2) + 1))
      (ec : Chains ℤ (Cover U P.map) (2 * (m + 2))),
      push ℤ (restrictCover (Cover.isQuotientCoveringMap_base U P.map) (exteriorBase P f))
          (2 * (m + 2) + 1) z1 = z0 ∧
      ec ∈ supportedIn ℤ (boundaryCover P) (2 * (m + 2)) ∧
      push ℤ (Cover.base U P.map) (2 * (m + 2))
          (push ℤ (exteriorIncl P f) (2 * (m + 2)) (boundary ℤ (2 * (m + 2)) z1)) =
        push ℤ (Cover.base U P.map) (2 * (m + 2))
          (ec + ∑ i, push ℤ (tubeTorusMap P f i) (2 * (m + 2)) (τi i)) := by
  set hbase := Cover.isQuotientCoveringMap_base U P.map with hb
  set bdM := (manifoldModel (2 * (m + 2) + 1)).boundary P.manifold with hbdM
  obtain ⟨z1, hz1⟩ := push_surjective
    (restrictCover_covering hbase (exteriorBase P f)) (2 * (m + 2) + 1) z0
  have h : e ∈ (supportedIn ℤ (univ : Set bdM) (2 * (m + 2))).map
      (push ℤ (inclBase bdM) (2 * (m + 2))) := by
    rw [map_supportedIn ℤ (inclBase bdM) IsInducing.subtypeVal, image_univ,
      show range (inclBase bdM) = bdM from Subtype.range_val]
    exact he
  obtain ⟨e0, -, he0⟩ := h
  obtain ⟨e1, he1⟩ := push_surjective (restrictCover_covering hbase bdM)
    (2 * (m + 2)) e0
  have hec : push ℤ (Cover.base U P.map) (2 * (m + 2))
      (push ℤ (inclTop hbase bdM) (2 * (m + 2)) e1) = e := by
    rw [push_comp, incl_square, ← push_comp, he1, he0]
  refine ⟨z1, push ℤ (inclTop hbase bdM) (2 * (m + 2)) e1, hz1,
    push_supportedIn ℤ (inclTop hbase bdM) (A := univ) (fun x _ => x.2) _
      (mem_supportedIn_univ _), ?_⟩
  rw [map_add, map_sum, hec, push_comp, incl_square, ← push_comp, push_boundary, hz1, hrel]
  refine congrArg (e + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [push_comp]
  rfl

omit [T2Space Y] in
theorem exists_cap_exterior_boundary (hf : P.IsTubeSystem f) (c : ℤ)
    (τ : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτ : ∀ φ : Cochain ℤ (TubeTorus (m + 2)) (m + 2), φ ∘ₗ boundary ℤ (m + 2) = 0 →
      ∃ v, boundary ℤ (m + 2) v =
        capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) φ τ -
          ((c * φ (torusMeridianChain (m + 2))) • torusParallelChain (m + 2) +
            ((-1) ^ (m + 2) * c * φ (torusParallelChain (m + 2))) •
              torusMeridianChain (m + 2)))
    (τi : ι → Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτi : ∀ i, ∃ v, boundary ℤ (2 * (m + 2)) v = τi i - τ)
    (x ec : Chains ℤ (Cover U P.map) (2 * (m + 2)))
    (hbd : push ℤ (Cover.base U P.map) (2 * (m + 2)) x =
      push ℤ (Cover.base U P.map) (2 * (m + 2))
        (ec + ∑ i, push ℤ (tubeTorusMap P f i) (2 * (m + 2)) (τi i)))
    (α : EquivariantChains π (Cover U P.map) (m + 2) →ₗ[R] R)
    (hα : ∀ v ∈ exteriorChains P f (m + 2 + 1), α (chainBoundary (m + 2) v) = 0) :
    ∃ Y' ∈ supportedIn ℤ (layerSet P f) (m + 2 + 1),
      groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) (underlyingCochain α) x =
        groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) (underlyingCochain α) ec +
          (toEquivariant π (Cover U P.map) (m + 2)).symm
            ((∑ i, extendedCoefficient P f c α (.inl i) • meridianChain P f i) +
              ∑ i, extendedCoefficient P f c α (.inr i) • parallelChain P f i) +
          boundary ℤ (m + 2) Y' := by
  have hψ : ∀ v ∈ supportedIn ℤ (exteriorCover P f) (m + 2 + 1),
      underlyingCochain α (boundary ℤ (m + 2) v) = 0 := fun v hv =>
    hα (toEquivariant π (Cover U P.map) (m + 2 + 1) v) hv
  choose Y' hY hG using fun i => exists_cap_tube P f hf c τ hτ (τi i) (hτi i)
    (underlyingCochain α) hψ i
  refine ⟨∑ i, Y' i, Submodule.sum_mem _ fun i _ => hY i, ?_⟩
  have h1 := cap_eq_groupCapAt ℤ (Cover.isQuotientCoveringMap_base U P.map)
    (show (m + 2) + (m + 2) = 2 * (m + 2) by omega) (underlyingCochain_equivariant α)
    (z' := x) rfl
  have h2 := cap_eq_groupCapAt ℤ (Cover.isQuotientCoveringMap_base U P.map)
    (show (m + 2) + (m + 2) = 2 * (m + 2) by omega) (underlyingCochain_equivariant α)
    hbd.symm
  rw [intCast_int] at h1 h2
  rw [h1.symm.trans h2, map_add, map_sum, Finset.sum_congr rfl fun i _ => hG i,
    Finset.sum_add_distrib, ← map_sum (toEquivariant π (Cover U P.map) (m + 2)).symm,
    ← map_sum (boundary ℤ (m + 2))]
  refine Eq.trans ?_ (add_assoc _ _ _).symm
  refine congrArg (fun y => _ + ((toEquivariant π (Cover U P.map) (m + 2)).symm y + _)) ?_
  have hev : ∀ y, underlyingCochain α ((toEquivariant π (Cover U P.map) (m + 2)).symm y) = α y :=
    fun y => congrArg α ((toEquivariant π (Cover U P.map) (m + 2)).apply_symm_apply y)
  rw [Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [hev]
    exact (smul_assoc _ (bar (α (parallelChain P f i))) (meridianChain P f i)).symm
  · rw [hev]
    exact (smul_assoc _ (bar (α (meridianChain P f i))) (parallelChain P f i)).symm

end

end Novikov.WallSurgery.Odd
