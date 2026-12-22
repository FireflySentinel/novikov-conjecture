module

public import Novikov.WallSurgery.Odd.LagrangianOrthogonal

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

abbrev boundarySheet : SubMulAction π (Cover U P.map) :=
  invariantPart (Cover.isQuotientCoveringMap_base U P.map)
    ((manifoldModel (2 * k + 1)).boundary P.manifold)

abbrev boundarySheetInclusion : C(boundarySheet P, Cover U P.map) :=
  inclTop (Cover.isQuotientCoveringMap_base U P.map)
    ((manifoldModel (2 * k + 1)).boundary P.manifold)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem boundarySheetInclusion_smul (g : π) (x : boundarySheet P) :
    boundarySheetInclusion P (g • x) = g • boundarySheetInclusion P x :=
  rfl

abbrev targetSheet : SubMulAction π U.space :=
  invariantPart U.isQuotientCoveringMap (A : Set Y)

abbrev targetSheetInclusion : C(targetSheet (A := A) (U := U), U.space) :=
  inclTop U.isQuotientCoveringMap (A : Set Y)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem targetSheetInclusion_smul (g : π) (x : targetSheet (A := A) (U := U)) :
    targetSheetInclusion (g • x) = g • targetSheetInclusion x :=
  rfl

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_cycle_functional (n : ℕ) {z : Chains ℤ U.space (2 * (n + 1) + 1)}
    (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ (n + 1) z)
    (f : ι → FramedTube U P.map (n + 1)) (hk : 2 ≤ n + 1) (hf : P.IsTubeSystem f)
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι (n + 1))
    (hcore : D.core = coreChain P f) (hparallel : D.parallel = parallelChain P f)
    (hdisc : D.disc = discTubeChain P f) (hcollar : D.collar = collarTubeChain P f)
    (h : (ι ⊕ ι → R) →ₗ[R] R) (hh : ∀ x ∈ tubeRelations P f, h x = 0) :
    ∃ (M₀ : (ι ⊕ ι → R) →ₗ[R] EquivariantChains π (coverExterior P f) (n + 1))
      (h' : chainCycles (coneBoundary (coverExteriorMap P f) (coverExteriorMap_smul P f))
        (n + 1 + 1) →ₗ[R] R),
      (∀ v, chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) (n + 1)
        (M₀ v) = boundaryCombination P f v) ∧
      (∀ x hx, h' ⟨coneBoundary (coverExteriorMap P f) (coverExteriorMap_smul P f)
        (n + 1 + 1) x, hx⟩ = 0) ∧
      ∀ v, ∃ hz, h' ⟨coneInl (n + 1) (M₀ v) - coneInr (n + 1) (fillingCombination P f D v),
        hz⟩ = h v := by
  classical
  let J := fun m => chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) m
  have hJinj : ∀ m, Injective (J m) := chainPush_exteriorInclusion_injective P f
  have hlift : ∀ v, ∃ m, J (n + 1) m = boundaryCombination P f v := fun v =>
    exists_chainPush_exteriorInclusion P f _ _ (boundaryCombination_mem P f hf v)
  choose M hM using hlift
  let M₀ : (ι ⊕ ι → R) →ₗ[R] EquivariantChains π (coverExterior P f) (n + 1) :=
    { toFun := M
      map_add' := fun v w => hJinj (n + 1) (by
        rw [map_add, hM, hM, hM, boundaryCombination_add])
      map_smul' := fun a v => hJinj (n + 1) (by
        rw [RingHom.id_apply, map_smul, hM, hM, boundaryCombination_smul]) }
  let Ψ : (ι ⊕ ι → R) →ₗ[R] EquivariantChains π U.space (n + 1 + 1) :=
    { toFun := fillingCombination P f D
      map_add' := fillingCombination_add P f D
      map_smul' := fillingCombination_smul P f D }
  have hJM : ∀ v, J (n + 1) (M₀ v) = boundaryCombination P f v := hM
  have hJd : ∀ (m : ℕ) (s : EquivariantChains π (coverExterior P f) (m + 1)),
      J m (chainBoundary m s) = chainBoundary m (J (m + 1) s) := fun m s =>
    Novikov.WallSurgery.Even.chainPush_boundary _ _ m s
  have hMN : ∀ v, chainPush (coverExteriorMap P f) (coverExteriorMap_smul P f) (n + 1) (M₀ v) =
      chainBoundary (n + 1) (Ψ v) := fun v => by
    refine (chainPush_exteriorMap P f (n + 1) (M₀ v)).trans ?_
    refine (congrArg _ (hJM v)).trans ?_
    exact (chainBoundary_fillingCombination P f hk D hcore hparallel hcollar v).symm
  have hdM : ∀ v, chainBoundary n (M₀ v) = 0 := fun v => by
    refine hJinj n ?_
    rw [hJd, hJM, chainBoundary_boundaryCombination n P f hk, map_zero]
  obtain ⟨h', h1, h2⟩ := exists_cone_cycle_functional (coverExteriorMap P f)
    (coverExteriorMap_smul P f) n M₀ Ψ hMN hdM h (fun u y hu huy => by
      obtain ⟨v, s, w, hs, hu', hy⟩ := exists_exterior_cycle n P f hk hf D hcore hparallel
        hdisc hcollar (J (n + 1) u) (chainPush_exteriorInclusion_mem P f _ u) y
        (by rw [← hJd, hu, map_zero]) (by rw [← chainPush_exteriorMap]; exact huy)
      obtain ⟨s₀, hs₀⟩ := exists_chainPush_exteriorInclusion P f _ s hs
      refine ⟨v, s₀, w, hJinj (n + 1) ?_, ?_⟩
      · rw [map_sub, hJM, hJd, show J (n + 1 + 1) s₀ = s from hs₀, hu']
      · have e : chainPush (coverExteriorMap P f) (coverExteriorMap_smul P f) (n + 1 + 1) s₀ =
            chainPush (Cover.map U P.map) (coverMap_smul P) (n + 1 + 1) s :=
          (chainPush_exteriorMap P f _ s₀).trans (congrArg _ hs₀)
        rw [e]
        exact hy) (fun v s hvs => by
      refine hh v ⟨J (n + 1 + 1) s, chainPush_exteriorInclusion_mem P f _ s, ?_⟩
      change boundaryCombination P f v = chainBoundary (n + 1) (J (n + 1 + 1) s)
      rw [← hJM, hvs, hJd])
  exact ⟨M₀, h', hJM, h1, h2⟩

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem exists_cone_extension (n : ℕ) {z : Chains ℤ U.space (2 * (n + 1) + 1)}
    (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ (n + 1) z)
    (f : ι → FramedTube U P.map (n + 1))
    (αB : C(boundarySheet P, coverExterior P f)) (hαB : ∀ (a : π) x, αB (a • x) = a • αB x)
    (hα : (coverExteriorInclusion P f).comp αB = boundarySheetInclusion P)
    (e : coneModule π (boundarySheet P) (targetSheet (A := A) (U := U)) (n + 1) →ₗ[R] R) :
    ∃ E : coneModule π (coverExterior P f) U.space (n + 1) →ₗ[R] R,
      ∀ x, E (coneMap αB hαB targetSheetInclusion targetSheetInclusion_smul (n + 1) x) = e x := by
  have hJα : ∀ (c : EquivariantChains π (boundarySheet P) n),
      chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) n
          (chainPush αB hαB n c) =
        chainPush (boundarySheetInclusion P) (boundarySheetInclusion_smul P) n c := fun c =>
    chainPush_chainPush αB hαB (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f)
      (boundarySheetInclusion P) (boundarySheetInclusion_smul P) hα n c
  obtain ⟨e1, he1⟩ := exists_equivariant_extension (Cover.isQuotientCoveringMap_base U P.map)
    ((manifoldModel (2 * (n + 1) + 1)).boundary P.manifold) n (e ∘ₗ coneInl n)
  obtain ⟨e2, he2⟩ := exists_equivariant_extension U.isQuotientCoveringMap (A : Set Y)
    (n + 1) (e ∘ₗ coneInr n)
  refine ⟨(e1 ∘ₗ chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) n) ∘ₗ
    coneFst n + e2 ∘ₗ coneSnd n, fun x => ?_⟩
  obtain ⟨x1, x2, rfl⟩ : ∃ x1 x2, x = coneInl n x1 + coneInr n x2 :=
    ⟨_, _, (coneInl_coneFst_add n x).symm⟩
  rw [map_add (coneMap αB hαB targetSheetInclusion targetSheetInclusion_smul (n + 1)),
    coneMap_coneInl, coneMap_coneInr, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, coneFst_coneInl_add, coneSnd_coneInl_add, map_add e]
  exact congrArg₂ (· + ·) ((congrArg e1 (hJα x1)).trans (he1 x1)) (he2 x2)

end

end Novikov.WallSurgery.Odd
