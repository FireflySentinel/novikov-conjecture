module

public import Novikov.WallSurgery.Odd.LagrangianOrthogonalCone
public import Novikov.WallSurgery.Odd.LagrangianOrthogonalSupport
public import Novikov.WallSurgery.Odd.LagrangianFormDuality
public import Novikov.WallSurgery.Odd.LagrangianCells
public import Novikov.WallSurgery.Odd.LagrangianTotal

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

theorem exists_equivariant_extension {π : Type} [CommGroup π] {E M : Type u} [TopologicalSpace E]
    [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {base : C(E, M)}
    (hbase : IsQuotientCoveringMap base π) (S : Set M) (q : ℕ)
    (e : EquivariantChains π (invariantPart hbase S) q →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π) :
    ∃ e' : EquivariantChains π E q →ₗ[MonoidAlgebra ℤ π] MonoidAlgebra ℤ π,
      ∀ c, e' (chainPush (inclTop hbase S) (fun _ _ => rfl) q c) = e c :=
  ⟨equivariantCochainMap (extendCochain hbase S (underlyingCochain e))
    (extendCochain_equivariant hbase S
      (Novikov.WallSurgery.Even.underlyingCochain_equivariant e)),
    fun c => extendCochain_push hbase S (underlyingCochain e) c⟩

theorem chainPush_id {π : Type} [CommGroup π] {E : Type u} [TopologicalSpace E] [MulAction π E]
    [ContinuousConstSMul π E] (n : ℕ) (c : EquivariantChains π E n) :
    chainPush (ContinuousMap.id E) (fun (_ : π) _ => rfl) n c = c := by
  let c' : Chains ℤ E n := c
  change push ℤ (ContinuousMap.id E) n c' = c'
  rw [push_id]

theorem chainPush_chainPush {π : Type} [CommGroup π] {E₁ E₂ E₃ : Type u} [TopologicalSpace E₁]
    [MulAction π E₁] [ContinuousConstSMul π E₁] [TopologicalSpace E₂] [MulAction π E₂]
    [ContinuousConstSMul π E₂] [TopologicalSpace E₃] [MulAction π E₃] [ContinuousConstSMul π E₃]
    (α : C(E₁, E₂)) (hα : ∀ (g : π) x, α (g • x) = g • α x) (β : C(E₂, E₃))
    (hβ : ∀ (g : π) x, β (g • x) = g • β x) (γ : C(E₁, E₃))
    (hγ : ∀ (g : π) x, γ (g • x) = g • γ x) (h : β.comp α = γ) (n : ℕ)
    (c : EquivariantChains π E₁ n) :
    chainPush β hβ n (chainPush α hα n c) = chainPush γ hγ n c := by
  let c' : Chains ℤ E₁ n := c
  change push ℤ β n (push ℤ α n c') = push ℤ γ n c'
  rw [push_comp, h]

theorem chainSurjective_zero_of_nonempty {X F : Type u} [TopologicalSpace X] [TopologicalSpace F]
    [PathConnectedSpace F] (g : C(X, F)) (x : X) : ChainSurjective g 0 := by
  intro y _
  let c : Chains ℤ F 0 := y
  refine ⟨Chains.augment ℤ c • Endpoints.pointChain ℤ x, trivial,
    Endpoints.pathLift ℤ (g x) c, ?_⟩
  change c = push ℤ g 0 (Chains.augment ℤ c • Endpoints.pointChain ℤ x) +
    boundary ℤ 0 (Endpoints.pathLift ℤ (g x) c)
  rw [map_smul, push_generator, Endpoints.boundary_pathLift]
  change c = Chains.augment ℤ c • Endpoints.pointChain ℤ (g x) +
    (c - Chains.augment ℤ c • Endpoints.pointChain ℤ (g x))
  rw [add_sub_cancel]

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

abbrev coverExterior : SubMulAction π (Cover U P.map) :=
  invariantPart (Cover.isQuotientCoveringMap_base U P.map) (removedTubes P f)ᶜ

abbrev coverExteriorInclusion : C(coverExterior P f, Cover U P.map) :=
  inclTop (Cover.isQuotientCoveringMap_base U P.map) (removedTubes P f)ᶜ

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem coverExteriorInclusion_smul (g : π) (x : coverExterior P f) :
    coverExteriorInclusion P f (g • x) = g • coverExteriorInclusion P f x :=
  rfl

def coverExteriorMap : C(coverExterior P f, U.space) :=
  (Cover.map U P.map).comp (coverExteriorInclusion P f)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem coverExteriorMap_smul (g : π) (x : coverExterior P f) :
    coverExteriorMap P f (g • x) = g • coverExteriorMap P f x :=
  rfl

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem boundaryCover_subset_exteriorCover (hf : P.IsTubeSystem f) :
    boundaryCover P ⊆ exteriorCover P f := by
  intro x hx h
  obtain ⟨i, p, -, e⟩ := mem_iUnion.1 h
  have hi := (hf.framed i).isInteriorPoint p
  have hx' : x.1.1 ∈ (manifoldModel (2 * k + 1)).boundary P.manifold := hx
  rw [← e] at hx'
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx' hi

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem chainPush_exteriorMap (n : ℕ) (c : EquivariantChains π (coverExterior P f) n) :
    chainPush (coverExteriorMap P f) (coverExteriorMap_smul P f) n c =
      chainPush (Cover.map U P.map) (coverMap_smul P) n
        (chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) n c) :=
  (chainPush_chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f)
    (Cover.map U P.map) (coverMap_smul P) (coverExteriorMap P f) (coverExteriorMap_smul P f) rfl n
    c).symm

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem chainPush_exteriorInclusion_injective (n : ℕ) :
    Injective (chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) n) :=
  injective_push ℤ (coverExteriorInclusion P f) Subtype.val_injective n

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem chainPush_exteriorInclusion_mem (n : ℕ)
    (c : EquivariantChains π (coverExterior P f) n) :
    chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) n c ∈ exteriorChains P f n :=
  push_supportedIn ℤ (coverExteriorInclusion P f) (A := univ) (fun x _ => x.2) n
    (mem_supportedIn_univ c)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem exists_chainPush_exteriorInclusion (n : ℕ)
    (c : EquivariantChains π (Cover U P.map) n) (hc : c ∈ exteriorChains P f n) :
    ∃ c₀ : EquivariantChains π (coverExterior P f) n,
      chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) n c₀ = c :=
  exists_push_incl (Cover.isQuotientCoveringMap_base U P.map) (removedTubes P f)ᶜ hc

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem chainCycles_exteriorCone_le_range [Finite ι] (hk : 2 ≤ k) (hf : P.IsTubeSystem f)
    (hP : IsConnectedMap k P.map)
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k) (j : ℕ) (hj : j < k + 1) :
    chainCycles (coneBoundary (coverExteriorMap P f) (coverExteriorMap_smul P f)) j ≤
      LinearMap.range (coneBoundary (coverExteriorMap P f) (coverExteriorMap_smul P f) j) := by
  cases j with
  | zero =>
    intro v _
    obtain ⟨x₀, hx₀⟩ := nonempty_exteriorCover P f hf hP
    obtain ⟨x, -, b, hb⟩ := chainSurjective_zero_of_nonempty (coverExteriorMap P f) ⟨x₀, hx₀⟩
      ((toEquivariant π U.space 0).symm v) trivial
    exact ⟨(toEquivariant π (coverExterior P f) 0 x, toEquivariant π U.space 1 b), hb.symm⟩
  | succ i =>
    intro v hv
    change coneBoundary (coverExteriorMap P f) (coverExteriorMap_smul P f) i v = 0 at hv
    let J := coneMap (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f)
      (ContinuousMap.id U.space) (fun _ _ => rfl)
    have hsq : (ContinuousMap.id U.space).comp (coverExteriorMap P f) =
        (Cover.map U P.map).comp (coverExteriorInclusion P f) := rfl
    have hJ := coneMap_coneBoundary (coverExteriorMap P f) (coverExteriorMap_smul P f)
      (Cover.map U P.map) (coverMap_smul P) (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f)
      (ContinuousMap.id U.space) (fun _ _ => rfl) hsq
    have hfull : J (i + 1) v ∈ chainCycles (coneBoundary (Cover.map U P.map) (coverMap_smul P))
        (i + 1) := by
      change coneBoundary (Cover.map U P.map) (coverMap_smul P) i (J (i + 1) v) = 0
      rw [← hJ, hv, map_zero]
    obtain ⟨w, hw⟩ := Novikov.WallSurgery.Even.chainCycles_le_range_of_degree (Cover.map U P.map)
      (coverMap_smul P) (i + 1) D.surjective
      (fun n hn => D.injective n (by omega) (by omega)) hfull
    obtain ⟨s, r⟩ := w
    obtain ⟨x, y⟩ := v
    have h1 : -(chainBoundary i s) =
        chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) i x := congrArg Prod.fst hw
    have hs : chainBoundary i s ∈ exteriorChains P f i := by
      rw [show chainBoundary i s =
        -(chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) i x) by rw [← h1, neg_neg]]
      exact neg_mem (chainPush_exteriorInclusion_mem P f i x)
    obtain ⟨t, ht⟩ := exteriorChains_relative_zero P f hk hf i (by omega) s hs
    obtain ⟨s₀, hs₀⟩ := exists_chainPush_exteriorInclusion P f (i + 1) _ ht
    refine ⟨(s₀, r + chainPush (Cover.map U P.map) (coverMap_smul P) (i + 1 + 1) t), ?_⟩
    have hinj : Injective (J (i + 1)) :=
      Injective.prodMap (chainPush_exteriorInclusion_injective P f i)
        (injective_push ℤ (ContinuousMap.id U.space) injective_id (i + 1))
    have e : J (i + 1 + 1) (s₀, r + chainPush (Cover.map U P.map) (coverMap_smul P) (i + 1 + 1) t) =
        (show coneModule π (Cover U P.map) U.space (i + 1 + 1) from (s, r)) +
          coneBoundary (Cover.map U P.map) (coverMap_smul P) (i + 1 + 1)
            (show coneModule π (Cover U P.map) U.space (i + 1 + 1 + 1) from (t, 0)) := by
      refine Prod.ext ?_ ?_
      · change chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) (i + 1) s₀ =
          s + -(chainBoundary (i + 1) t)
        rw [hs₀, sub_eq_add_neg]
      · change chainPush (ContinuousMap.id U.space) (fun _ _ => rfl) (i + 1 + 1)
            (r + chainPush (Cover.map U P.map) (coverMap_smul P) (i + 1 + 1) t) =
          r + (chainPush (Cover.map U P.map) (coverMap_smul P) (i + 1 + 1) t +
            chainBoundary (i + 1 + 1) 0)
        rw [chainPush_id, map_zero, add_zero]
    refine hinj ?_
    refine (hJ (i + 1) _).trans ?_
    refine (congrArg _ e).trans ?_
    refine (map_add _ _ _).trans ?_
    exact (congrArg₂ (· + ·) hw (LinearMap.congr_fun
      (Novikov.WallSurgery.Even.coneBoundary_boundary (Cover.map U P.map)
        (coverMap_smul P) (i + 1)) _)).trans (add_zero _)

def boundaryCombination (v : ι ⊕ ι → R) : EquivariantChains π (Cover U P.map) k :=
  (∑ i, v (.inl i) • meridianChain P f i) + ∑ i, v (.inr i) • parallelChain P f i

def fillingCombination
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k)
    (v : ι ⊕ ι → R) : EquivariantChains π U.space (k + 1) :=
  (∑ i, v (.inl i) • chainPush (Cover.map U P.map) (coverMap_smul P) (k + 1)
      (discTubeChain P f i)) +
    ∑ i, v (.inr i) • (D.filling i +
      chainPush (Cover.map U P.map) (coverMap_smul P) (k + 1) (collarTubeChain P f i))

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem boundaryCombination_add (v w : ι ⊕ ι → R) :
    boundaryCombination P f (v + w) =
      boundaryCombination P f v + boundaryCombination P f w := by
  simp only [boundaryCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem boundaryCombination_smul (a : R) (v : ι ⊕ ι → R) :
    boundaryCombination P f (a • v) = a • boundaryCombination P f v := by
  simp only [boundaryCombination, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
    Finset.smul_sum]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem fillingCombination_add
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k) (v w : ι ⊕ ι → R) :
    fillingCombination P f D (v + w) =
      fillingCombination P f D v + fillingCombination P f D w := by
  simp only [fillingCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem fillingCombination_smul
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k) (a : R) (v : ι ⊕ ι → R) :
    fillingCombination P f D (a • v) = a • fillingCombination P f D v := by
  simp only [fillingCombination, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
    Finset.smul_sum]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem boundaryCombination_mem (hf : P.IsTubeSystem f) (v : ι ⊕ ι → R) :
    boundaryCombination P f v ∈ exteriorChains P f k :=
  add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (meridianChain_mem P f hf i))
    (sum_mem fun i _ => Submodule.smul_mem _ _ (parallelChain_mem P f hf i))

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem chainBoundary_fillingCombination (hk : 2 ≤ k)
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k)
    (hcore : D.core = coreChain P f) (hparallel : D.parallel = parallelChain P f)
    (hcollar : D.collar = collarTubeChain P f) (v : ι ⊕ ι → R) :
    chainBoundary k (fillingCombination P f D v) =
      chainPush (Cover.map U P.map) (coverMap_smul P) k (boundaryCombination P f v) := by
  have h1 : ∀ i, chainBoundary k (chainPush (Cover.map U P.map) (coverMap_smul P) (k + 1)
      (discTubeChain P f i)) =
      chainPush (Cover.map U P.map) (coverMap_smul P) k (meridianChain P f i) := fun i => by
    rw [← chainBoundary_discTubeChain P f hk i]
    exact (Novikov.WallSurgery.Even.chainPush_boundary _ _ k _).symm
  have h2 : ∀ i, chainBoundary k (D.filling i +
      chainPush (Cover.map U P.map) (coverMap_smul P) (k + 1) (collarTubeChain P f i)) =
      chainPush (Cover.map U P.map) (coverMap_smul P) k (parallelChain P f i) := fun i => by
    have h3 := D.boundary_collar i
    rw [hcollar, hparallel, hcore] at h3
    have h4 := D.boundary_filling i
    rw [hcore] at h4
    have h5 : chainBoundary k (chainPush (Cover.map U P.map) (coverMap_smul P) (k + 1)
        (collarTubeChain P f i)) = chainPush (Cover.map U P.map) (coverMap_smul P) k
          (chainBoundary k (collarTubeChain P f i)) :=
      (Novikov.WallSurgery.Even.chainPush_boundary _ _ k _).symm
    rw [map_add, h4, h5, h3, ← map_add, add_sub_cancel]
  simp only [fillingCombination, boundaryCombination, map_add, map_sum, map_smul, h1, h2]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem chainBoundary_boundaryCombination (n : ℕ) {z : Chains ℤ U.space (2 * (n + 1) + 1)}
    (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ (n + 1) z)
    (f : ι → FramedTube U P.map (n + 1)) (hk : 2 ≤ n + 1) (v : ι ⊕ ι → R) :
    chainBoundary n (boundaryCombination P f v) = 0 := by
  have h1 : ∀ i, chainBoundary n (meridianChain P f i) = 0 := fun i => by
    rw [← chainBoundary_discTubeChain P f hk i, Novikov.WallSurgery.Even.chainBoundary_boundary]
  have h2 : ∀ i, chainBoundary n (parallelChain P f i) = 0 := fun i => by
    have h3 : chainBoundary n (coreChain P f i) = 0 :=
      (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).1 (core_chain_cycle P f i)
    rw [show parallelChain P f i = chainBoundary (n + 1) (collarTubeChain P f i) +
      coreChain P f i by rw [chainBoundary_collarTubeChain P f, sub_add_cancel], map_add,
      Novikov.WallSurgery.Even.chainBoundary_boundary, h3, add_zero]
  simp only [boundaryCombination, map_add, map_sum, map_smul, h1, h2, smul_zero,
    Finset.sum_const_zero, add_zero]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_exterior_cycle (n : ℕ) {z : Chains ℤ U.space (2 * (n + 1) + 1)}
    (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ (n + 1) z)
    (f : ι → FramedTube U P.map (n + 1)) (hk : 2 ≤ n + 1) (hf : P.IsTubeSystem f)
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι (n + 1))
    (hcore : D.core = coreChain P f) (hparallel : D.parallel = parallelChain P f)
    (hdisc : D.disc = discTubeChain P f) (hcollar : D.collar = collarTubeChain P f)
    (u : EquivariantChains π (Cover U P.map) (n + 1)) (hu : u ∈ exteriorChains P f (n + 1))
    (y : EquivariantChains π U.space (n + 1 + 1)) (hun : chainBoundary n u = 0)
    (huy : chainPush (Cover.map U P.map) (coverMap_smul P) (n + 1) u +
      chainBoundary (n + 1) y = 0) :
    ∃ (v : ι ⊕ ι → R) (s : EquivariantChains π (Cover U P.map) (n + 1 + 1))
      (w : EquivariantChains π U.space (n + 1 + 1 + 1)),
      s ∈ exteriorChains P f (n + 1 + 1) ∧
      u = boundaryCombination P f v - chainBoundary (n + 1) s ∧
      y = -(fillingCombination P f D v) +
        chainPush (Cover.map U P.map) (coverMap_smul P) (n + 1 + 1) s +
        chainBoundary (n + 1 + 1) w := by
  have hfull : (show coneModule π (Cover U P.map) U.space (n + 1 + 1) from (u, y)) ∈
      chainCycles (coneBoundary (Cover.map U P.map) (coverMap_smul P)) (n + 1 + 1) := by
    change coneBoundary (Cover.map U P.map) (coverMap_smul P) (n + 1) _ = 0
    refine Prod.ext ?_ huy
    change -(chainBoundary n u) = 0
    rw [hun, neg_zero]
  obtain ⟨α, w, hw⟩ := D.generated _ hfull
  obtain ⟨s, r⟩ := w
  have hsum : (∑ i, α i • (show coneModule π (Cover U P.map) U.space (n + 1 + 1) from
      (D.core i, -(D.filling i)))) =
      (show coneModule π (Cover U P.map) U.space (n + 1 + 1) from
        (∑ i, α i • coreChain P f i, -(∑ i, α i • D.filling i))) := by
    rw [hcore]
    change (∑ i, α i • ((coreChain P f i, -(D.filling i)) :
        EquivariantChains π (Cover U P.map) (n + 1) ×
          EquivariantChains π U.space (n + 1 + 1))) =
      (∑ i, α i • coreChain P f i, -(∑ i, α i • D.filling i))
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
      simp only [Prod.smul_snd, smul_neg, Finset.sum_neg_distrib]
  rw [hsum] at hw
  have h1 : -(chainBoundary (n + 1) s) = u - ∑ i, α i • coreChain P f i :=
    congrArg Prod.fst hw
  have h2 : chainPush (Cover.map U P.map) (coverMap_smul P) (n + 1 + 1) s +
      chainBoundary (n + 1 + 1) r = y - -(∑ i, α i • D.filling i) := congrArg Prod.snd hw
  rw [sub_neg_eq_add] at h2
  have hcol : ∀ i, chainBoundary (n + 1) (collarTubeChain P f i) =
      parallelChain P f i - coreChain P f i := fun i => by
    have h3 := D.boundary_collar i
    rwa [hcollar, hparallel, hcore] at h3
  have hmer : ∀ i, chainBoundary (n + 1) (discTubeChain P f i) = meridianChain P f i :=
    fun i => chainBoundary_discTubeChain P f hk i
  let s' := s + ∑ i, α i • collarTubeChain P f i
  have h3 : chainBoundary (n + 1) s' = (∑ i, α i • parallelChain P f i) - u := by
    have e1 : chainBoundary (n + 1) s = (∑ i, α i • coreChain P f i) - u := by
      rw [← neg_sub, ← h1, neg_neg]
    simp only [s', map_add, map_sum, map_smul, hcol, smul_sub, Finset.sum_sub_distrib, e1]
    abel
  have hs' : chainBoundary (n + 1) s' ∈ exteriorChains P f (n + 1) := by
    rw [h3]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (parallelChain_mem P f hf i)) hu
  obtain ⟨β, w', hw'⟩ := D.relative s' hs'
  rw [hdisc] at hw'
  set s₀ := s' - (∑ i, β i • discTubeChain P f i) - chainBoundary (n + 1 + 1) w' with hs₀
  have hs'' : s' = s₀ + (∑ i, β i • discTubeChain P f i) + chainBoundary (n + 1 + 1) w' := by
    rw [hs₀]
    abel
  let v : ι ⊕ ι → R := Sum.elim (fun i => -(β i)) α
  have hMv : boundaryCombination P f v =
      -(∑ i, β i • meridianChain P f i) + ∑ i, α i • parallelChain P f i := by
    simp only [boundaryCombination, v, Sum.elim_inl, Sum.elim_inr, neg_smul,
      Finset.sum_neg_distrib]
  have hΨv : fillingCombination P f D v =
      -(∑ i, β i • chainPush (Cover.map U P.map) (coverMap_smul P) (n + 1 + 1)
        (discTubeChain P f i)) +
      ∑ i, α i • (D.filling i +
        chainPush (Cover.map U P.map) (coverMap_smul P) (n + 1 + 1) (collarTubeChain P f i)) := by
    simp only [fillingCombination, v, Sum.elim_inl, Sum.elim_inr, neg_smul,
      Finset.sum_neg_distrib]
  refine ⟨v, s₀, r + chainPush (Cover.map U P.map) (coverMap_smul P) (n + 1 + 1 + 1) w', hw',
    ?_, ?_⟩
  · have e2 : u = (∑ i, α i • parallelChain P f i) - chainBoundary (n + 1) s' := by
      rw [h3, sub_sub_cancel]
    have e3 : chainBoundary (n + 1) s' =
        chainBoundary (n + 1) s₀ + ∑ i, β i • meridianChain P f i := by
      rw [hs'']
      simp only [map_add, map_sum, map_smul, hmer,
        Novikov.WallSurgery.Even.chainBoundary_boundary, add_zero]
    refine e2.trans ?_
    rw [e3, hMv]
    abel
  · let G := fun m => chainPush (Cover.map U P.map) (coverMap_smul P) m
    change y = -(fillingCombination P f D v) + G (n + 1 + 1) s₀ +
      chainBoundary (n + 1 + 1) (r + G (n + 1 + 1 + 1) w')
    have e2 : chainBoundary (n + 1 + 1) (G (n + 1 + 1 + 1) w') =
        G (n + 1 + 1) (chainBoundary (n + 1 + 1) w') :=
      (Novikov.WallSurgery.Even.chainPush_boundary _ _ (n + 1 + 1) w').symm
    have e4 : G (n + 1 + 1) s' =
        G (n + 1 + 1) s + ∑ i, α i • G (n + 1 + 1) (collarTubeChain P f i) := by
      simp only [s', G, map_add, map_sum, map_smul]
    have e5 : G (n + 1 + 1) s' = G (n + 1 + 1) s₀ +
        (∑ i, β i • G (n + 1 + 1) (discTubeChain P f i)) +
        G (n + 1 + 1) (chainBoundary (n + 1 + 1) w') := by
      conv_lhs => rw [hs'']
      simp only [G, map_add, map_sum, map_smul]
    have e3 : y = G (n + 1 + 1) s' + chainBoundary (n + 1 + 1) r - ∑ i, α i • D.filling i -
        ∑ i, α i • G (n + 1 + 1) (collarTubeChain P f i) := by
      rw [e4, show G (n + 1 + 1) s + ∑ i, α i • G (n + 1 + 1) (collarTubeChain P f i) +
        chainBoundary (n + 1 + 1) r = (G (n + 1 + 1) s + chainBoundary (n + 1 + 1) r) +
          ∑ i, α i • G (n + 1 + 1) (collarTubeChain P f i) by abel, h2]
      abel
    rw [map_add, e2, e3, e5, hΨv]
    simp only [G, smul_add, Finset.sum_add_distrib]
    abel

end

end Novikov.WallSurgery.Odd
