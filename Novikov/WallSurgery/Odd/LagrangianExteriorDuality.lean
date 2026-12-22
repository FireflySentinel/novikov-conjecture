module

public import Novikov.WallSurgery.Odd.LagrangianExteriorTubes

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
  ChainInjective coneModule coneBoundary chainCycles chainBoundary_boundary underlyingCochain
  underlyingCochain_equivariant equivariantCochainMap deckAction rightActionHom inversion
  inversion_single cocyclePullback cohomologyPullback cohomologyPullback_class
  homologyMap_cap_relative homologyMap_cap_absolute twistedCap twistedCap_one intCast_int
  comp_push_boundary push_translate_comm)
open Novikov.SmoothCobordism (HandleSphere)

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

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "Λ" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exteriorChains_injective_off (hk : 2 ≤ k)
    (hX : IsPoincarePair (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) (hf : P.IsTubeSystem f)
    (hs : surgeryKernel (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U P.map k =
      Submodule.span (OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))ᵐᵒᵖ
        (range (coreClass f)))
    (u : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (k + 1))
    (hu : u ∈ exteriorChains P f (k + 1)) (huc : chainBoundary k u = 0)
    (y : EquivariantChains (Multiplicative (Fin d → ℤ)) U.space (k + 1 + 1))
    (hy : chainPush (Cover.map U P.map) (coverMap_smul P) (k + 1) u = chainBoundary (k + 1) y) :
    ∃ v ∈ exteriorChains P f (k + 1 + 1), u = chainBoundary (k + 1) v := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hbase := Cover.isQuotientCoveringMap_base U P.map
  have hfree : ∀ (g : Multiplicative (Fin d → ℤ)) (x : Cover U P.map), g • x = x → g = 1 :=
    fun g x h => U.eq_one_of_smul_eq g x.1.2 (congrArg (fun y : Cover U P.map => y.1.2) h)
  have hK : ∀ q, PairIso ℤ (Cover.base U P.map ⁻¹' (tubeExterior (tubeInBase P f) ∩
        ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold ∪
          tubeRegion (tubeInBase P f) (closedBall 0 1))))
      (Cover.base U P.map ⁻¹' tubeExterior (tubeInBase P f)) (thickCover P f) univ q :=
    fun q => pairIso_tubes P f hf (Cover.base U P.map) hbase.isCoveringMap q
  obtain ⟨z₀, hz₀, a, ha⟩ := exists_exterior_fundamentalChain P f hk hf
  have hcol := isCollaredManifold_exteriorBoundary (tubeInBase P f)
    (isCollaredManifold_manifoldBoundary P) (isOpenEmbedding_tubeInBase P f hf) hf.disjoint
    (disjoint_tubeInBase_boundary P f hf)
  have : CompactSpace (tubeExterior (tubeInBase P f)) := isCompact_iff_compactSpace.1
    (isOpen_tubeRegion _ (isOpenEmbedding_tubeInBase P f hf) isOpen_ball).isClosed_compl.isCompact
  have hf₀ := restrictCover_covering hbase (tubeExterior (tubeInBase P f))
  obtain ⟨z₁, hz₁⟩ := push_surjective (R := ℤ) hf₀ (2 * (m + 2) + 1) z₀
  obtain ⟨D₀, hD₀⟩ := exists_groupRingDuality_relative ℤ hcol hz₀ _ hf₀ z₁ hz₁ (m + 2 + 1)
    (m + 2) (by omega)
  set u' : Chains ℤ (Cover U P.map) (m + 2 + 1) :=
    (toEquivariant (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2 + 1)).symm u with hu'
  have huc' : boundary ℤ (m + 2) u' = 0 := huc
  obtain ⟨u₀, hu₀⟩ := exists_push_incl hbase (tubeExterior (tubeInBase P f))
    (show u' ∈ supportedIn ℤ (Cover.base U P.map ⁻¹' tubeExterior (tubeInBase P f)) (m + 2 + 1)
      from hu)
  have hu₀c : u₀ ∈ (singularComplex ℤ (invariantPart hbase
      (tubeExterior (tubeInBase P f)))).cycles (m + 2 + 1) := by
    refine mem_cycles_of_push (f := inclTop hbase (tubeExterior (tubeInBase P f)))
      Subtype.val_injective ?_
    rw [hu₀]
    exact (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 huc'
  obtain ⟨v₀, hv₀⟩ := D₀.surjective ((singularComplex ℤ _).cycleClass u₀ hu₀c)
  obtain ⟨α₀, rfl⟩ := Submodule.Quotient.mk_surjective _ v₀
  obtain ⟨hc₀, e₀⟩ := hD₀ α₀
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Chains ℤ (invariantPart hbase (tubeExterior (tubeInBase P f)))
      (m + 2 + 1 + 1), boundary ℤ (m + 2 + 1) b₀ =
        groupCapAt ℤ (Multiplicative (Fin d → ℤ)) (m + 2 + 1) (m + 2) (2 * (m + 2) + 1)
          (by omega) α₀.1 z₁ - u₀ := by
    have h := e₀.symm.trans hv₀
    obtain ⟨b, hb⟩ := ((singularComplex ℤ _).cycleClass_eq_iff hc₀ hu₀c).1 h
    refine ⟨b, hb.trans ?_⟩
    rw [intCast_int]
    rfl
  obtain ⟨α, hαe, hαc, hαK, hαι⟩ := exists_cocycle_extension hbase
    (W := tubeExterior (tubeInBase P f)) hK (m + 2) α₀.2.1.1 α₀.2.2 (fun c hc => by
      refine α₀.2.1.2 c ?_
      have h := supportedIn_preimage ℤ (inclTop hbase (tubeExterior (tubeInBase P f)))
        IsEmbedding.subtypeVal _ hc
      rw [exteriorBoundary_eq]
      exact h)
  have hcap := groupCap_exterior P f (hbase := hbase) z₀ z₁ hz₁ a (m + 2 + 1) (m + 2) (by omega)
    hαe hαc
  rw [hαι, baseCap_eq_zero hbase _ hαK ha, add_zero] at hcap
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Chains ℤ (Cover U P.map) (m + 2 + 1 + 1),
      groupCapAt ℤ (Multiplicative (Fin d → ℤ)) (m + 2 + 1) (m + 2) (2 * (m + 2) + 1) (by omega) α
        P.degreeOne.chain = u' + boundary ℤ (m + 2 + 1) c₁ := by
    refine ⟨push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2 + 1 + 1) b₀ +
      baseCap hbase (m + 2 + 1 + 1) (m + 2) (2 * (m + 2) + 1 + 1) (by omega) α a, ?_⟩
    have e : groupCapAt ℤ (Multiplicative (Fin d → ℤ)) (m + 2 + 1) (m + 2) (2 * (m + 2) + 1)
        (by omega) α₀.1 z₁ = u₀ + boundary ℤ (m + 2 + 1) b₀ := by
      rw [hb₀]
      abel
    rw [hcap, e, map_add, hu₀, map_add, push_boundary]
    exact add_assoc _ _ _
  have hαB : ∀ c ∈ supportedIn ℤ (boundaryCover P) (m + 2), α c = 0 := fun c hc =>
    hαK c (supportedComplex_mono (preimage_mono subset_union_left) _ hc)
  have htotal := total_kernel_vanishing P hk hX hP
  have hαk : ∀ c ∈ (singularComplex ℤ (Cover U P.map)).cycles (m + 2),
      ∀ b : Chains ℤ U.space (m + 2 + 1),
        push ℤ (Cover.map U P.map) (m + 2) c = boundary ℤ (m + 2) b → α c = 0 := by
    intro c hc b hb
    obtain ⟨x, ⟨a', rfl⟩, y', hy', rfl⟩ :=
      Submodule.mem_sup.1 (mem_boundaries_sup_thickCover P f hs c hc b hb)
    rw [map_add, show α (boundary ℤ (m + 2) a') = 0 from LinearMap.congr_fun hαc a', hαK y' hy',
      add_zero]
  obtain ⟨γ, hγe, hγc, hγB, β, hβe, hβB, hdec⟩ := exists_pullback_decomposition
    (Cover.map U P.map) (coverMap_smul P) hbase U.isQuotientCoveringMap (mapsTo_boundaryCover P)
    (quasiIso_boundaryCover P) hfree U.eq_one_of_smul_eq m htotal.1
    (fun n hn => htotal.2.1 n (by omega) (by omega)) hαe hαB hαk
  obtain ⟨D, hD⟩ := (isCapDuality_total P hk).relative (m + 2 + 1) (m + 2) (by omega)
  obtain ⟨D', hD'⟩ := hX.toIsDualityPair.isCapDuality.relative (m + 2 + 1) (m + 2) (by omega)
  let ψγ : equivariantCocycles ℤ (Multiplicative (Fin d → ℤ)) (U.proj ⁻¹' (A : Set Y)) (m + 2) :=
    ⟨γ, ⟨hγe, hγB⟩, hγc⟩
  let ψα : equivariantCocycles ℤ (Multiplicative (Fin d → ℤ)) (boundaryCover P) (m + 2) :=
    ⟨α, ⟨hαe, hαB⟩, hαc⟩
  have hcl : equivariantClass ℤ (Multiplicative (Fin d → ℤ)) ψα =
      equivariantClass ℤ (Multiplicative (Fin d → ℤ))
        (cocyclePullback (Cover.map U P.map) (coverMap_smul P) (mapsTo_boundaryCover P) (m + 2)
          ψγ) := by
    refine (Submodule.Quotient.eq _).2 ?_
    change α - γ ∘ₗ push ℤ (Cover.map U P.map) (m + 2) ∈
      equivariantCoboundaries ℤ (Multiplicative (Fin d → ℤ)) (boundaryCover P) (m + 2)
    refine ⟨β, ⟨hβe, hβB⟩, ?_⟩
    change β ∘ₗ boundary ℤ (m + 1) = α - γ ∘ₗ push ℤ (Cover.map U P.map) (m + 2)
    rw [hdec, add_sub_cancel_left]
  obtain ⟨hc, e⟩ := hD (cocyclePullback (Cover.map U P.map) (coverMap_smul P)
    (mapsTo_boundaryCover P) (m + 2) ψγ)
  obtain ⟨hc', e'⟩ := hD' ψγ
  obtain ⟨hcα, eα⟩ := hD ψα
  have hnat := homologyMap_cap_relative (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) (Cover.map U P.map)
    (coverMap_smul P) (mapsTo_boundaryCover P) P.degreeOne.push_chain (m + 2 + 1) (m + 2)
    (by omega) ψγ hc hc'
  have h1 : (singularComplex ℤ (Cover U P.map)).cycleClass _ hc =
      (singularComplex ℤ (Cover U P.map)).cycleClass _ hcα := by
    rw [← e, ← hcl, eα]
  have ht : twistedCap (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) (m + 2 + 1) (m + 2)
      (2 * (m + 2) + 1) (by omega) ψα.1 P.degreeOne.chain = u' + boundary ℤ (m + 2 + 1) c₁ := by
    rw [twistedCap_one]
    exact hc₁
  have h2 : (inducedMap ℤ (Cover.map U P.map)).homologyMap (m + 2 + 1)
      ((singularComplex ℤ (Cover U P.map)).cycleClass _ hcα) = 0 := by
    refine (ChainMap.homologyMap_cycleClass _ hcα).trans ?_
    refine ((singularComplex ℤ U.space).cycleClass_eq_zero_iff _).2
      ⟨(toEquivariant (Multiplicative (Fin d → ℤ)) U.space (m + 2 + 1 + 1)).symm y +
        push ℤ (Cover.map U P.map) (m + 2 + 1 + 1) c₁, ?_⟩
    change boundary ℤ (m + 2 + 1) (_ + push ℤ (Cover.map U P.map) (m + 2 + 1 + 1) c₁) =
      push ℤ (Cover.map U P.map) (m + 2 + 1) _
    rw [ht, map_add, map_add, push_boundary]
    exact congrArg₂ (· + ·) hy.symm rfl
  have h3 : equivariantClass ℤ (Multiplicative (Fin d → ℤ)) ψγ = 0 := by
    refine D'.injective ?_
    rw [map_zero, e', ← hnat, h1, h2]
  have h4 : equivariantClass ℤ (Multiplicative (Fin d → ℤ)) ψα = 0 := by
    rw [hcl, ← cohomologyPullback_class, h3, map_zero]
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Chains ℤ (Cover U P.map) (m + 2 + 1 + 1),
      boundary ℤ (m + 2 + 1) c₂ = u' + boundary ℤ (m + 2 + 1) c₁ := by
    have h5 : (singularComplex ℤ (Cover U P.map)).cycleClass _ hcα = 0 := by
      rw [← eα, h4, map_zero]
    obtain ⟨c₂, hc₂⟩ := ((singularComplex ℤ (Cover U P.map)).cycleClass_eq_zero_iff hcα).1 h5
    exact ⟨c₂, hc₂.trans ht⟩
  set c : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2 + 1 + 1) :=
    toEquivariant (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2 + 1 + 1) (c₂ - c₁) with hc_def
  have hcu : chainBoundary (m + 2 + 1) c = u := by
    change boundary ℤ (m + 2 + 1) (c₂ - c₁) = u'
    rw [map_sub, hc₂, add_sub_cancel_right]
  obtain ⟨v, hv⟩ := exists_exterior_homologous P f hk hf (m + 2 + 1) (by omega) (by omega) c
    (hcu ▸ hu)
  refine ⟨c - chainBoundary (m + 2 + 1 + 1) v, hv, ?_⟩
  rw [map_sub, chainBoundary_boundary, sub_zero, hcu]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exteriorChains_surjective_off (hk : 2 ≤ k)
    (hX : IsPoincarePair (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) (hf : P.IsTubeSystem f)
    (hs : surgeryKernel (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U P.map k =
      Submodule.span (OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))ᵐᵒᵖ
        (range (coreClass f)))
    (y : EquivariantChains (Multiplicative (Fin d → ℤ)) U.space (k + 1))
    (hy : chainBoundary k y = 0) :
    ∃ u ∈ exteriorChains P f (k + 1), chainBoundary k u = 0 ∧
      ∃ b : EquivariantChains (Multiplicative (Fin d → ℤ)) U.space (k + 1 + 1),
        y = chainPush (Cover.map U P.map) (coverMap_smul P) (k + 1) u + chainBoundary (k + 1) b := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hbase := Cover.isQuotientCoveringMap_base U P.map
  have hK : ∀ q, PairIso ℤ (Cover.base U P.map ⁻¹' (tubeExterior (tubeInBase P f) ∩
        ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold ∪
          tubeRegion (tubeInBase P f) (closedBall 0 1))))
      (Cover.base U P.map ⁻¹' tubeExterior (tubeInBase P f)) (thickCover P f) univ q :=
    fun q => pairIso_tubes P f hf (Cover.base U P.map) hbase.isCoveringMap q
  obtain ⟨z₀, hz₀, a, ha⟩ := exists_exterior_fundamentalChain P f hk hf
  have hcol := isCollaredManifold_exteriorBoundary (tubeInBase P f)
    (isCollaredManifold_manifoldBoundary P) (isOpenEmbedding_tubeInBase P f hf) hf.disjoint
    (disjoint_tubeInBase_boundary P f hf)
  have : CompactSpace (tubeExterior (tubeInBase P f)) := isCompact_iff_compactSpace.1
    (isOpen_tubeRegion _ (isOpenEmbedding_tubeInBase P f hf) isOpen_ball).isClosed_compl.isCompact
  have hf₀ := restrictCover_covering hbase (tubeExterior (tubeInBase P f))
  obtain ⟨z₁, hz₁⟩ := push_surjective (R := ℤ) hf₀ (2 * (m + 2) + 1) z₀
  obtain ⟨D₀, hD₀⟩ := exists_groupRingDuality_relative ℤ hcol hz₀ _ hf₀ z₁ hz₁ (m + 2 + 1)
    (m + 2) (by omega)
  set y' : Chains ℤ U.space (m + 2 + 1) :=
    (toEquivariant (Multiplicative (Fin d → ℤ)) U.space (m + 2 + 1)).symm y with hy'
  have hyc : y' ∈ (singularComplex ℤ U.space).cycles (m + 2 + 1) :=
    (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 hy
  obtain ⟨D, hD⟩ := (isCapDuality_total P hk).relative (m + 2 + 1) (m + 2) (by omega)
  obtain ⟨D', hD'⟩ := hX.toIsDualityPair.isCapDuality.relative (m + 2 + 1) (m + 2) (by omega)
  obtain ⟨v, hv⟩ := D'.surjective ((singularComplex ℤ U.space).cycleClass y' hyc)
  obtain ⟨ψγ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  set α : Chains ℤ (Cover U P.map) (m + 2) →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)) :=
    ψγ.1 ∘ₗ push ℤ (Cover.map U P.map) (m + 2) with hα
  have hαe : IsEquivariantCochain α :=
    equivariant_comp_push (Cover.map U P.map) (coverMap_smul P) ψγ.2.1.1
  have hαc : α ∘ₗ boundary ℤ (m + 2) = 0 :=
    (cocyclePullback (Cover.map U P.map) (coverMap_smul P) (mapsTo_boundaryCover P) (m + 2)
      ψγ).2.2
  have hαB : ∀ c ∈ supportedIn ℤ (boundaryCover P) (m + 2), α c = 0 :=
    (cocyclePullback (Cover.map U P.map) (coverMap_smul P) (mapsTo_boundaryCover P) (m + 2)
      ψγ).2.1.2
  have hcore : ∀ i, α (push ℤ ((f i).comp (coreSphere (m + 2))) (m + 2)
      (sphereChain (m + 2))) = 0 := by
    intro i
    have hmem : coreClass f i ∈ surgeryKernel (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U P.map
        (m + 2) := by
      rw [hs]
      exact Submodule.subset_span (mem_range_self i)
    change (inducedMap ℤ (Cover.map U P.map)).homologyMap (m + 2) (coreClass f i) = 0 at hmem
    unfold coreClass sphereImage at hmem
    rw [map_sphereClass_eq_cycleClass] at hmem
    have hcc := (inducedMap ℤ ((f i).comp (coreSphere (m + 2)))).maps_cycles
      (sphereChain_spec (m + 2)).1
    obtain ⟨b, hb⟩ := ((singularComplex ℤ U.space).cycleClass_eq_zero_iff _).1
      ((ChainMap.homologyMap_cycleClass (inducedMap ℤ (Cover.map U P.map)) hcc).symm.trans hmem)
    change boundary ℤ (m + 2) b = push ℤ (Cover.map U P.map) (m + 2)
      (push ℤ ((f i).comp (coreSphere (m + 2))) (m + 2) (sphereChain (m + 2))) at hb
    change ψγ.1 (push ℤ (Cover.map U P.map) (m + 2) _) = 0
    rw [← hb]
    exact LinearMap.congr_fun ψγ.2.2 b
  obtain ⟨β, hβe, hβB, hβ⟩ := exists_tube_primitive P f hf hbase m rfl hαe hαc hαB hcore
  set α' := α - β ∘ₗ boundary ℤ (m + 1) with hα'
  have hα'e : IsEquivariantCochain α' := fun g c => by
    simp only [hα', LinearMap.sub_apply, LinearMap.comp_apply, ← push_boundary, hαe g, hβe g,
      mul_sub]
  have hα'c : α' ∘ₗ boundary ℤ (m + 2) = 0 := by
    refine LinearMap.ext fun c => ?_
    have h1 : boundary ℤ (m + 1) (boundary ℤ (m + 2) c) = 0 :=
      (singularComplex ℤ (Cover U P.map)).d_sq (m + 1) c
    change α (boundary ℤ (m + 2) c) - β (boundary ℤ (m + 1) (boundary ℤ (m + 2) c)) = 0
    have h2 : α (boundary ℤ (m + 2) c) = 0 := LinearMap.congr_fun hαc c
    rw [h1, h2, map_zero, sub_zero]
  have hα'K : ∀ c ∈ supportedIn ℤ (thickCover P f) (m + 2), α' c = 0 := fun c hc =>
    sub_eq_zero.2 (hβ c hc)
  have hα'B : ∀ c ∈ supportedIn ℤ (boundaryCover P) (m + 2), α' c = 0 := fun c hc =>
    hα'K c (supportedComplex_mono (preimage_mono subset_union_left) _ hc)
  set α₀ : equivariantCocycles ℤ (Multiplicative (Fin d → ℤ))
      (restrictCover hbase (tubeExterior (tubeInBase P f)) ⁻¹'
        exteriorBoundary ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold) (tubeInBase P f))
      (m + 2) := ⟨α' ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2),
    ⟨equivariant_comp_push (inclTop hbase (tubeExterior (tubeInBase P f))) (fun _ _ => rfl) hα'e,
      fun c hc => by
        refine hα'K _ (push_supportedIn ℤ (inclTop hbase (tubeExterior (tubeInBase P f)))
          (fun x hx => ?_) _ hc)
        rw [exteriorBoundary_eq] at hx
        exact hx⟩, by
      change (α' ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2)) ∘ₗ
        boundary ℤ (m + 2) = 0
      rw [← comp_push_boundary, hα'c, LinearMap.zero_comp]⟩ with hα₀
  obtain ⟨hc₀, -⟩ := hD₀ α₀
  rw [intCast_int] at hc₀
  change groupCapAt ℤ (Multiplicative (Fin d → ℤ)) (m + 2 + 1) (m + 2) (2 * (m + 2) + 1) (by omega)
    (α' ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2)) z₁ ∈
    (singularComplex ℤ _).cycles (m + 2 + 1) at hc₀
  set v₀ := groupCapAt ℤ (Multiplicative (Fin d → ℤ)) (m + 2 + 1) (m + 2) (2 * (m + 2) + 1)
    (by omega) (α' ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2)) z₁ with hv₀
  set u' := push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2 + 1) v₀ with hu'
  have hcap := groupCap_exterior P f (hbase := hbase) z₀ z₁ hz₁ a (m + 2 + 1) (m + 2) (by omega)
    hα'e hα'c
  rw [baseCap_eq_zero hbase _ hα'K ha, add_zero] at hcap
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Chains ℤ (Cover U P.map) (m + 2 + 1 + 1),
      groupCapAt ℤ (Multiplicative (Fin d → ℤ)) (m + 2 + 1) (m + 2) (2 * (m + 2) + 1) (by omega) α'
        P.degreeOne.chain = u' + boundary ℤ (m + 2 + 1) c₁ := ⟨_, hcap⟩
  let ψα : equivariantCocycles ℤ (Multiplicative (Fin d → ℤ)) (boundaryCover P) (m + 2) :=
    ⟨α', ⟨hα'e, hα'B⟩, hα'c⟩
  have hcl : equivariantClass ℤ (Multiplicative (Fin d → ℤ)) ψα =
      equivariantClass ℤ (Multiplicative (Fin d → ℤ))
        (cocyclePullback (Cover.map U P.map) (coverMap_smul P) (mapsTo_boundaryCover P) (m + 2)
          ψγ) := by
    refine (Submodule.Quotient.eq _).2 ?_
    change α' - α ∈
      equivariantCoboundaries ℤ (Multiplicative (Fin d → ℤ)) (boundaryCover P) (m + 2)
    refine ⟨-β, ⟨fun g c => ?_, fun c hc => ?_⟩, ?_⟩
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, hβe g, mul_neg]
    · rw [LinearMap.neg_apply, hβB c hc, neg_zero]
    · change (-β) ∘ₗ boundary ℤ (m + 1) = α - β ∘ₗ boundary ℤ (m + 1) - α
      rw [LinearMap.neg_comp]
      abel
  obtain ⟨hc, e⟩ := hD (cocyclePullback (Cover.map U P.map) (coverMap_smul P)
    (mapsTo_boundaryCover P) (m + 2) ψγ)
  obtain ⟨hc', e'⟩ := hD' ψγ
  obtain ⟨hcα, eα⟩ := hD ψα
  have hnat := homologyMap_cap_relative (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) (Cover.map U P.map)
    (coverMap_smul P) (mapsTo_boundaryCover P) P.degreeOne.push_chain (m + 2 + 1) (m + 2)
    (by omega) ψγ hc hc'
  have h1 : (singularComplex ℤ (Cover U P.map)).cycleClass _ hc =
      (singularComplex ℤ (Cover U P.map)).cycleClass _ hcα := by
    rw [← e, ← hcl, eα]
  have ht : twistedCap (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) (m + 2 + 1) (m + 2)
      (2 * (m + 2) + 1) (by omega) ψα.1 P.degreeOne.chain = u' + boundary ℤ (m + 2 + 1) c₁ := by
    rw [twistedCap_one]
    exact hc₁
  have h2 : (singularComplex ℤ U.space).cycleClass _ hc' =
      (singularComplex ℤ U.space).cycleClass y' hyc := e'.symm.trans hv
  have h3 := ((ChainMap.homologyMap_cycleClass (inducedMap ℤ (Cover.map U P.map)) hcα).symm.trans
    ((congrArg _ h1.symm).trans (hnat.trans h2)))
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Chains ℤ U.space (m + 2 + 1 + 1), boundary ℤ (m + 2 + 1) b₀ =
      push ℤ (Cover.map U P.map) (m + 2 + 1) (twistedCap
        (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) (m + 2 + 1) (m + 2) (2 * (m + 2) + 1) (by omega)
        ψα.1 P.degreeOne.chain) - y' :=
    ((singularComplex ℤ U.space).cycleClass_eq_iff _ hyc).1 h3
  rw [ht, map_add, push_boundary] at hb₀
  refine ⟨toEquivariant (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2 + 1) u', ?_, ?_,
    toEquivariant (Multiplicative (Fin d → ℤ)) U.space (m + 2 + 1 + 1)
      (push ℤ (Cover.map U P.map) (m + 2 + 1 + 1) c₁ - b₀), ?_⟩
  · change u' ∈ supportedIn ℤ (Cover.base U P.map ⁻¹' tubeExterior (tubeInBase P f)) (m + 2 + 1)
    exact push_supportedIn ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (A := univ)
      (fun x _ => x.2) _ (mem_supportedIn_univ v₀)
  · change boundary ℤ (m + 2) u' = 0
    have h0 : boundary ℤ (m + 2) v₀ = 0 :=
      (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).1 hc₀
    rw [hu', ← push_boundary, h0, map_zero]
  · change y' = push ℤ (Cover.map U P.map) (m + 2 + 1) u' +
      boundary ℤ (m + 2 + 1) (push ℤ (Cover.map U P.map) (m + 2 + 1 + 1) c₁ - b₀)
    rw [map_sub, hb₀]
    abel

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem mem_boundaries_sup_of_relative (m : ℕ) (hm : k = m + 2)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    (x' : Chains ℤ (Cover U P.map) (m + 2))
    (hx'c : boundary ℤ (m + 1) x' ∈ supportedIn ℤ (boundaryCover P) (m + 1))
    (w' : Chains ℤ U.space (m + 2 + 1))
    (hw' : push ℤ (Cover.map U P.map) (m + 2) x' - boundary ℤ (m + 2) w' ∈
      supportedIn ℤ (U.proj ⁻¹' (A : Set Y)) (m + 2)) :
    x' ∈ LinearMap.range (boundary ℤ (m + 2)) ⊔ supportedIn ℤ (thickCover P f) (m + 2) := by
  subst hm
  have hfB := mapsTo_boundaryCover P
  have hq := quasiIso_boundaryCover P
  set f' := Cover.map U P.map with hf'
  have hBK : supportedIn ℤ (boundaryCover P) (m + 2) ≤ supportedIn ℤ (thickCover P f) (m + 2) :=
    supportedComplex_mono (preimage_mono subset_union_left) _
  obtain ⟨d₀, hd₀⟩ := exists_chain_of_mem_supportedIn (boundaryCover P) hx'c
  obtain ⟨b₀, hb₀⟩ := exists_chain_of_mem_supportedIn (U.proj ⁻¹' (A : Set Y)) hw'
  have hfd : push ℤ (restrictedMap f' hfB) (m + 1) d₀ = boundary ℤ (m + 1) b₀ := by
    refine push_injective (Chains.inclusion (U.proj ⁻¹' (A : Set Y))) Subtype.val_injective
      (m + 1) ?_
    rw [push_boundary, hb₀, map_sub]
    have h0 : boundary ℤ (m + 1) (boundary ℤ (m + 2) w') = 0 :=
      (singularComplex ℤ U.space).d_sq (m + 1) w'
    rw [h0, sub_zero, ← push_boundary, ← hd₀, push_comp, push_comp]
    rfl
  have hd₀c : d₀ ∈ (singularComplex ℤ (boundaryCover P)).cycles (m + 1) := by
    refine mem_cycles_of_push (f := Chains.inclusion (boundaryCover P)) Subtype.val_injective ?_
    rw [hd₀]
    refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
    exact (singularComplex ℤ (Cover U P.map)).d_sq m x'
  obtain ⟨e₀, he₀⟩ := chainInjective_restricted f' hfB hq (m + 1) d₀ hd₀c b₀ hfd
  set b₁ := b₀ - push ℤ (restrictedMap f' hfB) (m + 2) e₀ with hb₁
  have hb₁c : b₁ ∈ (singularComplex ℤ (U.proj ⁻¹' (A : Set Y) : Set U.space)).cycles (m + 2) := by
    refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
    change boundary ℤ (m + 1) b₁ = 0
    rw [hb₁, map_sub, ← push_boundary, ← he₀, hfd, sub_self]
  obtain ⟨e₁, he₁c, h₀, he₁⟩ : ∃ e₁ : Chains ℤ (boundaryCover P) (m + 2),
      e₁ ∈ (singularComplex ℤ (boundaryCover P)).cycles (m + 2) ∧
        ∃ h₀ : Chains ℤ (U.proj ⁻¹' (A : Set Y) : Set U.space) (m + 2 + 1),
          b₁ = push ℤ (restrictedMap f' hfB) (m + 2) e₁ + boundary ℤ (m + 2) h₀ :=
    chainSurjective_restricted f' hfB hq (m + 2) b₁ hb₁c
  set x'' := x' - push ℤ (Chains.inclusion (boundaryCover P)) (m + 2) e₀ -
    push ℤ (Chains.inclusion (boundaryCover P)) (m + 2) e₁ with hx''
  have hx''c : x'' ∈ (singularComplex ℤ (Cover U P.map)).cycles (m + 2) := by
    refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
    change boundary ℤ (m + 1) x'' = 0
    have h4 : boundary ℤ (m + 1) e₁ = 0 :=
      (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).1 he₁c
    rw [hx'', map_sub, map_sub, ← push_boundary, ← push_boundary, ← he₀, h4, map_zero,
      sub_zero, hd₀, sub_self]
  have hsq : ∀ (c : Chains ℤ (boundaryCover P) (m + 2)),
      push ℤ f' (m + 2) (push ℤ (Chains.inclusion (boundaryCover P)) (m + 2) c) =
        push ℤ (Chains.inclusion (U.proj ⁻¹' (A : Set Y))) (m + 2)
          (push ℤ (restrictedMap f' hfB) (m + 2) c) := fun c => by
    rw [push_comp, push_comp]
    rfl
  have hfx'' : push ℤ f' (m + 2) x'' = boundary ℤ (m + 2)
      (w' + push ℤ (Chains.inclusion (U.proj ⁻¹' (A : Set Y))) (m + 2 + 1) h₀) := by
    have h5 : push ℤ f' (m + 2) x' = boundary ℤ (m + 2) w' +
        push ℤ (Chains.inclusion (U.proj ⁻¹' (A : Set Y))) (m + 2) b₀ := by
      rw [hb₀]
      abel
    have h6 : b₀ = push ℤ (restrictedMap f' hfB) (m + 2) e₀ +
        (push ℤ (restrictedMap f' hfB) (m + 2) e₁ + boundary ℤ (m + 2) h₀) := by
      rw [← he₁, hb₁]
      abel
    rw [hx'', map_sub, map_sub, hsq, hsq, h5, h6, map_add, map_add, map_add,
      push_boundary]
    abel
  have h7 := mem_boundaries_sup_thickCover P f hs x'' hx''c _ hfx''
  have h8 : push ℤ (Chains.inclusion (boundaryCover P)) (m + 2) e₀ +
      push ℤ (Chains.inclusion (boundaryCover P)) (m + 2) e₁ ∈
      supportedIn ℤ (thickCover P f) (m + 2) :=
    hBK (add_mem (push_inclusion_mem_supportedIn _ _ _)
      (push_inclusion_mem_supportedIn _ _ _))
  have h9 := add_mem h7 (Submodule.mem_sup_right (S := LinearMap.range (boundary ℤ (m + 2))) h8)
  have e : x'' + (push ℤ (Chains.inclusion (boundaryCover P)) (m + 2) e₀ +
      push ℤ (Chains.inclusion (boundaryCover P)) (m + 2) e₁) = x' := by
    rw [hx'']
    abel
  rwa [e] at h9

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem exists_cap_decomposition (m : ℕ) (hm : k = m + 2) (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    {σ : Chains ℤ (Cover U P.map) (m + 2 + 1) →ₗ[ℤ] Λ} (hσe : IsEquivariantCochain σ)
    (hσc : σ ∘ₗ boundary ℤ (m + 2 + 1) = 0) :
    ∃ τ : Chains ℤ U.space (m + 2 + 1) →ₗ[ℤ] Λ, IsEquivariantCochain τ ∧
      τ ∘ₗ boundary ℤ (m + 2 + 1) = 0 ∧
      groupCapAt ℤ π (m + 2) (m + 2 + 1) (2 * k + 1) (by omega)
        (σ - τ ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1)) P.degreeOne.chain ∈
          LinearMap.range (boundary ℤ (m + 2)) ⊔ supportedIn ℤ (thickCover P f) (m + 2) := by
  subst hm
  have hempty : ∀ (V : Type u) [TopologicalSpace V] (n : ℕ)
      (τ : Chains ℤ V n →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))),
      ∀ c ∈ supportedIn ℤ (∅ : Set V) n, τ c = 0 := by
    intro V _ n τ c hc
    have h0 : supportedIn ℤ (∅ : Set V) n ≤ ⊥ := supported_le fun σ hσ => (hσ (vertex 0)).elim
    rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
  obtain ⟨D, hD⟩ := (isCapDuality_total P hk).absolute (m + 2) (m + 2 + 1) (by omega)
  obtain ⟨D', hD'⟩ := hX.toIsDualityPair.isCapDuality.absolute (m + 2) (m + 2 + 1) (by omega)
  let ψσ : equivariantCocycles ℤ (Multiplicative (Fin d → ℤ)) (∅ : Set (Cover U P.map))
      (m + 2 + 1) := ⟨σ, ⟨hσe, hempty _ _ σ⟩, hσc⟩
  have hfB := mapsTo_boundaryCover P
  obtain ⟨v, hv⟩ := D'.surjective ((Relative.inducedMap ℤ (boundaryCover P)
    (U.proj ⁻¹' (A : Set Y)) (Cover.map U P.map) hfB).homologyMap (m + 2)
      (D (equivariantClass ℤ (Multiplicative (Fin d → ℤ)) ψσ)))
  obtain ⟨ψτ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨ψτ.1, ψτ.2.1.1, ψτ.2.2, ?_⟩
  obtain ⟨hcσ, eσ⟩ := hD ψσ
  obtain ⟨hcτ, eτ⟩ := hD (cocyclePullback (Cover.map U P.map) (coverMap_smul P)
    (mapsTo_empty (Cover.map U P.map) (∅ : Set U.space)) (m + 2 + 1) ψτ)
  obtain ⟨hcX, eX⟩ := hD' ψτ
  have hB' : ∀ g : Multiplicative (Fin d → ℤ), MapsTo (translate (Multiplicative (Fin d → ℤ)) g)
      (U.proj ⁻¹' (A : Set Y)) (U.proj ⁻¹' (A : Set Y)) := fun g x hx => by
    change U.proj (g • x) ∈ (A : Set Y)
    rw [U.proj_smul]
    exact hx
  have hnat := homologyMap_cap_absolute (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) (Cover.map U P.map)
    (coverMap_smul P) hfB P.degreeOne.push_chain hB' (m + 2) (m + 2 + 1) (by omega) ψτ hcτ hcX
  set cσ := twistedCap (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) (m + 2) (m + 2 + 1)
    (2 * (m + 2) + 1) (by omega) σ P.degreeOne.chain with hcσd
  set cτ := twistedCap (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) (m + 2) (m + 2 + 1)
    (2 * (m + 2) + 1) (by omega) (ψτ.1 ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1))
    P.degreeOne.chain with hcτd
  set ρ := σ - ψτ.1 ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1) with hρ
  have hcρ : groupCapAt ℤ (Multiplicative (Fin d → ℤ)) (m + 2) (m + 2 + 1) (2 * (m + 2) + 1)
      (by omega) ρ P.degreeOne.chain = cσ - cτ := by
    have h := groupCapAt_add (show m + 2 + (m + 2 + 1) = 2 * (m + 2) + 1 by omega) ρ
      (ψτ.1 ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1)) P.degreeOne.chain
    rw [show ρ + ψτ.1 ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1) = σ from sub_add_cancel _ _] at h
    rw [hcσd, hcτd, twistedCap_one, twistedCap_one, h, add_sub_cancel_right]
  have hcσc : (supportedComplex ℤ (boundaryCover P)).projection.f (m + 2) cσ ∈
      (Relative.complex ℤ (boundaryCover P)).cycles (m + 2) := hcσ
  have hcτc : (supportedComplex ℤ (boundaryCover P)).projection.f (m + 2) cτ ∈
      (Relative.complex ℤ (boundaryCover P)).cycles (m + 2) := hcτ
  have h3 : (Relative.inducedMap ℤ (boundaryCover P) (U.proj ⁻¹' (A : Set Y)) (Cover.map U P.map)
      hfB).homologyMap (m + 2)
        ((Relative.complex ℤ (boundaryCover P)).cycleClass _ hcσc) =
      (Relative.inducedMap ℤ (boundaryCover P) (U.proj ⁻¹' (A : Set Y)) (Cover.map U P.map)
      hfB).homologyMap (m + 2)
        ((Relative.complex ℤ (boundaryCover P)).cycleClass _ hcτc) := by
    refine (congrArg _ eσ.symm).trans (hv.symm.trans (eX.trans ?_))
    exact hnat.symm
  set x' := cσ - cτ with hx'
  have hx'c : boundary ℤ (m + 1) x' ∈ supportedIn ℤ (boundaryCover P) (m + 1) := by
    refine (Subcomplex.projection_mem_cycles _).1 ?_
    have h := sub_mem hcσc hcτc
    exact (map_sub ((supportedComplex ℤ (boundaryCover P)).projection.f (m + 2)) cσ cτ) ▸ h
  obtain ⟨w', hw'⟩ : ∃ w' : Chains ℤ U.space (m + 2 + 1),
      push ℤ (Cover.map U P.map) (m + 2) x' - boundary ℤ (m + 2) w' ∈
        supportedIn ℤ (U.proj ⁻¹' (A : Set Y)) (m + 2) := by
    have hm : (supportedComplex ℤ (U.proj ⁻¹' (A : Set Y))).projection.f (m + 2)
        (push ℤ (Cover.map U P.map) (m + 2) x') ∈
        (Relative.complex ℤ (U.proj ⁻¹' (A : Set Y))).boundaries (m + 2) := by
      have e1 := ChainMap.homologyMap_cycleClass (Relative.inducedMap ℤ (boundaryCover P)
        (U.proj ⁻¹' (A : Set Y)) (Cover.map U P.map) hfB) hcσc
      have e2 := ChainMap.homologyMap_cycleClass (Relative.inducedMap ℤ (boundaryCover P)
        (U.proj ⁻¹' (A : Set Y)) (Cover.map U P.map) hfB) hcτc
      have h := ((Relative.complex ℤ (U.proj ⁻¹' (A : Set Y))).cycleClass_eq_iff _ _).1
        (e1.symm.trans (h3.trans e2))
      have e : (supportedComplex ℤ (U.proj ⁻¹' (A : Set Y))).projection.f (m + 2)
          (push ℤ (Cover.map U P.map) (m + 2) x') =
          (supportedComplex ℤ (U.proj ⁻¹' (A : Set Y))).projection.f (m + 2)
            (push ℤ (Cover.map U P.map) (m + 2) cσ) -
          (supportedComplex ℤ (U.proj ⁻¹' (A : Set Y))).projection.f (m + 2)
            (push ℤ (Cover.map U P.map) (m + 2) cτ) := by
        rw [hx', map_sub]
        exact map_sub _ _ _
      rw [e]
      exact h
    exact (supportedComplex ℤ (U.proj ⁻¹' (A : Set Y))).projection_mem_boundaries.1 hm
  have h := mem_boundaries_sup_of_relative P f m rfl hs x' hx'c w' hw'
  rwa [← hcρ] at h

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem cochain_eq_of_cap_mem_thickCover (m : ℕ)
    {hbase : IsQuotientCoveringMap (Cover.base U P.map) π}
    (hK : PairIso ℤ (Cover.base U P.map ⁻¹' (tubeExterior (tubeInBase P f) ∩
        ((manifoldModel (2 * k + 1)).boundary P.manifold ∪
          tubeRegion (tubeInBase P f) (closedBall 0 1))))
      (Cover.base U P.map ⁻¹' tubeExterior (tubeInBase P f)) (thickCover P f) univ (m + 2))
    (v₀ : Chains ℤ (invariantPart hbase (tubeExterior (tubeInBase P f))) (m + 2))
    (hv₀b : boundary ℤ (m + 1) v₀ ∈ supportedIn ℤ
      (restrictCover hbase (tubeExterior (tubeInBase P f)) ⁻¹'
        exteriorBoundary ((manifoldModel (2 * k + 1)).boundary P.manifold)
          (tubeInBase P f)) (m + 1))
    (h : push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2) v₀ ∈
      LinearMap.range (boundary ℤ (m + 2)) ⊔ supportedIn ℤ (thickCover P f) (m + 2)) :
    ∃ s₀ : Chains ℤ (invariantPart hbase (tubeExterior (tubeInBase P f))) (m + 2 + 1),
      v₀ - boundary ℤ (m + 2) s₀ ∈ supportedIn ℤ
        (restrictCover hbase (tubeExterior (tubeInBase P f)) ⁻¹'
          exteriorBoundary ((manifoldModel (2 * k + 1)).boundary P.manifold)
            (tubeInBase P f)) (m + 2) := by
  have hmap : MapsTo (inclTop hbase (tubeExterior (tubeInBase P f)))
      (restrictCover hbase (tubeExterior (tubeInBase P f)) ⁻¹'
        exteriorBoundary ((manifoldModel (2 * k + 1)).boundary P.manifold) (tubeInBase P f))
      (Cover.base U P.map ⁻¹' (tubeExterior (tubeInBase P f) ∩
        ((manifoldModel (2 * k + 1)).boundary P.manifold ∪
          tubeRegion (tubeInBase P f) (closedBall 0 1)))) := by
    intro x hx
    rw [exteriorBoundary_eq] at hx
    exact ⟨x.2, hx⟩
  have hz : push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2) v₀ ∈
      relCycles ℤ (Cover.base U P.map ⁻¹' (tubeExterior (tubeInBase P f) ∩
        ((manifoldModel (2 * k + 1)).boundary P.manifold ∪
          tubeRegion (tubeInBase P f) (closedBall 0 1))))
      (Cover.base U P.map ⁻¹' tubeExterior (tubeInBase P f)) (m + 2) := by
    refine ⟨push_supportedIn ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (A := univ)
      (fun x _ => x.2) _ (mem_supportedIn_univ v₀), ?_⟩
    change boundary ℤ (m + 1)
      (push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2) v₀) ∈ _
    rw [← push_boundary]
    exact push_supportedIn ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) hmap _ hv₀b
  have hb : RelBounds ℤ (thickCover P f) univ (m + 2)
      (push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2) v₀) := by
    obtain ⟨x, ⟨a₂, rfl⟩, s₂, hs₂, e⟩ := Submodule.mem_sup.1 h
    refine ⟨a₂, mem_supportedIn_univ _, ?_⟩
    rw [← e, add_sub_cancel_left]
    exact hs₂
  obtain ⟨s, hs', hsb⟩ := hK.inj _ hz hb
  obtain ⟨s₀, rfl⟩ := exists_push_incl hbase (tubeExterior (tubeInBase P f)) hs'
  refine ⟨s₀, ?_⟩
  have h11 : push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2)
      (v₀ - boundary ℤ (m + 2) s₀) ∈ supportedIn ℤ
      (Cover.base U P.map ⁻¹' (tubeExterior (tubeInBase P f) ∩
        ((manifoldModel (2 * k + 1)).boundary P.manifold ∪
          tubeRegion (tubeInBase P f) (closedBall 0 1)))) (m + 2) := by
    rw [map_sub, push_boundary]
    exact hsb
  have h12 := supportedIn_preimage ℤ (inclTop hbase (tubeExterior (tubeInBase P f)))
    IsEmbedding.subtypeVal _ h11
  refine supportedComplex_mono (fun x hx => ?_) _ h12
  rw [exteriorBoundary_eq]
  exact hx.2

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_exterior_coboundary (m : ℕ) (hm : k = m + 2) (hk : 2 ≤ k) (hf : P.IsTubeSystem f)
    {ρ : Chains ℤ (Cover U P.map) (m + 2 + 1) →ₗ[ℤ] Λ} (hρe : IsEquivariantCochain ρ)
    (hρc : ρ ∘ₗ boundary ℤ (m + 2 + 1) = 0)
    (hρb : groupCapAt ℤ π (m + 2) (m + 2 + 1) (2 * k + 1) (by omega) ρ P.degreeOne.chain ∈
      LinearMap.range (boundary ℤ (m + 2)) ⊔ supportedIn ℤ (thickCover P f) (m + 2)) :
    ∃ η : Chains ℤ (Cover U P.map) (m + 2) →ₗ[ℤ] Λ, IsEquivariantCochain η ∧
      ∀ s ∈ supportedIn ℤ (exteriorCover P f) (m + 2 + 1), η (boundary ℤ (m + 2) s) = ρ s := by
  subst hm
  have hbase := Cover.isQuotientCoveringMap_base U P.map
  obtain ⟨z₀, hz₀, a, ha⟩ := exists_exterior_fundamentalChain P f hk hf
  have hcol := isCollaredManifold_exteriorBoundary (tubeInBase P f)
    (isCollaredManifold_manifoldBoundary P) (isOpenEmbedding_tubeInBase P f hf) hf.disjoint
    (disjoint_tubeInBase_boundary P f hf)
  have : CompactSpace (tubeExterior (tubeInBase P f)) := isCompact_iff_compactSpace.1
    (isOpen_tubeRegion _ (isOpenEmbedding_tubeInBase P f hf) isOpen_ball).isClosed_compl.isCompact
  have hf₀ := restrictCover_covering hbase (tubeExterior (tubeInBase P f))
  obtain ⟨z₁, hz₁⟩ := push_surjective (R := ℤ) hf₀ (2 * (m + 2) + 1) z₀
  obtain ⟨D₀, hD₀⟩ := exists_groupRingDuality_absolute ℤ hcol hz₀ _ hf₀ z₁ hz₁ (m + 2)
    (m + 2 + 1) (by omega)
  have hempty : ∀ (V : Type u) [TopologicalSpace V] (n : ℕ)
      (τ : Chains ℤ V n →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))),
      ∀ c ∈ supportedIn ℤ (∅ : Set V) n, τ c = 0 := by
    intro V _ n τ c hc
    have h0 : supportedIn ℤ (∅ : Set V) n ≤ ⊥ := supported_le fun σ hσ => (hσ (vertex 0)).elim
    rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
  have hcap := groupCap_exterior P f (hbase := hbase) z₀ z₁ hz₁ a (m + 2) (m + 2 + 1) (by omega)
    hρe hρc
  have ht := baseCap_supported hbase (show m + 2 + (m + 2 + 1) = 2 * (m + 2) + 1 by omega) ρ ha
  have hρ₀e : IsEquivariantCochain
      (ρ ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2 + 1)) :=
    equivariant_comp_push (inclTop hbase (tubeExterior (tubeInBase P f))) (fun _ _ => rfl) hρe
  have hρ₀c : (ρ ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2 + 1)) ∘ₗ
      boundary ℤ (m + 2 + 1) = 0 := by
    rw [← comp_push_boundary, hρc, LinearMap.zero_comp]
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : equivariantCocycles ℤ (Multiplicative (Fin d → ℤ))
      (∅ : Set (invariantPart hbase (tubeExterior (tubeInBase P f)))) (m + 2 + 1),
      ψ₀.1 = ρ ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2 + 1) :=
    ⟨⟨_, ⟨hρ₀e, hempty _ _ _⟩, hρ₀c⟩, rfl⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Chains ℤ (invariantPart hbase (tubeExterior (tubeInBase P f)))
      (m + 2), v₀ = groupCapAt ℤ (Multiplicative (Fin d → ℤ)) (m + 2) (m + 2 + 1)
        (2 * (m + 2) + 1) (by omega) ψ₀.1 z₁ := ⟨_, rfl⟩
  have key : ∃ hc : (supportedComplex ℤ (restrictCover hbase (tubeExterior (tubeInBase P f)) ⁻¹'
      exteriorBoundary ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold)
        (tubeInBase P f))).projection.f (m + 2) v₀ ∈
      (Relative.complex ℤ (restrictCover hbase (tubeExterior (tubeInBase P f)) ⁻¹'
      exteriorBoundary ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold)
        (tubeInBase P f))).cycles (m + 2),
      D₀ (equivariantClass ℤ (Multiplicative (Fin d → ℤ)) ψ₀) =
        (Relative.complex ℤ _).cycleClass _ hc := by
    have h := hD₀ ψ₀
    rw [intCast_int, ← hv₀] at h
    exact h
  obtain ⟨hv₀c, e₀⟩ := key
  have hv₀b : boundary ℤ (m + 1) v₀ ∈ supportedIn ℤ
      (restrictCover hbase (tubeExterior (tubeInBase P f)) ⁻¹'
        exteriorBoundary ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold)
          (tubeInBase P f)) (m + 1) :=
    (Subcomplex.projection_mem_cycles _).1 hv₀c
  have hpush : push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2) v₀ ∈
      LinearMap.range (boundary ℤ (m + 2)) ⊔ supportedIn ℤ (thickCover P f) (m + 2) := by
    rw [hψ₀] at hv₀
    rw [← hv₀] at hcap
    have e := eq_sub_of_add_eq (eq_sub_of_add_eq hcap.symm)
    rw [e]
    exact sub_mem (sub_mem hρb (Submodule.mem_sup_right ht))
      (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
  obtain ⟨s₀, hs₀⟩ := cochain_eq_of_cap_mem_thickCover P f m
    (pairIso_tubes P f hf (Cover.base U P.map) hbase.isCoveringMap (m + 2)) v₀ hv₀b hpush
  have h10 : (Relative.complex ℤ (restrictCover hbase (tubeExterior (tubeInBase P f)) ⁻¹'
      exteriorBoundary ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold)
        (tubeInBase P f))).cycleClass _ hv₀c = 0 := by
    refine (Complex.cycleClass_eq_zero_iff _ _).2 ?_
    exact (supportedComplex ℤ _).projection_mem_boundaries.2 ⟨s₀, hs₀⟩
  have h13 : equivariantClass ℤ (Multiplicative (Fin d → ℤ)) ψ₀ = 0 := by
    refine D₀.injective ?_
    rw [map_zero, e₀]
    exact h10
  have h14 : ψ₀.1 ∈ equivariantCoboundaries ℤ (Multiplicative (Fin d → ℤ))
      (∅ : Set (invariantPart hbase (tubeExterior (tubeInBase P f)))) (m + 2 + 1) :=
    (Submodule.Quotient.mk_eq_zero _ (x := ψ₀)).1 h13
  rw [hψ₀] at h14
  obtain ⟨η₀, ⟨hη₀e, -⟩, hη₀⟩ := h14
  have hη₀' : η₀ ∘ₗ boundary ℤ (m + 2) =
      ρ ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (m + 2 + 1) := hη₀
  refine ⟨extendCochain hbase (tubeExterior (tubeInBase P f)) η₀,
    extendCochain_equivariant hbase (tubeExterior (tubeInBase P f)) hη₀e, fun s hsS => ?_⟩
  obtain ⟨s₁, hs₁⟩ := exists_push_incl hbase (tubeExterior (tubeInBase P f))
    (show s ∈ supportedIn ℤ (Cover.base U P.map ⁻¹' tubeExterior (tubeInBase P f)) (m + 2 + 1)
      from hsS)
  rw [← hs₁, ← push_boundary, extendCochain_push]
  exact LinearMap.congr_fun hη₀' s₁

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exteriorChains_cocycle_off (hk : 2 ≤ k)
    (hX : IsPoincarePair (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) (hf : P.IsTubeSystem f)
    (hs : surgeryKernel (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U P.map k =
      Submodule.span (OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))ᵐᵒᵖ
        (range (coreClass f)))
    (θ : coneModule (Multiplicative (Fin d → ℤ)) (Cover U P.map) U.space (k + 2)
      →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))] MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)))
    (hθ : θ ∘ₗ coneBoundary (Cover.map U P.map) (coverMap_smul P) (k + 2) = 0) :
    ∃ η : coneModule (Multiplicative (Fin d → ℤ)) (Cover U P.map) U.space (k + 1)
        →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))] MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)),
      ∀ (s : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (k + 1))
        (y : EquivariantChains (Multiplicative (Fin d → ℤ)) U.space (k + 1 + 1)),
        s ∈ exteriorChains P f (k + 1) →
          θ (show coneModule (Multiplicative (Fin d → ℤ)) (Cover U P.map) U.space (k + 2) from (s, y)) =
            η (coneBoundary (Cover.map U P.map) (coverMap_smul P) (k + 1)
              (show coneModule (Multiplicative (Fin d → ℤ)) (Cover U P.map) U.space (k + 2) from
                (s, y))) := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  subst hm
  have htotal := total_kernel_vanishing P hk hX hP
  set θ' : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2 + 1) ×
      EquivariantChains (Multiplicative (Fin d → ℤ)) U.space (m + 2 + 1 + 1)
        →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))]
          MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)) := θ with hθ'
  set θ₁ := underlyingCochain (θ' ∘ₗ LinearMap.inl _ _ _) with hθ₁
  set θ₂ := underlyingCochain (θ' ∘ₗ LinearMap.inr _ _ _) with hθ₂
  have hθ₁e : IsEquivariantCochain θ₁ := underlyingCochain_equivariant _
  have hθ₂e : IsEquivariantCochain θ₂ := underlyingCochain_equivariant _
  have hsplit : ∀ s y, θ' (s, y) = θ' (s, 0) + θ' (0, y) := fun s y => by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hd : ∀ (x : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2 + 1 + 1))
      (y : EquivariantChains (Multiplicative (Fin d → ℤ)) U.space (m + 2 + 1 + 1 + 1)),
      θ' (-(chainBoundary (m + 2 + 1) x), chainPush (Cover.map U P.map) (coverMap_smul P)
        (m + 2 + 1 + 1) x + chainBoundary (m + 2 + 1 + 1) y) = 0 := fun x y =>
    LinearMap.congr_fun hθ (x, y)
  have h2 : θ₂ ∘ₗ boundary ℤ (m + 2 + 1 + 1) = 0 := by
    refine LinearMap.ext fun y => ?_
    have h := hd 0 (toEquivariant (Multiplicative (Fin d → ℤ)) U.space (m + 2 + 1 + 1 + 1) y)
    rw [map_zero, neg_zero, map_zero, zero_add] at h
    exact h
  have h1 : θ₂ ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1 + 1) =
      θ₁ ∘ₗ boundary ℤ (m + 2 + 1) := by
    refine LinearMap.ext fun x => ?_
    have h := hd (toEquivariant (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2 + 1 + 1) x) 0
    rw [map_zero, add_zero, hsplit] at h
    have e : ∀ v, θ' (-v, 0) = -θ' (v, 0) := fun v => by
      rw [← map_neg, Prod.neg_mk, neg_zero]
    rw [e] at h
    exact (eq_of_neg_add_eq_zero h).symm
  have hθ₂c : θ₂ ∈ equivariantCoboundaries ℤ (Multiplicative (Fin d → ℤ)) (∅ : Set U.space)
      (m + 2 + 1 + 1) := by
    refine htotal.2.2.1 (m + 2 + 1 + 1) θ₂ hθ₂e h2 ⟨θ₁, ⟨hθ₁e, fun c hc => ?_⟩, h1.symm⟩
    have h0 : supportedIn ℤ (∅ : Set (Cover U P.map)) (m + 2 + 1) ≤ ⊥ :=
      supported_le fun σ hσ => (hσ (vertex 0)).elim
    rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
  obtain ⟨η₂, ⟨hη₂e, -⟩, hη₂⟩ := hθ₂c
  change η₂ ∘ₗ boundary ℤ (m + 2 + 1) = θ₂ at hη₂
  set σ := θ₁ - η₂ ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1) with hσ
  have hσe : IsEquivariantCochain σ := fun g c => by
    simp only [hσ, LinearMap.sub_apply, LinearMap.comp_apply,
      push_translate_comm (Cover.map U P.map) (coverMap_smul P), hθ₁e g, hη₂e g, mul_sub]
  have hσc : σ ∘ₗ boundary ℤ (m + 2 + 1) = 0 := by
    refine LinearMap.ext fun c => ?_
    change θ₁ (boundary ℤ (m + 2 + 1) c) -
      η₂ (push ℤ (Cover.map U P.map) (m + 2 + 1) (boundary ℤ (m + 2 + 1) c)) = 0
    have h3 := LinearMap.congr_fun h1 c
    have h4 := LinearMap.congr_fun hη₂ (push ℤ (Cover.map U P.map) (m + 2 + 1 + 1) c)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h3
    rw [LinearMap.comp_apply] at h4
    rw [push_boundary, h4, h3, sub_self]
  obtain ⟨τ, hτe, hτc, hτ⟩ := exists_cap_decomposition P f m rfl hk hX hs hσe hσc
  set ρ := σ - τ ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1) with hρ
  have hτfe : IsEquivariantCochain (τ ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1)) :=
    equivariant_comp_push (Cover.map U P.map) (coverMap_smul P) hτe
  have hρe : IsEquivariantCochain ρ := fun g c => by
    simp only [hρ, LinearMap.sub_apply, hσe g, hτfe g, mul_sub]
  have hρc : ρ ∘ₗ boundary ℤ (m + 2 + 1) = 0 := by
    have h3 : (τ ∘ₗ push ℤ (Cover.map U P.map) (m + 2 + 1)) ∘ₗ boundary ℤ (m + 2 + 1) = 0 := by
      rw [← comp_push_boundary, hτc, LinearMap.zero_comp]
    rw [hρ, LinearMap.sub_comp, hσc, h3, sub_zero]
  obtain ⟨η, hηe, hη⟩ := exists_exterior_coboundary P f m rfl hk hf hρe hρc hτ
  have hsum : IsEquivariantCochain (η₂ + τ) := fun g c => by
    simp only [LinearMap.add_apply, hη₂e g, hτe g, mul_add]
  refine ⟨((-(equivariantCochainMap η hηe)).coprod (equivariantCochainMap (η₂ + τ) hsum) :
      EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2) ×
        EquivariantChains (Multiplicative (Fin d → ℤ)) U.space (m + 2 + 1)
          →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))]
            MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))), fun s y hsS => ?_⟩
  set s' : Chains ℤ (Cover U P.map) (m + 2 + 1) :=
    (toEquivariant (Multiplicative (Fin d → ℤ)) (Cover U P.map) (m + 2 + 1)).symm s with hs''
  set y'' : Chains ℤ U.space (m + 2 + 1 + 1) :=
    (toEquivariant (Multiplicative (Fin d → ℤ)) U.space (m + 2 + 1 + 1)).symm y with hy''
  change θ' (s, y) = -(η (-(boundary ℤ (m + 2) s'))) +
    (η₂ + τ) (push ℤ (Cover.map U P.map) (m + 2 + 1) s' + boundary ℤ (m + 2 + 1) y'')
  have h15 : θ' (s, y) = θ₁ s' + θ₂ y'' := hsplit s y
  have h16 : η (boundary ℤ (m + 2) s') = ρ s' := hη s' hsS
  have h17 : η₂ (boundary ℤ (m + 2 + 1) y'') = θ₂ y'' := LinearMap.congr_fun hη₂ y''
  have h18 : τ (boundary ℤ (m + 2 + 1) y'') = 0 := LinearMap.congr_fun hτc y''
  rw [h15, map_neg, neg_neg, h16, map_add, LinearMap.add_apply, LinearMap.add_apply, h17, h18,
    hρ, hσ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  abel

end

end Novikov.WallSurgery.Odd
