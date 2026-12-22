module

public import Novikov.WallSurgery.Odd.LagrangianCells
public import Novikov.WallSurgery.Odd.LagrangianTotal
public import Novikov.WallSurgery.Odd.LagrangianExteriorExcision
public import Novikov.WallSurgery.Odd.LagrangianExteriorCochains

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

def thickCover : Set (Cover U P.map) :=
  Cover.base U P.map ⁻¹' ((manifoldModel (2 * k + 1)).boundary P.manifold ∪
    tubeRegion (tubeInBase P f) (closedBall 0 1))

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem isOpenEmbedding_tubeInBase (hf : P.IsTubeSystem f) (i : ι) :
    IsOpenEmbedding (tubeInBase P f i) :=
  (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem disjoint_tubeInBase_boundary (hf : P.IsTubeSystem f) (i : ι) :
    Disjoint (range (tubeInBase P f i)) ((manifoldModel (2 * k + 1)).boundary P.manifold) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ h
  exact (manifoldModel (2 * k + 1)).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
    ((hf.framed i).isInteriorPoint p) h

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem isCollaredManifold_manifoldBoundary :
    IsCollaredManifold (2 * k) ((manifoldModel (2 * k + 1)).boundary P.manifold) := by
  obtain ⟨B, ⟨β⟩⟩ := Novikov.WallSurgery.Normal.exists_boundaryManifold P.manifold
  rw [← β.range_eq]
  exact isCollaredManifold_range_boundaryParametrization β

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem pairIso_tubes (hf : P.IsTubeSystem f) {E : Type*} [TopologicalSpace E]
    (p : C(E, P.manifold)) (hp : IsCoveringMap p) (q : ℕ) :
    PairIso ℤ (p ⁻¹' (tubeExterior (tubeInBase P f) ∩
        ((manifoldModel (2 * k + 1)).boundary P.manifold ∪
          tubeRegion (tubeInBase P f) (closedBall 0 1))))
      (p ⁻¹' tubeExterior (tubeInBase P f))
      (p ⁻¹' ((manifoldModel (2 * k + 1)).boundary P.manifold ∪
        tubeRegion (tubeInBase P f) (closedBall 0 1))) univ q :=
  pairIso_exterior (tubeInBase P f) (isOpenEmbedding_tubeInBase P f hf) hf.disjoint
    (isCollaredManifold_manifoldBoundary P) (disjoint_tubeInBase_boundary P f hf) p hp q

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem exteriorBoundary_eq (D : Set P.manifold) :
    exteriorBoundary D (tubeInBase P f) =
      Subtype.val ⁻¹' (D ∪ tubeRegion (tubeInBase P f) (closedBall 0 1)) := by
  ext x
  have h := notMem_exteriorBoundary_iff (tubeInBase P f) D x
  rw [← not_iff_not, h, ← not_or]
  rfl

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_exterior_fundamentalChain (hk : 2 ≤ k) (hf : P.IsTubeSystem f) :
    ∃ z₀ : Chains ℤ (tubeExterior (tubeInBase P f)) (2 * k + 1),
      IsFundamentalChain (exteriorBoundary ((manifoldModel (2 * k + 1)).boundary P.manifold)
        (tubeInBase P f)) (2 * k) z₀ ∧
      ∃ a : Chains ℤ P.manifold (2 * k + 1 + 1),
        push ℤ (Cover.base U P.map) (2 * k + 1) P.degreeOne.chain -
          push ℤ (Chains.inclusion (tubeExterior (tubeInBase P f))) (2 * k + 1) z₀ -
            boundary ℤ (2 * k + 1) a ∈
          supportedIn ℤ ((manifoldModel (2 * k + 1)).boundary P.manifold ∪
            tubeRegion (tubeInBase P f) (closedBall 0 1)) (2 * k + 1) := by
  have hfund := isFundamentalChain_base_chain P hk
  set D := (manifoldModel (2 * k + 1)).boundary P.manifold with hD
  set g := tubeInBase P f with hg
  set K := D ∪ tubeRegion g (closedBall 0 1) with hK
  set W := tubeExterior g with hW
  set zM := push ℤ (Cover.base U P.map) (2 * k + 1) P.degreeOne.chain with hzM
  have hid : IsCoveringMap (ContinuousMap.id P.manifold) := by
    let := trivialDeck P.manifold
    have : ContinuousConstSMul PUnit.{1} P.manifold := ⟨fun _ => continuous_id⟩
    exact (trivialDeck_covering P.manifold).isCoveringMap
  have hexc : PairIso ℤ (W ∩ K) W K univ (2 * k + 1) := by
    exact pairIso_tubes P f hf (ContinuousMap.id P.manifold) hid (2 * k + 1)
  have hzMc : zM ∈ relCycles ℤ K univ (2 * k + 1) :=
    ⟨mem_supportedIn_univ _, supportedComplex_mono subset_union_left _ hfund.boundary_mem⟩
  obtain ⟨z', hz', a, -, ha⟩ := hexc.surj zM hzMc
  obtain ⟨z₀, hz₀⟩ := exists_chain_of_mem_supportedIn W hz'.1
  refine ⟨z₀, ⟨?_, fun x hx => ?_⟩, a, by rwa [hz₀]⟩
  · have h : push ℤ (Chains.inclusion W) (2 * k) (boundary ℤ (2 * k) z₀) ∈
        supportedIn ℤ (W ∩ K) (2 * k) := by
      rw [push_boundary, hz₀]
      exact hz'.2
    have h2 := supportedIn_preimage ℤ (Chains.inclusion W) IsEmbedding.subtypeVal _ h
    rw [exteriorBoundary_eq]
    exact supportedComplex_mono (fun y hy => hy.2) _ h2
  · rw [exteriorBoundary_eq] at hx
    have hxK : x.1 ∉ K := hx
    have hsub : K ⊆ ({x.1}ᶜ : Set P.manifold) := fun y hy h =>
      hxK (by rwa [mem_singleton_iff.1 h] at hy)
    have h1 : IsLocalGenerator (2 * k + 1) x.1 z' := by
      refine localGenerator_congr ?_ (hfund.isLocalGenerator x.1 fun h => hxK (Or.inl h))
      refine Submodule.mem_sup.2 ⟨boundary ℤ (2 * k + 1) (-a), LinearMap.mem_range_self _ _,
        -(zM - z' - boundary ℤ (2 * k + 1) a),
        neg_mem (supportedComplex_mono hsub _ ha), ?_⟩
      rw [map_neg]
      abel
    set B : Set W := Subtype.val ⁻¹' Kᶜ with hB
    have hBo : IsOpen B := by
      refine (IsClosed.preimage continuous_subtype_val ?_).isOpen_compl
      exact (isCollaredManifold_manifoldBoundary P).exists_collar.2.union
        (isCompact_tubeRegion g (isCompact_closedBall _ _)).isClosed
    have hxB : x ∈ B := hxK
    have hz₀c : z₀ ∈ relCycles ℤ ({x}ᶜ : Set W) (B ∪ {x}ᶜ) (2 * k + 1) := by
      refine ⟨?_, ?_⟩
      · have e : B ∪ ({x}ᶜ : Set W) = univ := eq_univ_of_forall fun y => by
          by_cases h : y = x
          · exact Or.inl (h ▸ hxB)
          · exact Or.inr h
        rw [e]
        exact mem_supportedIn_univ _
      · have h : push ℤ (Chains.inclusion W) (2 * k) (boundary ℤ (2 * k) z₀) ∈
            supportedIn ℤ ({x.1}ᶜ : Set P.manifold) (2 * k) := by
          rw [push_boundary, hz₀]
          exact supportedComplex_mono (inter_subset_right.trans hsub) _ hz'.2
        have h2 := supportedIn_preimage ℤ (Chains.inclusion W) IsEmbedding.subtypeVal _ h
        exact supportedComplex_mono (show Subtype.val ⁻¹' ({x.1}ᶜ : Set P.manifold) ⊆ ({x}ᶜ : Set W)
          from fun y hy h => hy (congrArg Subtype.val h)) _ h2
    obtain ⟨z₁, hz₁, b, -, hb⟩ :=
      (pairIso_of_excision (R := ℤ) (q := 2 * k + 1) hBo
        (isOpen_compl_singleton (x := x))).surj z₀ hz₀c
    obtain ⟨z₂, hz₂⟩ := exists_chain_of_mem_supportedIn B hz₁.1
    set j : C(B, W) := Chains.inclusion B with hj
    have hjo : IsOpenEmbedding j := hBo.isOpenEmbedding_subtypeVal
    have hjm : IsOpenEmbedding ((Chains.inclusion W).comp j) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      have e : range ((Chains.inclusion W).comp j) = Kᶜ := by
        ext y
        constructor
        · rintro ⟨b', rfl⟩
          exact b'.2
        · intro hy
          have hyW : y ∈ W := fun h => hy (Or.inr (by
            obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
            exact mem_iUnion.2 ⟨i, p, ⟨hp.1, ball_subset_closedBall hp.2⟩, e⟩))
          exact ⟨⟨⟨y, hyW⟩, hy⟩, rfl⟩
      rw [e]
      exact ((isCollaredManifold_manifoldBoundary P).exists_collar.2.union
        (isCompact_tubeRegion g (isCompact_closedBall _ _)).isClosed).isOpen_compl
    set x₂ : B := ⟨x, hxB⟩ with hx₂
    have hz₂c : (supportedComplex ℤ ({x₂}ᶜ : Set B)).projection.f (2 * k + 1) z₂ ∈
        (Relative.complex ℤ ({x₂}ᶜ : Set B)).cycles (2 * k + 1) := by
      refine (Subcomplex.projection_mem_cycles _).2 ?_
      have h : push ℤ j (2 * k) (boundary ℤ (2 * k) z₂) ∈ supportedIn ℤ ({x}ᶜ : Set W) (2 * k) := by
        rw [push_boundary, hz₂]
        exact supportedComplex_mono inter_subset_left _ hz₁.2
      have h2 := supportedIn_preimage ℤ j IsEmbedding.subtypeVal _ h
      exact supportedComplex_mono (show j ⁻¹' ({x}ᶜ : Set W) ⊆ ({x₂}ᶜ : Set B)
        from fun y hy h => hy (congrArg j h)) _ h2
    have h3 : IsLocalGenerator (2 * k + 1) x.1
        (push ℤ ((Chains.inclusion W).comp j) (2 * k + 1) z₂) := by
      refine localGenerator_congr ?_ h1
      rw [← push_comp, hz₂, ← hz₀]
      refine Submodule.mem_sup.2 ⟨boundary ℤ (2 * k + 1)
          (-push ℤ (Chains.inclusion W) (2 * k + 1 + 1) b), LinearMap.mem_range_self _ _,
        -push ℤ (Chains.inclusion W) (2 * k + 1) (z₀ - z₁ - boundary ℤ (2 * k + 1) b),
        neg_mem (push_supportedIn ℤ (Chains.inclusion W) (show MapsTo (Chains.inclusion W)
          ({x}ᶜ : Set W) ({x.1}ᶜ : Set P.manifold) from fun y hy h => hy (Subtype.ext h)) _ hb), ?_⟩
      rw [map_neg, map_sub, map_sub, push_boundary]
      abel
    have h4 : IsLocalGenerator (2 * k + 1) x₂ z₂ :=
      (localGenerator_push hjm (x := x₂) hz₂c).2 h3
    have h5 : IsLocalGenerator (2 * k + 1) x (push ℤ j (2 * k + 1) z₂) :=
      (localGenerator_push hjo (x := x₂) hz₂c).1 h4
    refine localGenerator_congr ?_ h5
    rw [hz₂]
    exact Submodule.mem_sup.2 ⟨boundary ℤ (2 * k + 1) b, LinearMap.mem_range_self _ _,
      z₀ - z₁ - boundary ℤ (2 * k + 1) b, hb, by abel⟩

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem groupCap_exterior {hbase : IsQuotientCoveringMap (Cover.base U P.map) π}
    (z₀ : Chains ℤ (tubeExterior (tubeInBase P f)) (2 * k + 1))
    (z₁ : Chains ℤ (invariantPart hbase (tubeExterior (tubeInBase P f))) (2 * k + 1))
    (hz₁ : push ℤ (restrictCover hbase (tubeExterior (tubeInBase P f))) (2 * k + 1) z₁ = z₀)
    (a : Chains ℤ P.manifold (2 * k + 1 + 1)) (p q : ℕ) (h : p + q = 2 * k + 1)
    {θ : Chains ℤ (Cover U P.map) q →ₗ[ℤ] Λ} (hθ : IsEquivariantCochain θ)
    (hθc : θ ∘ₗ boundary ℤ q = 0) :
    groupCapAt ℤ π p q (2 * k + 1) h θ P.degreeOne.chain =
      push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) p
          (groupCapAt ℤ π p q (2 * k + 1) h
            (θ ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) q) z₁) +
        boundary ℤ p (baseCap hbase (p + 1) q (2 * k + 1 + 1) (by omega) θ a) +
        baseCap hbase p q (2 * k + 1) h θ
          (push ℤ (Cover.base U P.map) (2 * k + 1) P.degreeOne.chain -
            push ℤ (Chains.inclusion (tubeExterior (tubeInBase P f))) (2 * k + 1) z₀ -
              boundary ℤ (2 * k + 1) a) := by
  have h1 : baseCap hbase p q (2 * k + 1) h θ
      (push ℤ (Chains.inclusion (tubeExterior (tubeInBase P f))) (2 * k + 1) z₀) =
      push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) p
        (groupCapAt ℤ π p q (2 * k + 1) h (θ ∘ₗ push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) q) z₁) := by
    have e : push ℤ (Chains.inclusion (tubeExterior (tubeInBase P f))) (2 * k + 1) z₀ =
        push ℤ (Cover.base U P.map) (2 * k + 1) (push ℤ (inclTop hbase (tubeExterior (tubeInBase P f))) (2 * k + 1) z₁) := by
      rw [← hz₁, push_comp, push_comp]
      rfl
    rw [e, baseCap_push hbase h hθ, groupCapAt_natural (inclTop hbase (tubeExterior (tubeInBase P f))) (fun _ _ => rfl)]
  have h2 : baseCap hbase p q (2 * k + 1) h θ (boundary ℤ (2 * k + 1) a) =
      boundary ℤ p (baseCap hbase (p + 1) q (2 * k + 1 + 1) (by omega) θ a) := by
    have h3 := baseCap_boundary_succ hbase h hθ a
    rw [hθc, baseCap_zero, smul_zero, add_zero] at h3
    exact h3.symm
  rw [map_sub, map_sub, h1, h2, baseCap_push hbase h hθ]
  abel

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem coreChain_mem_thickCover (i : ι) :
    (toEquivariant π (Cover U P.map) k).symm (coreChain P f i) ∈
      supportedIn ℤ (thickCover P f) k := by
  change push ℤ (f i) k (push ℤ (coreSphere k) k (sphereChain k)) ∈
    supportedIn ℤ (thickCover P f) k
  rw [push_comp]
  refine push_supportedIn ℤ ((f i).comp (coreSphere k)) (A := univ) (fun x _ => Or.inr ?_) k
    (mem_supportedIn_univ _)
  exact mem_iUnion.2 ⟨i, (x, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, rfl⟩

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem smul_mem_thickCover (g : π) (x : Cover U P.map) (hx : x ∈ thickCover P f) :
    g • x ∈ thickCover P f := hx

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem mem_boundaries_sup_thickCover
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    (c : Chains ℤ (Cover U P.map) k) (hc : c ∈ (singularComplex ℤ (Cover U P.map)).cycles k)
    (b : Chains ℤ U.space (k + 1))
    (hb : push ℤ (Cover.map U P.map) k c = boundary ℤ k b) :
    c ∈ LinearMap.range (boundary ℤ k) ⊔ supportedIn ℤ (thickCover P f) k := by
  set C := singularComplex ℤ (Cover U P.map) with hC
  let Good : Homology ℤ (Cover U P.map) k → Prop := fun h =>
    ∃ c' : Chains ℤ (Cover U P.map) k, ∃ hc' : c' ∈ C.cycles k,
      c' ∈ supportedIn ℤ (thickCover P f) k ∧ C.cycleClass c' hc' = h
  have hadd : ∀ x y, Good x → Good y → Good (x + y) := by
    rintro _ _ ⟨c₁, h₁, s₁, rfl⟩ ⟨c₂, h₂, s₂, rfl⟩
    exact ⟨c₁ + c₂, add_mem h₁ h₂, add_mem s₁ s₂, rfl⟩
  have hzero : Good 0 := ⟨0, zero_mem _, zero_mem _, map_zero (C.cycles k).toAddSubgroup.subtype
    |> fun _ => by
      exact (C.cycleClass_eq_zero_iff (zero_mem _)).2 ⟨0, map_zero _⟩⟩
  have hsmul : ∀ (n : ℤ) x, Good x → Good (n • x) := by
    rintro n _ ⟨c₁, h₁, s₁, rfl⟩
    exact ⟨n • c₁, (C.cycles k).toAddSubgroup.zsmul_mem h₁ n,
      (supportedIn ℤ (thickCover P f) k).toAddSubgroup.zsmul_mem s₁ n,
      map_zsmul (C.boundariesInCycles k).mkQ n ⟨c₁, h₁⟩⟩
  have htr : ∀ (g : π) x, Good x → Good (deckAction U P.map k g x) := by
    rintro g _ ⟨c₁, h₁, s₁, rfl⟩
    refine ⟨push ℤ (translate π g) k c₁, (inducedMap ℤ (translate π g)).maps_cycles h₁,
      push_supportedIn ℤ (translate π g) (fun x hx => smul_mem_thickCover P f g x hx) k s₁, ?_⟩
    exact (ChainMap.homologyMap_cycleClass (inducedMap ℤ (translate π g)) h₁).symm
  have hmem : C.cycleClass c hc ∈ surgeryKernel w U P.map k := by
    change (inducedMap ℤ (Cover.map U P.map)).homologyMap k (C.cycleClass c hc) = 0
    refine (ChainMap.homologyMap_cycleClass _ hc).trans ?_
    exact ((singularComplex ℤ U.space).cycleClass_eq_zero_iff _).2 ⟨b, hb.symm⟩
  have hgood : ∀ x ∈ surgeryKernel w U P.map k, ∀ g : π, Good (deckAction U P.map k g x) := by
    intro x hx
    rw [hs] at hx
    refine Submodule.span_induction (p := fun y _ => ∀ g : π, Good (deckAction U P.map k g y))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩ g
      refine htr g _ ?_
      refine ⟨(toEquivariant π (Cover U P.map) k).symm (coreChain P f i),
        ?_, coreChain_mem_thickCover P f i, ?_⟩
      · change push ℤ (f i) k (push ℤ (coreSphere k) k (sphereChain k)) ∈ C.cycles k
        rw [push_comp]
        exact (inducedMap ℤ ((f i).comp (coreSphere k))).maps_cycles (sphereChain_spec k).1
      · unfold coreClass sphereImage
        rw [map_sphereClass_eq_cycleClass]
        congr 1
        exact push_comp ℤ (coreSphere k) (f i) k (sphereChain k)
    · intro g
      rw [map_zero]
      exact hzero
    · intro x y _ _ hx hy g
      rw [map_add]
      exact hadd _ _ (hx g) (hy g)
    · intro a y _ hy g
      obtain ⟨r, rfl⟩ := (inversion w).surjective a
      induction r using MonoidAlgebra.induction_linear generalizing g with
      | zero =>
        rw [map_zero, zero_smul, map_zero]
        exact hzero
      | add r s hr hs' =>
        rw [map_add, add_smul, map_add]
        exact hadd _ _ (hr g) (hs' g)
      | single p n =>
        have h1 : (MonoidAlgebra.single p n : Λ) = n • MonoidAlgebra.single p 1 := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have h2 : inversion w (MonoidAlgebra.single p 1) • y = deckAction U P.map k p y := by
          rw [inversion_single]
          change (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U P.map) k))ᵐᵒᵖ π _
            (MonoidAlgebra.single p⁻¹ 1)).unop y = _
          rw [MonoidAlgebra.lift_single, one_smul]
          change deckAction U P.map k (p⁻¹)⁻¹ y = _
          rw [inv_inv]
        have h3 : inversion w (MonoidAlgebra.single p n) • y = n • deckAction U P.map k p y := by
          rw [h1, map_zsmul, smul_assoc, h2]
        rw [h3, map_zsmul]
        refine hsmul _ _ ?_
        have e : deckAction U P.map k g (deckAction U P.map k p y) =
            deckAction U P.map k (g * p) y := by
          rw [map_mul]
          rfl
        rw [e]
        exact hy _
  obtain ⟨c', hc', s', e⟩ := hgood _ hmem 1
  rw [map_one] at e
  change C.cycleClass c' hc' = C.cycleClass c hc at e
  obtain ⟨v, hv⟩ : ∃ v : Chains ℤ (Cover U P.map) (k + 1), boundary ℤ k v = c' - c :=
    (C.cycleClass_eq_iff hc' hc).1 e
  refine Submodule.mem_sup.2 ⟨boundary ℤ k (-v), LinearMap.mem_range_self _ _, c', s', ?_⟩
  rw [map_neg, hv]
  abel

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem exists_tube_primitive [Finite ι] (hf : P.IsTubeSystem f)
    (hbase : IsQuotientCoveringMap (Cover.base U P.map) π) (m : ℕ) (hm : k = m + 2)
    {α : Chains ℤ (Cover U P.map) (m + 2) →ₗ[ℤ] Λ} (hα : IsEquivariantCochain α)
    (hαc : α ∘ₗ boundary ℤ (m + 2) = 0)
    (hαB : ∀ c ∈ supportedIn ℤ (boundaryCover P) (m + 2), α c = 0)
    (hcore : ∀ i, α (push ℤ ((f i).comp (coreSphere k)) (m + 2)
      (show Chains ℤ (HandleSphere (k + 1)) (m + 2) from hm ▸ sphereChain k)) = 0) :
    ∃ β : Chains ℤ (Cover U P.map) (m + 1) →ₗ[ℤ] Λ, IsEquivariantCochain β ∧
      (∀ c ∈ supportedIn ℤ (boundaryCover P) (m + 1), β c = 0) ∧
        ∀ c ∈ supportedIn ℤ (thickCover P f) (m + 2), α c = β (boundary ℤ (m + 1) c) := by
  subst hm
  set T := HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)) with hT
  have hfree : ∀ (g : π) (x : Cover U P.map), g • x = x → g = 1 := fun g x h =>
    U.eq_one_of_smul_eq g x.1.2 (congrArg (fun y : Cover U P.map => y.1.2) h)
  have hsphere : PathConnectedSpace (HandleSphere (m + 2 + 1)) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 2 + 1)
  let pr : C(T, HandleSphere (m + 2 + 1)) := ⟨Prod.fst, continuous_fst⟩
  have hcp : ((coreSphere (m + 2)).comp pr).Homotopic (ContinuousMap.id T) := by
    refine ⟨{
      toFun := fun x =>
        ((show HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)) from x.2).1,
          (x.1 : ℝ) •
            (show HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)) from x.2).2)
      continuous_toFun := by
        change Continuous fun x : unitInterval ×
          (HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1))) =>
            (x.2.1, (x.1 : ℝ) • x.2.2)
        fun_prop
      map_zero_left := fun x => Prod.ext rfl ?_
      map_one_left := fun x => Prod.ext rfl ?_ }⟩
    · change (0 : ℝ) • x.2 = 0
      exact zero_smul ℝ _
    · change (1 : ℝ) • x.2 = x.2
      exact one_smul ℝ _
  have hprinv : ∀ n (x : Homology ℤ T n),
      Homology.map ℤ (coreSphere (m + 2)) n (Homology.map ℤ pr n x) = x := by
    intro n x
    have h := LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ hcp n) x
    rw [Homology.map_comp, Homology.map_id] at h
    exact h
  have hH : ∀ j, 0 < j → j ≤ m + 1 → Subsingleton (Homology ℤ T j) := by
    intro j h0 hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have : Subsingleton (Homology ℤ (HandleSphere (m + 2 + 1)) (i + 1)) :=
      Novikov.HomotopySphere.subsingleton_homology_sphere (m + 1) i (by omega)
    refine ⟨fun x y => ?_⟩
    rw [← hprinv _ x, ← hprinv _ y, Subsingleton.elim (Homology.map ℤ pr (i + 1) x)
      (Homology.map ℤ pr (i + 1) y)]
  have hcyc : ∀ i (c : Chains ℤ T (m + 2)), boundary ℤ (m + 1) c = 0 →
      α (push ℤ (f i) (m + 2) c) = 0 := by
    intro i c hc
    have hcc : c ∈ (singularComplex ℤ T).cycles (m + 2) :=
      (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 hc
    set c₀ := push ℤ pr (m + 2) c with hc₀
    have hc₀c : c₀ ∈ (singularComplex ℤ (HandleSphere (m + 2 + 1))).cycles (m + 2) :=
      (inducedMap ℤ pr).maps_cycles hcc
    obtain ⟨n, hn⟩ := exists_zsmul_sphereClass_of_pos (k := m + 2) (by omega)
      ((singularComplex ℤ _).cycleClass c₀ hc₀c)
    obtain ⟨hsc, hse⟩ := sphereChain_spec (m + 2)
    have h1 : (singularComplex ℤ _).cycleClass c₀ hc₀c =
        (singularComplex ℤ _).cycleClass (n • sphereChain (m + 2))
          (((singularComplex ℤ (HandleSphere (m + 2 + 1))).cycles (m + 2)).toAddSubgroup.zsmul_mem
            hsc n) := by
      rw [hn, ← hse]
      exact (map_zsmul ((singularComplex ℤ (HandleSphere (m + 2 + 1))).boundariesInCycles
        (m + 2)).mkQ n ⟨_, hsc⟩).symm
    obtain ⟨b, hb⟩ : ∃ b : Chains ℤ (HandleSphere (m + 2 + 1)) (m + 2 + 1),
        boundary ℤ (m + 2) b = c₀ - n • sphereChain (m + 2) :=
      ((singularComplex ℤ _).cycleClass_eq_iff _ _).1 h1
    have h2 : (singularComplex ℤ T).cycleClass (push ℤ (coreSphere (m + 2)) (m + 2) c₀)
        ((inducedMap ℤ (coreSphere (m + 2))).maps_cycles hc₀c) =
        (singularComplex ℤ T).cycleClass c hcc := by
      refine (ChainMap.homologyMap_cycleClass (inducedMap ℤ (coreSphere (m + 2))) hc₀c).symm.trans ?_
      rw [← hprinv _ ((singularComplex ℤ T).cycleClass c hcc)]
      exact congrArg _ (ChainMap.homologyMap_cycleClass (inducedMap ℤ pr) hcc).symm
    obtain ⟨b', hb'⟩ : ∃ b' : Chains ℤ T (m + 2 + 1),
        boundary ℤ (m + 2) b' = push ℤ (coreSphere (m + 2)) (m + 2) c₀ - c :=
      ((singularComplex ℤ T).cycleClass_eq_iff _ _).1 h2
    have e : c = push ℤ (coreSphere (m + 2)) (m + 2) (n • sphereChain (m + 2)) +
        boundary ℤ (m + 2) (push ℤ (coreSphere (m + 2)) (m + 2 + 1) b - b') := by
      rw [map_sub, ← push_boundary, hb, hb', map_sub]
      abel
    have hbd : ∀ x : Chains ℤ (Cover U P.map) (m + 2 + 1), α (boundary ℤ (m + 2) x) = 0 :=
      fun x => LinearMap.congr_fun hαc x
    have hco : α (push ℤ (f i) (m + 2) (push ℤ (coreSphere (m + 2)) (m + 2) (sphereChain (m + 2)))) =
        0 := by
      rw [push_comp]
      exact hcore i
    rw [e, map_add, map_add, push_boundary, hbd, add_zero, map_zsmul, map_zsmul, map_zsmul, hco,
      smul_zero]
  have hβi : ∀ i, ∃ β : Chains ℤ T (m + 1) →ₗ[ℤ] Λ,
      α ∘ₗ push ℤ (f i) (m + 2) = β ∘ₗ boundary ℤ (m + 1) := fun i =>
    exists_comp_boundary_of_cycles (m + 1) hH _ (hcyc i)
  choose βi hβi using hβi
  have huniq : ∀ (n : ℕ) (g g' : π) (i i' : ι) (τ τ' : SingularSimplex T n),
      (translate π g).comp ((f i).comp τ) = (translate π g').comp ((f i').comp τ') →
      g = g' ∧ i = i' ∧ τ = τ' := by
    intro n g g' i i' τ τ' h
    have hb : ∀ t, tubeInBase P f i (τ t) = tubeInBase P f i' (τ' t) := fun t => by
      have := congrArg (Cover.base U P.map) (DFunLike.congr_fun h t)
      exact this
    have hi : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (hf.disjoint hne) (mem_range_self (τ (vertex 0)))
        ⟨τ' (vertex 0), (hb (vertex 0)).symm⟩
    subst hi
    have hτ : τ = τ' := ContinuousMap.ext fun t =>
      (isOpenEmbedding_tubeInBase P f hf i).injective (hb t)
    subst hτ
    have h0 := DFunLike.congr_fun h (vertex 0)
    change g • f i (τ (vertex 0)) = g' • f i (τ (vertex 0)) at h0
    have h1 : (g'⁻¹ * g) • f i (τ (vertex 0)) = f i (τ (vertex 0)) := by
      rw [mul_smul, h0, inv_smul_smul]
    exact ⟨(inv_mul_eq_one.1 (hfree _ _ h1)).symm, rfl, rfl⟩
  classical
  let β : Chains ℤ (Cover U P.map) (m + 1) →ₗ[ℤ] Λ := linearExtend fun σ =>
    if h : ∃ x : π × ι × SingularSimplex T (m + 1),
        (translate π x.1).comp ((f x.2.1).comp x.2.2) = σ then
      MonoidAlgebra.single h.choose.1 1 * βi h.choose.2.1 (generator h.choose.2.2) else 0
  have hβ : ∀ (g : π) (i : ι) (τ : SingularSimplex T (m + 1)),
      β (generator ((translate π g).comp ((f i).comp τ))) =
        MonoidAlgebra.single g 1 * βi i (generator τ) := by
    intro g i τ
    have h : ∃ x : π × ι × SingularSimplex T (m + 1),
        (translate π x.1).comp ((f x.2.1).comp x.2.2) = (translate π g).comp ((f i).comp τ) :=
      ⟨(g, i, τ), rfl⟩
    simp only [β, linearExtend_generator]
    rw [dite_eq_left h]
    obtain ⟨h1, h2, h3⟩ := huniq _ _ _ _ _ _ _ h.choose_spec
    rw [h1, h2, h3]
  have hβ0 : ∀ σ : SingularSimplex (Cover U P.map) (m + 1),
      (¬∃ x : π × ι × SingularSimplex T (m + 1),
        (translate π x.1).comp ((f x.2.1).comp x.2.2) = σ) → β (generator σ) = 0 := by
    intro σ h
    simp only [β, linearExtend_generator]
    exact dite_eq_right h
  have hβB : ∀ c ∈ supportedIn ℤ (boundaryCover P) (m + 1), β c = 0 := by
    intro c hc
    have hle : supportedIn ℤ (boundaryCover P) (m + 1) ≤ LinearMap.ker β := by
      refine supported_le fun σ hσ => ?_
      rw [LinearMap.mem_ker]
      refine hβ0 σ ?_
      rintro ⟨⟨g, i, τ⟩, rfl⟩
      exact Set.disjoint_left.1 (disjoint_tubeInBase_boundary P f hf i)
        (mem_range_self (τ (vertex 0))) (hσ (vertex 0))
    exact hle hc
  refine ⟨β, fun g c => ?_, hβB, fun c hc => ?_⟩
  · refine DFunLike.congr_fun (show β.comp (push ℤ (translate π g) (m + 1)) =
      (LinearMap.mulLeft ℤ (MonoidAlgebra.single g (1 : ℤ))).comp β from hom_ext fun σ => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, LinearMap.mulLeft_apply]
    by_cases h : ∃ x : π × ι × SingularSimplex T (m + 1),
        (translate π x.1).comp ((f x.2.1).comp x.2.2) = σ
    · obtain ⟨⟨p, i, τ⟩, rfl⟩ := h
      rw [← ContinuousMap.comp_assoc, translate_comp, hβ, hβ, ← mul_assoc,
        MonoidAlgebra.single_mul_single, mul_one]
    · rw [hβ0 σ h, mul_zero, hβ0]
      rintro ⟨⟨p, i, τ⟩, e⟩
      refine h ⟨(g⁻¹ * p, i, τ), ?_⟩
      change (translate π (g⁻¹ * p)).comp ((f i).comp τ) = σ
      rw [← translate_comp, ContinuousMap.comp_assoc, e, ← ContinuousMap.comp_assoc,
        translate_comp, inv_mul_cancel]
      exact ContinuousMap.ext fun t => one_smul π (σ t)
  · have hle : supportedIn ℤ (thickCover P f) (m + 2) ≤
        LinearMap.ker (α - β ∘ₗ boundary ℤ (m + 1)) := by
      refine supported_le fun σ hσ => ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
      set D := (manifoldModel (2 * (m + 2) + 1)).boundary P.manifold with hD
      set τ₀ : C(Simplex (m + 2), P.manifold) := (Cover.base U P.map).comp σ with hτ₀
      set K : Option ι → Set P.manifold := fun o =>
        o.elim D fun i => tubeInBase P f i '' (univ ×ˢ closedBall 0 1) with hK
      have hKc : ∀ o, IsClosed (K o) := by
        rintro (_ | i)
        · exact (isCollaredManifold_manifoldBoundary P).exists_collar.2
        · exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
            (tubeInBase P f i).continuous).isClosed
      have hKd : Pairwise (Disjoint on K) := by
        rintro (_ | i) (_ | j) hne
        · exact absurd rfl hne
        · exact ((disjoint_tubeInBase_boundary P f hf j).mono_left (image_subset_range _ _)).symm
        · exact (disjoint_tubeInBase_boundary P f hf i).mono_left (image_subset_range _ _)
        · exact (hf.disjoint fun h => hne (congrArg some h)).mono (image_subset_range _ _)
            (image_subset_range _ _)
      have hcover : ∀ t, ∃ o, τ₀ t ∈ K o := by
        intro t
        rcases hσ t with h | h
        · exact ⟨none, h⟩
        · obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 h
          exact ⟨some i, x, hx, e⟩
      obtain ⟨o, ho⟩ := hcover (vertex 0)
      have hall : ∀ t, τ₀ t ∈ K o := by
        have hclopen : IsClopen (τ₀ ⁻¹' K o) := by
          refine ⟨(hKc o).preimage τ₀.continuous, ?_⟩
          have e : τ₀ ⁻¹' K o = (⋃ o' ∈ ({o}ᶜ : Set (Option ι)), τ₀ ⁻¹' K o')ᶜ := by
            ext t
            constructor
            · intro ht h
              obtain ⟨o', ho', ht'⟩ := mem_iUnion₂.1 h
              exact Set.disjoint_left.1 (hKd (Ne.symm ho')) ht ht'
            · intro ht
              obtain ⟨o', ho'⟩ := hcover t
              by_cases h : o' = o
              · exact h ▸ ho'
              · exact absurd (mem_iUnion₂.2 ⟨o', h, ho'⟩) ht
          rw [e, isOpen_compl_iff]
          exact (Set.toFinite _).isClosed_biUnion fun o' _ => (hKc o').preimage τ₀.continuous
        have h := hclopen.eq_univ ⟨vertex 0, ho⟩
        exact fun t => (h.symm ▸ mem_univ t : t ∈ τ₀ ⁻¹' K o)
      rcases o with _ | i
      · have hσB : (generator σ : Chains ℤ (Cover U P.map) (m + 2)) ∈
            supportedIn ℤ (boundaryCover P) (m + 2) := generator_mem_supported hall
        rw [hαB _ hσB]
        exact (hβB _ (by exact (supportedComplex ℤ (boundaryCover P)).d_mem hσB)).symm
      · have hτe := (isOpenEmbedding_tubeInBase P f hf i).isEmbedding
        have hr : ∀ t, τ₀ t ∈ range (tubeInBase P f i) := fun t =>
          image_subset_range _ _ (hall t)
        let τ : SingularSimplex T (m + 2) :=
          ⟨fun t => hτe.toHomeomorph.symm ⟨τ₀ t, hr t⟩,
            hτe.toHomeomorph.symm.continuous.comp (τ₀.continuous.subtype_mk hr)⟩
        have hτ : (tubeInBase P f i).comp τ = τ₀ := by
          refine ContinuousMap.ext fun t => ?_
          exact congrArg Subtype.val (hτe.toHomeomorph.apply_symm_apply ⟨τ₀ t, hr t⟩)
        obtain ⟨g, e⟩ := (comp_eq_iff_translate hbase
          (show (Cover.base U P.map).comp σ = (Cover.base U P.map).comp ((f i).comp τ) from
            hτ.symm))
        have h1 : α (generator σ) =
            MonoidAlgebra.single g 1 * βi i (boundary ℤ (m + 1) (generator τ)) := by
          rw [e, ← push_generator ℤ (translate π g), hα, ← push_generator ℤ (f i)]
          exact congrArg _ (LinearMap.congr_fun (hβi i) (generator τ))
        rw [h1, boundary_generator, boundary_generator, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, mul_smul_comm, e, ContinuousMap.comp_assoc,
          ContinuousMap.comp_assoc, hβ]
    have h := hle hc
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h

end

end Novikov.WallSurgery.Odd
