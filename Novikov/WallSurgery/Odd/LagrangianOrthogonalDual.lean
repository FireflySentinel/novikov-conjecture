module

public import Novikov.WallSurgery.Odd.LagrangianOrthogonal
public import Novikov.WallSurgery.Odd.LagrangianOrthogonalSupport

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
open Novikov.SmoothCobordism (HandleSphere)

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
theorem exists_cochain_of_exterior_functional (hk : 2 ≤ k)
    (hX : IsPoincarePair (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) (2 * k) z)
    (hf : P.IsTubeSystem f)
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k)
    (hcore : D.core = coreChain P f)
    (a : EquivariantChains π (coverExterior P f) k →ₗ[R] R)
    (b : EquivariantChains π U.space (k + 1) →ₗ[R] R)
    (hb : ∀ s : EquivariantChains π U.space (k + 1 + 1), b (chainBoundary (k + 1) s) = 0)
    (hab : ∀ s : EquivariantChains π (coverExterior P f) (k + 1),
      b (chainPush (coverExteriorMap P f) (coverExteriorMap_smul P f) (k + 1) s) =
        a (chainBoundary k s))
    (ha : ∀ c : EquivariantChains π (coverExterior P f) k,
      chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) k c ∈
          Novikov.WallSurgery.Odd.supportedChains (boundaryCover P) (smul_mem_boundaryCover P) k →
        a c = 0)
    (hbA : ∀ c : EquivariantChains π U.space (k + 1),
      (toEquivariant π U.space (k + 1)).symm c ∈ supportedIn ℤ (U.proj ⁻¹' (A : Set Y)) (k + 1) →
        b c = 0) :
    ∃ α : EquivariantChains π (Cover U P.map) k →ₗ[R] R,
      (∀ w ∈ exteriorChains P f (k + 1), α (chainBoundary k w) = 0) ∧
      (∀ c ∈ Novikov.WallSurgery.Odd.supportedChains (boundaryCover P)
        (smul_mem_boundaryCover P) k, α c = 0) ∧
      ∀ (m : EquivariantChains π (coverExterior P f) k)
        (y : EquivariantChains π U.space (k + 1)),
        chainBoundary k y = chainPush (Cover.map U P.map) (coverMap_smul P) k
          (chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) k m) →
        α (chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) k m) =
          a m - b y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let g := Cover.map U P.map
  obtain ⟨α₀, hα₀⟩ := exists_equivariant_extension (Cover.isQuotientCoveringMap_base U P.map)
    (removedTubes P f)ᶜ (j + 1) a
  let a₀ := underlyingCochain α₀
  let β₀ := underlyingCochain b
  have ha₀e := Novikov.WallSurgery.Even.underlyingCochain_equivariant α₀
  have hβ₀e := Novikov.WallSurgery.Even.underlyingCochain_equivariant b
  let τ : Chains ℤ (Cover U P.map) (j + 1 + 1) →ₗ[ℤ] R :=
    β₀ ∘ₗ push ℤ g (j + 1 + 1) - a₀ ∘ₗ boundary ℤ (j + 1)
  have hτe : IsEquivariantCochain τ := fun h c => by
    change β₀ (push ℤ g (j + 1 + 1) (push ℤ (translate π h) (j + 1 + 1) c)) -
      a₀ (boundary ℤ (j + 1) (push ℤ (translate π h) (j + 1 + 1) c)) =
      MonoidAlgebra.single h 1 *
        (β₀ (push ℤ g (j + 1 + 1) c) - a₀ (boundary ℤ (j + 1) c))
    rw [Novikov.WallSurgery.Even.push_translate_comm g (coverMap_smul P), ← push_boundary,
      hβ₀e, ha₀e, mul_sub]
  have hβ₀cl : β₀ ∘ₗ boundary ℤ (j + 1 + 1) = 0 := LinearMap.ext fun c => hb c
  have hτcl : τ ∘ₗ boundary ℤ (j + 1 + 1) = 0 := by
    refine LinearMap.ext fun c => ?_
    change β₀ (push ℤ g (j + 1 + 1) (boundary ℤ (j + 1 + 1) c)) -
      a₀ (boundary ℤ (j + 1) (boundary ℤ (j + 1 + 1) c)) = 0
    have h₁ : β₀ (boundary ℤ (j + 1 + 1) (push ℤ g (j + 1 + 1 + 1) c)) = 0 :=
      DFunLike.congr_fun hβ₀cl (push ℤ g (j + 1 + 1 + 1) c)
    have h₂ : boundary ℤ (j + 1) (boundary ℤ (j + 1 + 1) c) = 0 :=
      (singularComplex ℤ (Cover U P.map)).d_sq (j + 1) c
    rw [push_boundary, h₁, h₂, map_zero, sub_zero]
  have hτext : ∀ c ∈ supportedIn ℤ (exteriorCover P f) (j + 1 + 1), τ c = 0 := by
    intro c hc
    obtain ⟨c₀, hc₀⟩ := exists_chainPush_exteriorInclusion P f (j + 1 + 1) c hc
    have h₁ : chainPush g (coverMap_smul P) (j + 1 + 1) c =
        chainPush (coverExteriorMap P f) (coverExteriorMap_smul P f) (j + 1 + 1) c₀ := by
      rw [chainPush_exteriorMap, hc₀]
    have h₂ : chainBoundary (j + 1) c =
        chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) (j + 1)
          (chainBoundary (j + 1) c₀) := by
      rw [← hc₀]
      exact (Novikov.WallSurgery.Even.chainPush_boundary _ _ (j + 1) c₀).symm
    change b (chainPush g (coverMap_smul P) (j + 1 + 1) c) - α₀ (chainBoundary (j + 1) c) = 0
    rw [h₁, h₂, hab, hα₀, sub_self]
  have hbdext : boundaryCover P ⊆ exteriorCover P f := boundaryCover_subset_exteriorCover P f hf
  have hτB : ∀ c ∈ supportedIn ℤ (boundaryCover P) (j + 1 + 1), τ c = 0 := fun c hc =>
    hτext c (supportedComplex_mono hbdext _ hc)
  have ha₀B : ∀ c ∈ supportedIn ℤ (boundaryCover P) (j + 1), a₀ c = 0 := by
    intro c hc
    obtain ⟨c₀, hc₀⟩ := exists_chainPush_exteriorInclusion P f (j + 1) c
      (supportedComplex_mono hbdext _ hc)
    have h₁ : α₀ (chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f)
        (j + 1) c₀) = 0 := (hα₀ c₀).trans (ha c₀ (by rw [hc₀]; exact hc))
    rw [hc₀] at h₁
    exact h₁
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  set T : Set P.manifold := ⋃ i, tubeInBase P f i '' (univ ×ˢ closedBall 0 1) with hT
  have hTc : IsClosed T := by
    have : CompactSpace (HandleSphere (j + 1 + 1)) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        (tubeInBase P f i).continuous).isClosed
  have hU : IsOpen (range (tubeSheets P f)) := (isOpenEmbedding_tubeSheets hf).isOpen_range
  have hV : IsOpen (Cover.base U P.map ⁻¹' Tᶜ) :=
    hTc.isOpen_compl.preimage (Cover.base U P.map).continuous
  have hUV : range (tubeSheets P f) ∪ Cover.base U P.map ⁻¹' Tᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : Cover.base U P.map x ∈ T
    · obtain ⟨i, p, -, e⟩ := mem_iUnion.1 hx
      obtain ⟨h, hh⟩ := (Cover.isQuotientCoveringMap_base U P.map).apply_eq_iff_mem_orbit.1 e.symm
      exact Or.inl ⟨(((i, h), p.1), p.2), hh⟩
    · exact Or.inr hx
  have hU' : ∀ h : π, MapsTo (translate π h) (range (tubeSheets P f)) (range (tubeSheets P f)) := by
    rintro h _ ⟨⟨⟨⟨i, h'⟩, s⟩, v⟩, rfl⟩
    exact ⟨(((i, h * h'), s), v), mul_smul h h' (f i (s, v))⟩
  have hτV : ∀ c ∈ supportedIn ℤ (Cover.base U P.map ⁻¹' Tᶜ) (j + 1 + 1), τ c = 0 := by
    have hsub : Cover.base U P.map ⁻¹' Tᶜ ⊆ exteriorCover P f := by
      intro x hx h
      obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
      exact hx (mem_iUnion.2 ⟨i, p, ⟨hp.1, ball_subset_closedBall hp.2⟩, e⟩)
    exact fun c hc => hτext c (supportedComplex_mono hsub _ hc)
  have h2 : j + 1 + (j + 1 + 1) = 2 * (j + 1) + 1 := by omega
  obtain ⟨c, hc, b₁, hcb⟩ := exists_twistedCap_supported hU hV hUV hU' (j + 1) (j + 1 + 1)
    (2 * (j + 1)) h2 τ hτe hτcl hτV hτB P.degreeOne.chain P.degreeOne.boundary_chain
  have hcapc : twistedCap (1 : π →* ℤˣ) (j + 1) (j + 1 + 1) (2 * (j + 1) + 1) h2 τ
      P.degreeOne.chain ∈ (singularComplex ℤ (Cover U P.map)).cycles (j + 1) := by
    refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
    have h3 : j + (j + 1 + 1) = 2 * (j + 1) := by omega
    refine (Novikov.WallSurgery.Even.twistedCap_boundary (1 : π →* ℤˣ) j (j + 1 + 1)
      (2 * (j + 1)) h3 τ hτcl P.degreeOne.chain).trans ?_
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 P.degreeOne.boundary_chain
    rw [← hst, map_add,
      Novikov.WallSurgery.Even.twistedCap_eq_zero_of_supported (1 : π →* ℤˣ) (boundaryCover P)
        j (j + 1 + 1) (2 * (j + 1)) h3 τ hτB hs,
      Novikov.WallSurgery.Even.twistedCap_eq_zero_of_twistRelations (1 : π →* ℤˣ) j (j + 1 + 1)
        (2 * (j + 1)) h3 τ hτe ht, add_zero]
    rfl
  have hccyc : c ∈ (singularComplex ℤ (Cover U P.map)).cycles (j + 1) := by
    have e : c = twistedCap (1 : π →* ℤˣ) (j + 1) (j + 1 + 1) (2 * (j + 1) + 1) h2 τ
        P.degreeOne.chain - boundary ℤ (j + 1) b₁ := eq_sub_of_add_eq hcb.symm
    rw [e]
    exact sub_mem hcapc ((singularComplex ℤ (Cover U P.map)).d_sq j b₁)
  have hfill : ∀ i, ∃ y : Chains ℤ U.space (j + 1 + 1), boundary ℤ (j + 1) y =
      push ℤ g (j + 1) (push ℤ (f i) (j + 1) (push ℤ (coreSphere (j + 1)) (j + 1)
        (sphereChain (j + 1)))) := fun i => by
    refine ⟨D.filling i, (D.boundary_filling i).trans ?_⟩
    rw [hcore]
    rfl
  obtain ⟨e, he⟩ := push_sheet_cycle_mem_range P f (by omega) hf hfill hc hccyc
  let β : Novikov.LefschetzDuality.equivariantCocycles ℤ π (U.proj ⁻¹' (A : Set Y)) (j + 1 + 1) :=
    ⟨β₀, ⟨hβ₀e, fun x hx => hbA x hx⟩, hβ₀cl⟩
  let τc : Novikov.LefschetzDuality.equivariantCocycles ℤ π (boundaryCover P) (j + 1 + 1) :=
    ⟨τ, ⟨hτe, hτB⟩, hτcl⟩
  let β' := Novikov.WallSurgery.Even.cocyclePullback g (coverMap_smul P) (mapsTo_boundaryCover P)
    (j + 1 + 1) β
  have hclass : Novikov.LefschetzDuality.equivariantClass ℤ π β' =
      Novikov.LefschetzDuality.equivariantClass ℤ π τc := by
    refine (Submodule.Quotient.eq _).2 ?_
    refine ⟨a₀, ⟨ha₀e, ha₀B⟩, ?_⟩
    refine LinearMap.ext fun x => ?_
    change a₀ (boundary ℤ (j + 1) x) = β₀ (push ℤ g (j + 1 + 1) x) - τ x
    change _ = β₀ (push ℤ g (j + 1 + 1) x) -
      (β₀ (push ℤ g (j + 1 + 1) x) - a₀ (boundary ℤ (j + 1) x))
    rw [sub_sub_cancel]
  obtain ⟨DE, hDE⟩ := (isCapDuality_total P hk).relative (j + 1) (j + 1 + 1) h2
  obtain ⟨hcβ, hDβ⟩ := hDE β'
  obtain ⟨hcτ, hDτ⟩ := hDE τc
  have hcl : (singularComplex ℤ (Cover U P.map)).cycleClass _ hcβ =
      (singularComplex ℤ (Cover U P.map)).cycleClass _ hcτ := by
    rw [← hDβ, ← hDτ, hclass]
  obtain ⟨DU, hDU⟩ := hX.toIsDualityPair.isCapDuality.relative (j + 1) (j + 1 + 1) h2
  obtain ⟨hcU, hDUβ⟩ := hDU β
  have hmap := Novikov.WallSurgery.Even.homologyMap_cap_relative (1 : π →* ℤˣ) g (coverMap_smul P)
    (mapsTo_boundaryCover P) P.degreeOne.push_chain (j + 1) (j + 1 + 1) h2 β hcβ hcU
  have hzero : (singularComplex ℤ U.space).cycleClass _ hcU = 0 := by
    rw [← hmap, hcl]
    refine (ChainMap.homologyMap_cycleClass (inducedMap ℤ g) hcτ).trans
      ((OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).2
        ⟨e + push ℤ g (j + 1 + 1) b₁, ?_⟩)
    change boundary ℤ (j + 1) (e + push ℤ g (j + 1 + 1) b₁) = push ℤ g (j + 1)
      (twistedCap (1 : π →* ℤˣ) (j + 1) (j + 1 + 1) (2 * (j + 1) + 1) h2 τ P.degreeOne.chain)
    rw [hcb, map_add, map_add, he, push_boundary]
  have hβ0 : Novikov.LefschetzDuality.equivariantClass ℤ π β = 0 :=
    DU.injective (by rw [map_zero, hDUβ, hzero])
  obtain ⟨χ, hχ, hχβ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hβ0
  have hχβ' : ∀ x, χ (boundary ℤ (j + 1) x) = β₀ x := fun x => DFunLike.congr_fun hχβ x
  let γ := equivariantCochainMap χ hχ.1
  refine ⟨α₀ - γ ∘ₗ chainPush g (coverMap_smul P) (j + 1), fun w hw => ?_, fun c' hc' => ?_,
    fun m y hy => ?_⟩
  · have h1 : chainPush g (coverMap_smul P) (j + 1) (chainBoundary (j + 1) w) =
        chainBoundary (j + 1) (chainPush g (coverMap_smul P) (j + 1 + 1) w) :=
      Novikov.WallSurgery.Even.chainPush_boundary _ _ (j + 1) w
    change α₀ (chainBoundary (j + 1) w) -
      γ (chainPush g (coverMap_smul P) (j + 1) (chainBoundary (j + 1) w)) = 0
    rw [h1]
    have h3 : γ (chainBoundary (j + 1) (chainPush g (coverMap_smul P) (j + 1 + 1) w)) =
        b (chainPush g (coverMap_smul P) (j + 1 + 1) w) := hχβ' _
    rw [h3]
    have h4 : b (chainPush g (coverMap_smul P) (j + 1 + 1) w) - α₀ (chainBoundary (j + 1) w) = 0 :=
      hτext w hw
    rw [sub_eq_zero] at h4 ⊢
    exact h4.symm
  · change α₀ c' - χ (push ℤ g (j + 1) ((toEquivariant π (Cover U P.map) (j + 1)).symm c')) = 0
    have h1 : α₀ c' = 0 := ha₀B _ hc'
    have h3 : χ (push ℤ g (j + 1) ((toEquivariant π (Cover U P.map) (j + 1)).symm c')) = 0 :=
      hχ.2 _ (push_supportedIn ℤ g (mapsTo_boundaryCover P) (j + 1) hc')
    rw [h1, h3, sub_zero]
  · change α₀ (chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) (j + 1) m) -
      γ (chainPush g (coverMap_smul P) (j + 1)
        (chainPush (coverExteriorInclusion P f) (coverExteriorInclusion_smul P f) (j + 1) m)) =
      a m - b y
    have h3 : γ (chainBoundary (j + 1) y) = b y := hχβ' _
    rw [hα₀, ← hy, h3]

end

end Novikov.WallSurgery.Odd
