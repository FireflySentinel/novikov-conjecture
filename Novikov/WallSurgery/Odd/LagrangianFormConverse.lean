module

public import Novikov.WallSurgery.Odd.LagrangianFormRelations
public import Novikov.WallSurgery.Odd.LagrangianFormDualityStep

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

omit [T2Space Y] [Fintype ι] in
theorem meridianChain_mem_layer (i : ι) :
    meridianChain P f i ∈ supportedChains (layerSet P f) (fun _ _ h => h) (m + 2) := by
  change push ℤ (f i) (m + 2) (push ℤ (meridian (m + 2)) (m + 2) (sphereChain (m + 2))) ∈
    supportedIn ℤ (layerSet P f) (m + 2)
  rw [show push ℤ (f i) (m + 2) (push ℤ (meridian (m + 2)) (m + 2) (sphereChain (m + 2))) =
      push ℤ (tubeTorusMap P f i) (m + 2) (torusMeridianChain (m + 2)) from
    (push_tubeTorusMap_meridian P f i).symm]
  exact push_supportedIn ℤ (tubeTorusMap P f i) (A := univ)
    (fun t _ => by simpa only [one_smul] using smul_tubeTorusMap_mem_layerSet P f i 1 t) _
    (mem_supportedIn_univ _)

omit [T2Space Y] [Fintype ι] in
theorem parallelChain_mem_layer (i : ι) :
    parallelChain P f i ∈ supportedChains (layerSet P f) (fun _ _ h => h) (m + 2) := by
  change push ℤ (f i) (m + 2) (push ℤ (parallel (m + 2)) (m + 2) (sphereChain (m + 2))) ∈
    supportedIn ℤ (layerSet P f) (m + 2)
  rw [show push ℤ (f i) (m + 2) (push ℤ (parallel (m + 2)) (m + 2) (sphereChain (m + 2))) =
      push ℤ (tubeTorusMap P f i) (m + 2) (torusParallelChain (m + 2)) from
    (push_tubeTorusMap_parallel P f i).symm]
  exact push_supportedIn ℤ (tubeTorusMap P f i) (A := univ)
    (fun t _ => by simpa only [one_smul] using smul_tubeTorusMap_mem_layerSet P f i 1 t) _
    (mem_supportedIn_univ _)

theorem exists_extendedCoefficient_of_mem_tubeRelations (hf : P.IsTubeSystem f) (c : ℤ)
    (τ : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτ : ∀ φ : Cochain ℤ (TubeTorus (m + 2)) (m + 2), φ ∘ₗ boundary ℤ (m + 2) = 0 →
      ∃ v, boundary ℤ (m + 2) v =
        capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) φ τ -
          ((c * φ (torusMeridianChain (m + 2))) • torusParallelChain (m + 2) +
            ((-1) ^ (m + 2) * c * φ (torusParallelChain (m + 2))) •
              torusMeridianChain (m + 2)))
    (τi : ι → Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτi : ∀ i, ∃ v, boundary ℤ (2 * (m + 2)) v = τi i - τ)
    [CompactSpace ((removedTubes P f)ᶜ : Set P.manifold)]
    (hcol : IsCollaredManifold (2 * (m + 2)) (exteriorRim P f))
    (z0 : Chains ℤ (exteriorBase P f) (2 * (m + 2) + 1))
    (hz0 : IsFundamentalChain (exteriorRim P f) (2 * (m + 2)) z0)
    (z1 : Chains ℤ (exteriorTotal P f) (2 * (m + 2) + 1))
    (hz1 : push ℤ (restrictCover (Cover.isQuotientCoveringMap_base U P.map) (exteriorBase P f))
      (2 * (m + 2) + 1) z1 = z0)
    (ec : Chains ℤ (Cover U P.map) (2 * (m + 2)))
    (hec : ec ∈ supportedIn ℤ (boundaryCover P) (2 * (m + 2)))
    (hbd : push ℤ (Cover.base U P.map) (2 * (m + 2))
        (push ℤ (exteriorIncl P f) (2 * (m + 2)) (boundary ℤ (2 * (m + 2)) z1)) =
      push ℤ (Cover.base U P.map) (2 * (m + 2))
        (ec + ∑ i, push ℤ (tubeTorusMap P f i) (2 * (m + 2)) (τi i)))
    (x : ι ⊕ ι → R) (hx : x ∈ tubeRelations P f) :
    ∃ α : EquivariantChains π (Cover U P.map) (m + 2) →ₗ[R] R,
      (∀ v ∈ exteriorChains P f (m + 2 + 1), α (chainBoundary (m + 2) v) = 0) ∧
        x = extendedCoefficient P f c α := by
  have hbase := Cover.isQuotientCoveringMap_base U P.map
  have : CompactSpace (exteriorBase P f) :=
    ‹CompactSpace ((removedTubes P f)ᶜ : Set P.manifold)›
  obtain ⟨s, hs, es⟩ := hx
  obtain ⟨s1, hs1⟩ := exists_push_incl hbase (exteriorBase P f)
    (c := (toEquivariant π (Cover U P.map) (m + 2 + 1)).symm s) hs
  have hsum : (∑ i, x (.inl i) • meridianChain P f i) + ∑ i, x (.inr i) • parallelChain P f i ∈
      supportedChains (layerSet P f) (fun _ _ h => h) (m + 2) :=
    add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (meridianChain_mem_layer P f i))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (parallelChain_mem_layer P f i))
  have hpush : push ℤ (exteriorIncl P f) (m + 2) (boundary ℤ (m + 2) s1) =
      (toEquivariant π (Cover U P.map) (m + 2)).symm
        ((∑ i, x (.inl i) • meridianChain P f i) + ∑ i, x (.inr i) • parallelChain P f i) := by
    refine (push_boundary ℤ (exteriorIncl P f) (m + 2) s1).trans ?_
    refine (congrArg (boundary ℤ (m + 2)) hs1).trans ?_
    exact congrArg (toEquivariant π (Cover U P.map) (m + 2)).symm es.symm
  have hbds1 : boundary ℤ (m + 2) s1 ∈ supportedIn ℤ
      (restrictCover hbase (exteriorBase P f) ⁻¹' exteriorRim P f) (m + 2) := by
    have h : push ℤ (exteriorIncl P f) (m + 2) (boundary ℤ (m + 2) s1) ∈
        supportedIn ℤ (layerSet P f) (m + 2) := hpush ▸ hsum
    exact supportedComplex_mono (fun y hy => Or.inr hy) _
      (supportedIn_preimage ℤ (exteriorIncl P f) IsEmbedding.subtypeVal _ h)
  obtain ⟨ψ0, b, t, hψe, hψc, ht, hs1eq⟩ := exists_relative_cocycle hcol z0 hz0
    (restrictCover hbase (exteriorBase P f)) (restrictCover_covering hbase (exteriorBase P f))
    z1 hz1 (show m + 2 + 1 + (m + 2) = 2 * (m + 2) + 1 by omega) s1 hbds1
  obtain ⟨α, hψ0⟩ : ∃ α : EquivariantChains π (Cover U P.map) (m + 2) →ₗ[R] R,
      underlyingCochain α ∘ₗ push ℤ (exteriorIncl P f) (m + 2) = ψ0 :=
    ⟨equivariantCochainMap (extendCochain hbase (exteriorBase P f) ψ0)
        (extendCochain_equivariant hbase (exteriorBase P f) hψe),
      LinearMap.ext fun v => extendCochain_push hbase (exteriorBase P f) ψ0 v⟩
  have hα : ∀ v ∈ exteriorChains P f (m + 2 + 1), α (chainBoundary (m + 2) v) = 0 := by
    intro v hv
    obtain ⟨v1, hv1⟩ := exists_push_incl hbase (exteriorBase P f)
      (c := (toEquivariant π (Cover U P.map) (m + 2 + 1)).symm v) hv
    change underlyingCochain α (boundary ℤ (m + 2)
      ((toEquivariant π (Cover U P.map) (m + 2 + 1)).symm v)) = 0
    refine (congrArg (fun y => underlyingCochain α (boundary ℤ (m + 2) y)) hv1.symm).trans ?_
    refine (congrArg (underlyingCochain α)
      (push_boundary ℤ (exteriorIncl P f) (m + 2) v1).symm).trans ?_
    exact (LinearMap.congr_fun hψ0 _).trans (LinearMap.congr_fun hψc v1)
  obtain ⟨Y', hY, hG⟩ := exists_cap_exterior_boundary P f hf c τ hτ τi hτi _ ec hbd α hα
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = underlyingCochain α := ⟨_, rfl⟩
  rw [← hψ] at hψ0 hG
  have hcap : push ℤ (exteriorIncl P f) (m + 2) (boundary ℤ (m + 2)
        (groupCapAt ℤ π (m + 2 + 1) (m + 2) (2 * (m + 2) + 1) (by omega) ψ0 z1)) =
      groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) ψ
        (push ℤ (exteriorIncl P f) (2 * (m + 2)) (boundary ℤ (2 * (m + 2)) z1)) := by
    have h1 := twistedCap_boundary w (m + 2) (m + 2) (2 * (m + 2)) (by omega) ψ0 hψc z1
    have h2 := push_twistedCap w (exteriorIncl P f) (fun _ _ => rfl) (m + 2) (m + 2)
      (2 * (m + 2)) (by omega) ψ (boundary ℤ (2 * (m + 2)) z1)
    rw [twistedCap_one, twistedCap_one, hψ0] at h2
    rw [twistedCap_one, twistedCap_one] at h1
    exact (congrArg (push ℤ (exteriorIncl P f) (m + 2)) h1).trans h2
  have hbds : push ℤ (exteriorIncl P f) (m + 2) (boundary ℤ (m + 2) s1) =
      groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) ψ
          (push ℤ (exteriorIncl P f) (2 * (m + 2)) (boundary ℤ (2 * (m + 2)) z1)) +
        boundary ℤ (m + 2) (push ℤ (exteriorIncl P f) (m + 2 + 1) t) := by
    have hbb : boundary ℤ (m + 2) (boundary ℤ (m + 2 + 1) b) = 0 :=
      (singularComplex ℤ (exteriorTotal P f)).d_sq (m + 2) b
    have ht' : push ℤ (exteriorIncl P f) (m + 2) (boundary ℤ (m + 2) t) =
        boundary ℤ (m + 2) (push ℤ (exteriorIncl P f) (m + 2 + 1) t) :=
      push_boundary ℤ (exteriorIncl P f) (m + 2) t
    conv_lhs => rw [hs1eq]
    rw [map_sub (boundary ℤ (m + 2)), map_add (boundary ℤ (m + 2)), hbb, sub_zero,
      map_add (push ℤ (exteriorIncl P f) (m + 2)), hcap, ht']
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = extendedCoefficient P f c α := ⟨_, rfl⟩
  rw [← hχ] at hG
  have hrel : (toEquivariant π (Cover U P.map) (m + 2)).symm
        ((∑ i, (x (.inl i) - χ (.inl i)) • meridianChain P f i) +
          ∑ i, (x (.inr i) - χ (.inr i)) • parallelChain P f i) =
      groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) ψ ec +
        boundary ℤ (m + 2) (Y' + push ℤ (exteriorIncl P f) (m + 2 + 1) t) := by
    have e : (∑ i, (x (.inl i) - χ (.inl i)) • meridianChain P f i) +
          ∑ i, (x (.inr i) - χ (.inr i)) • parallelChain P f i =
        ((∑ i, x (.inl i) • meridianChain P f i) + ∑ i, x (.inr i) • parallelChain P f i) -
          ((∑ i, χ (.inl i) • meridianChain P f i) + ∑ i, χ (.inr i) • parallelChain P f i) := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_add_sub_comm _ _ _ _
    rw [e, map_sub, ← hpush, hbds, hG, map_add (boundary ℤ (m + 2))]
    abel
  have hec' : groupCapAt ℤ π (m + 2) (m + 2) (2 * (m + 2)) (by omega) ψ ec ∈
      supportedIn ℤ (boundaryCover P) (m + 2) := by
    have h := twistedCap_mem_supported w (boundaryCover P) (fun _ _ h => h) (m + 2) (m + 2)
      (2 * (m + 2)) (by omega) ψ hec
    rwa [twistedCap_one] at h
  have hY' : Y' + push ℤ (exteriorIncl P f) (m + 2 + 1) t ∈
      supportedIn ℤ (boundaryCover P ∪ layerSet P f) (m + 2 + 1) := by
    refine add_mem (supportedComplex_mono subset_union_right _ hY) ?_
    refine push_supportedIn ℤ (exteriorIncl P f) (fun y hy => ?_) _ ht
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr hy
  have h0 := eq_zero_of_layer_relation P f hf _ _ _ hec' _ hY' hrel
  refine ⟨α, hα, funext fun i => ?_⟩
  rw [← hχ]
  rcases i with i | i
  · exact sub_eq_zero.1 (congrFun h0.1 i)
  · exact sub_eq_zero.1 (congrFun h0.2 i)

end

end Novikov.WallSurgery.Odd
