module

public import Novikov.WallSurgery.Odd.LagrangianCellsSheets

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant chainBoundary
  chainPush)
open Novikov.SmoothCobordism (HandleSphere)

universe u

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z)
  (f : ι → FramedTube U P.map k)

theorem exists_disc_decomposition (hk : 2 ≤ k) (hf : P.IsTubeSystem f)
    (z' : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (k + 1))
    (hz' : chainBoundary k z' ∈ exteriorChains P f k) :
    ∃ (a : ι → MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)))
      (v : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (k + 1 + 1)),
      z' - (∑ i, a i • discTubeChain P f i) - chainBoundary (k + 1) v ∈
        exteriorChains P f (k + 1) := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let t := tubeSheets P f
  have ht := isOpenEmbedding_tubeSheets hf
  have hA := tubeSheets_mem_coreOff hf
  have hdisc : ∀ e : ι × Multiplicative (Fin d → ℤ),
      push ℤ t (k + 1) (modelDisc e) =
        (MonoidAlgebra.single e.2 1 : MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))) •
          discTubeChain P f e.1 := by
    intro e
    refine Eq.symm ((Novikov.WallSurgery.Even.single_smul_chains (k + 1) e.2 1
      (discTubeChain P f e.1)).trans ?_)
    change (1 : ℤ) • push ℤ (translate _ e.2) (k + 1) (push ℤ (f e.1) (k + 1) (discChain k)) =
      push ℤ t (k + 1) (push ℤ (modelMap e) (k + 1) (discChain k))
    rw [one_smul, push_comp, push_comp]
    rfl
  obtain ⟨y, hy, w, u, hu, hz⟩ := exists_excision_representative t (isOpen_coreOff (P := P) (f := f))
    ht (range_tubeSheets_union_coreOff (P := P) (f := f)) (x := z')
    (supportedComplex_mono exteriorCover_subset_coreOff k hz')
  obtain ⟨n, w', u', hu', hy'⟩ := model_exists_disc hk hA y hy
  let a := tubeCoefficients n
  have hsum : push ℤ t (k + 1) (n.sum fun d m => m • modelDisc d) =
      ∑ i, a i • discTubeChain P f i := by
    refine Eq.trans ?_ (sum_tubeCoefficients_smul (discTubeChain P f) n).symm
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [map_zsmul, hdisc]
    rfl
  let u'' : Chains ℤ (Cover U P.map) (k + 1) := push ℤ t (k + 1) u' + u
  have hu'' : u'' ∈ supportedIn ℤ (coreOff P f) (k + 1) :=
    add_mem (push_supportedIn ℤ t (mapsTo_preimage t _) _ hu') hu
  let S : Chains ℤ (Cover U P.map) (k + 1) :=
    toEquivariant (Multiplicative (Fin d → ℤ)) (Cover U P.map) (k + 1) |>.symm
      (∑ i, a i • discTubeChain P f i)
  change push ℤ t (k + 1) (n.sum fun d m => m • modelDisc d) = S at hsum
  have e : (show Chains ℤ (Cover U P.map) (k + 1) from z') =
      S + boundary ℤ (k + 1) (push ℤ t (k + 1 + 1) w' + w) + u'' := by
    refine hz.trans ?_
    rw [hy', map_add, map_add, hsum, push_boundary, map_add]
    simp only [u'']
    abel
  have hbu : boundary ℤ k u'' ∈ supportedIn ℤ (exteriorCover P f) k := by
    have e' : boundary ℤ k u'' = boundary ℤ k z' -
        boundary ℤ k (push ℤ t (k + 1) (n.sum fun d m => m • modelDisc d)) := by
      have e'' := congrArg (boundary ℤ k) e
      rw [map_add, map_add, show boundary ℤ k (boundary ℤ (k + 1)
        (push ℤ t (k + 1 + 1) w' + w)) = 0 from (singularComplex ℤ _).d_sq k _, add_zero,
        ← hsum] at e''
      exact eq_sub_of_add_eq' e''.symm
    rw [e']
    refine Submodule.sub_mem _ hz' ?_
    rw [map_finsuppSum, map_finsuppSum]
    refine Submodule.sum_mem _ fun d _ => ?_
    beta_reduce
    rw [map_zsmul, map_zsmul]
    refine zsmul_mem ?_ _
    rw [← push_boundary]
    change push ℤ t k (boundary ℤ k (push ℤ (modelMap d) (k + 1) (discChain k))) ∈ _
    rw [← push_boundary, boundary_discChain (by omega), push_comp, push_comp]
    have hm : MapsTo (t.comp ((modelMap d).comp (meridian k))) univ (exteriorCover P f) := by
      intro s _
      refine (tubeSheets_mem_exteriorCover hf _).2 (le_of_eq ?_)
      exact (mem_sphere_zero_iff_norm.1 s.2).symm
    exact push_supportedIn ℤ _ hm k (mem_supportedIn_univ _)
  obtain ⟨e₀, he₀, w'', hw⟩ := exists_exterior_of_coreOff hf hu'' hbu
  refine ⟨a, push ℤ t (k + 1 + 1) w' + w + w'', ?_⟩
  have key : (show Chains ℤ (Cover U P.map) (k + 1) from z') - S -
      boundary ℤ (k + 1) (push ℤ t (k + 1 + 1) w' + w + w'') = e₀ := by
    rw [e, hw, map_add (boundary ℤ (k + 1)) (push ℤ t (k + 1 + 1) w' + w)]
    abel
  change _ ∈ supportedIn ℤ (exteriorCover P f) (k + 1)
  exact Eq.mpr (congrArg (· ∈ supportedIn ℤ (exteriorCover P f) (k + 1)) key) he₀

end Novikov.WallSurgery.Odd
