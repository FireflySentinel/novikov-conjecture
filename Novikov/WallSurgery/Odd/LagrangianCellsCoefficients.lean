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

theorem disc_coefficients_eq_zero (hk : 2 ≤ k) (hf : P.IsTubeSystem f)
    (a : ι → MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)))
    (v : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (k + 1 + 1))
    (h : (∑ i, a i • discTubeChain P f i) - chainBoundary (k + 1) v ∈
      exteriorChains P f (k + 1)) : a = 0 := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let t := tubeSheets P f
  have ht := isOpenEmbedding_tubeSheets hf
  have hA := tubeSheets_mem_coreOff hf
  obtain ⟨n, rfl⟩ := surjective_tubeCoefficients a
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
  have hsum : push ℤ t (k + 1) (n.sum fun d m => m • modelDisc d) =
      ∑ i, tubeCoefficients n i • discTubeChain P f i := by
    refine Eq.trans ?_ (sum_tubeCoefficients_smul (discTubeChain P f) n).symm
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [map_zsmul, hdisc]
    rfl
  have hu : (show Chains ℤ (Cover U P.map) (k + 1) from
      (∑ i, tubeCoefficients n i • discTubeChain P f i) - chainBoundary (k + 1) v) ∈
      supportedIn ℤ (coreOff P f) (k + 1) :=
    supportedComplex_mono exteriorCover_subset_coreOff (k + 1) h
  have hy : boundary ℤ k (n.sum fun d m => m • modelDisc d) ∈
      supportedIn ℤ (t ⁻¹' coreOff P f) k := by
    rw [map_finsuppSum]
    refine Submodule.sum_mem _ fun d _ => ?_
    beta_reduce
    rw [map_zsmul, boundary_modelDisc (by omega) hA]
    exact zsmul_mem (push_inclusion_mem_supportedIn _ _ _) _
  have e : push ℤ t (k + 1) (n.sum fun d m => m • modelDisc d) =
      boundary ℤ (k + 1) v + (show Chains ℤ (Cover U P.map) (k + 1) from
        (∑ i, tubeCoefficients n i • discTubeChain P f i) - chainBoundary (k + 1) v) := by
    rw [hsum]
    exact (add_sub_cancel _ _).symm
  obtain ⟨w', u', hu', hy'⟩ := exists_boundary_of_excision t (isOpen_coreOff (P := P) (f := f))
    ht (range_tubeSheets_union_coreOff (P := P) (f := f)) hy hu e
  have h0 := model_disc_independent hk hA n hu' hy'
  rw [h0, map_zero]

end Novikov.WallSurgery.Odd
