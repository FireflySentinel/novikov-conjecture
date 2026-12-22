module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Form
public import Novikov.HomotopySphere.EvenSurgery.Closing.Inclusion
public import Novikov.HomotopySphere.EvenSurgery.FundamentalChain

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open SmoothCobordism (closedModel CompactManifold)

universe u

theorem exists_filling_signature_eq {n k l : ℕ} (hk : 3 ≤ k) (h : k + k = n + 1)
    (hl : k = 2 * l) (N : ClosedOrientedManifold.{0} (4 * l))
    (M : CompactManifold.{u} (closedModel (n + 1))) (e : M ≃ₜ N.space) (d : Disc M)
    (S : OrientedHomotopySphere.{u} n)
    (Φ : S.toCompactManifold ≃ₘ⟮closedModel n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hpar : IsParallelizable d.exterior) (hconn : OddSurgery.IsConnectedBelow k d.exterior) :
    ∃ F : Filling k S, letI := F.finite_homology
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ signature F.form = ε * ordinarySignature N := by
  have := hconn.1
  have : SimplyConnectedSpace d.exterior :=
    simplyConnectedSpace_of_subsingleton_pi (hconn.2 1 one_pos (by omega))
  obtain ⟨z, hz⟩ := exists_isFundamentalChain (by omega) h S d.exterior
    (d.boundaryParametrization Φ) fun i h0 hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact subsingleton_homology_of_homotopyGroup k hconn.2 j hi
  refine ⟨⟨d.exterior, d.boundaryParametrization Φ, hpar, hconn, z, hz⟩, ?_⟩
  have : PathConnectedSpace d.Exterior := hconn.1
  have : PathConnectedSpace M := d.pathConnectedSpace_of_exterior
  have : PathConnectedSpace N.space := e.surjective.pathConnectedSpace e.continuous
  let E : C(M, N.space) := e
  set ι : C(d.Exterior, N.space) := E.comp d.exteriorInclusion with hι
  have bij : Bijective (Homology.map ℚ ι k) := by
    have back : (e.symm : C(N.space, M)).comp E = ContinuousMap.id M :=
      ContinuousMap.ext e.symm_apply_apply
    have forth : E.comp (e.symm : C(N.space, M)) = ContinuousMap.id N.space :=
      ContinuousMap.ext e.apply_symm_apply
    have hE : Bijective (Homology.map ℚ E k) := by
      have left (c : Homology ℚ M k) :
          Homology.map ℚ (e.symm : C(N.space, M)) k (Homology.map ℚ E k c) = c := by
        have t := LinearMap.congr_fun
          (Homology.map_comp ℚ E (e.symm : C(N.space, M)) k) c
        rw [back, Homology.map_id] at t
        exact t.symm
      have right (c : Homology ℚ N.space k) :
          Homology.map ℚ E k (Homology.map ℚ (e.symm : C(N.space, M)) k c) = c := by
        have t := LinearMap.congr_fun
          (Homology.map_comp ℚ (e.symm : C(N.space, M)) E k) c
        rw [forth, Homology.map_id] at t
        exact t.symm
      exact ⟨LeftInverse.injective left, RightInverse.surjective right⟩
    have comp : ⇑(Homology.map ℚ ι k) =
        Homology.map ℚ E k ∘ Homology.map ℚ d.exteriorInclusion k :=
      funext fun c => LinearMap.congr_fun (Homology.map_comp ℚ d.exteriorInclusion E k) c
    rw [comp]
    exact hE.comp (d.bijective_homology_exteriorInclusion k (by omega))
  set D : Set N.space := e '' (d.toFun '' closedBall 0 1) with hD
  have acyclic (i : ℕ) (hi : 0 < i) : Subsingleton (Homology ℚ D i) := by
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have : ContractibleSpace (d.toFun '' closedBall 0 1 : Set M) :=
      (d.isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.homeomorphImage
        (closedBall 0 1)).symm.contractibleSpace
    have : ContractibleSpace D :=
      (e.isEmbedding.homeomorphImage (d.toFun '' closedBall 0 1)).symm.contractibleSpace
    exact subsingleton_of_contractible ℚ i
  refine exists_signature_form_eq _ l N hk h hl ι D acyclic (fun x => ?_) bij
  exact mem_image_of_mem e (mem_image_of_mem d.toFun
    (sphere_subset_closedBall (Φ x).2))

end Novikov.HomotopySphere.EvenSurgery.Closing
