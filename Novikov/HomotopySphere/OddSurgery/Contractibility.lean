module

public import Novikov.HomotopySphere.EvenSurgery.FundamentalChain
public import Novikov.HomotopySphere.OddSurgery.Connectivity

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (closedModel CompactManifold)

universe u

variable {k : ℕ}

lemma pathConnectedSpace_homotopySphere {n : ℕ} (hn : 1 ≤ n)
    (M : OrientedHomotopySphere.{u} n) : PathConnectedSpace M.space := by
  obtain ⟨e⟩ := M.homotopyEquivSphere
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n + 1)) 0 zero_le_one)
  refine ⟨⟨e.invFun (Classical.arbitrary _)⟩, fun x y => ?_⟩
  obtain ⟨H⟩ := e.left_inv
  have back (z : M.space) : Joined (e.invFun (e.toFun z)) z :=
    ⟨⟨⟨fun t => H (t, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero z, H.apply_one z⟩⟩
  exact (back x).symm.trans (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map
    e.invFun.continuous).trans (back y))

theorem contractibleSpace_of_subsingleton_homology (hk : 2 ≤ k)
    (M : OrientedHomotopySphere.{u} (2 * k)) (V : Filling k M.toCompactManifold)
    (h : IsConnectedBelow k V.total) [Subsingleton V.homology] : ContractibleSpace V.total := by
  have := h.1
  have : SimplyConnectedSpace V.total :=
    EvenSurgery.simplyConnectedSpace_of_subsingleton_pi (h.2 1 one_pos (by omega))
  have := pathConnectedSpace_homotopySphere (by omega) M
  have : Nonempty M.toCompactManifold := inferInstanceAs (Nonempty M.space)
  let β := V.boundary
  have hβ : Continuous β.toFun := β.isSmoothEmbedding.isEmbedding.continuous
  let A := range β.toFun
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_range (X := M.space) hβ)
  have hcol := LefschetzDuality.isCollaredManifold_range_boundaryParametrization β
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z : Chains ℤ V.total (2 * k + 1),
      LefschetzDuality.IsFundamentalChain A (2 * k) z := by
    subst hm
    exact EvenSurgery.exists_relativeFundamentalChain (n := 2 * m + 1) β
  have hlow (i : ℕ) (h0 : 0 < i) (hi : i ≤ k) : Subsingleton (Homology ℤ V.total i) := by
    rcases lt_or_eq_of_le hi with hi | rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact EvenSurgery.subsingleton_homology_of_homotopyGroup k h.2 j hi
    · exact (homologyEquiv V.total i).symm.injective.subsingleton
  have hA (i : ℕ) (h0 : 0 < i) (hi : i < 2 * k) : Subsingleton (Homology ℤ A i) := by
    have := EvenSurgery.subsingleton_homology_of_homotopySphere M h0 hi
    let e : M.space ≃ₜ A := β.isSmoothEmbedding.isEmbedding.toHomeomorph
    have hinj := injective_of_retraction (e.symm : C(A, M.space)) (e : C(M.space, A))
      (by
        rw [show (e : C(M.space, A)).comp (e.symm : C(A, M.space)) = ContinuousMap.id _ from
          ContinuousMap.ext e.apply_symm_apply]) i
    exact ⟨fun a b => hinj (Subsingleton.elim (α := Homology ℤ M.space i) _ _)⟩
  refine EvenSurgery.contractibleSpace_of_homology β fun p hp => ?_
  rcases le_or_gt p k with hpk | hpk
  · exact hlow p hp hpk
  rcases le_or_gt p (2 * k + 1) with hpn | hpn
  · obtain ⟨q, hq⟩ : ∃ q, p + q = 2 * k + 1 := ⟨2 * k + 1 - p, by omega⟩
    obtain ⟨D, -⟩ := LefschetzDuality.exists_lefschetzDuality_relative ℤ hcol hz p q hq
    have : Subsingleton (LefschetzDuality.CompactCohomology ℤ A q) := by
      refine subsingleton_of_forall_eq 0 fun a => ?_
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact (Submodule.Quotient.mk_eq_zero _).2
        (EvenSurgery.mem_compactCoboundaries_of_relative A (by omega : q < 2 * k) hA
          (fun i h0 hi => hlow i h0 (by omega)) φ)
    exact ⟨fun a b => D.symm.injective (Subsingleton.elim _ _)⟩
  · have hAc : IsClosed A := (isCompact_range (X := M.toCompactManifold) hβ).isClosed
    have : Nonempty M.toCompactManifold := inferInstanceAs (Nonempty M.space)
    obtain ⟨r, hr, hmaps⟩ := exists_push_into_interior β
    obtain ⟨cs⟩ := hcol.interiorCharts
    exact EvenSurgery.subsingleton_homology_above A hAc hz r hr hmaps p hpn

end Novikov.HomotopySphere.OddSurgery
