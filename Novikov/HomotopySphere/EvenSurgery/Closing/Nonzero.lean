module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Lift
public import Novikov.HomotopySphere.EvenSurgery.Closing.Assembly
public import Novikov.HomotopySphere.EvenSurgery.Closing.AlmostParallelizable
public import Novikov.HomotopySphere.ContractibleFilling
public import Novikov.HomotopySphere.SphereLemmas

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

universe u

theorem exists_filling_signature_ne_zero {n k : ℕ} (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n)
    (heven : Even k) :
    letI := thetaAddCommGroup.{u} n hn
    ∃ M : OrientedHomotopySphere.{u} n, Theta.mk M = 0 ∧
      ∃ F : Filling k M, ∀ [Module.Finite ℤ F.homology], signature F.form ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * (j + 1) := by
    obtain ⟨t, ht⟩ := heven
    exact ⟨t - 1, by omega⟩
  obtain rfl : n = 4 * j + 3 := by omega
  obtain ⟨N, M, e, d, -, hpar, hconn, hsig⟩ := exists_almostParallelizable_signature_ne_zero j
  obtain ⟨S, ⟨Φ⟩⟩ := exists_standardSphere_data.{u} (n := 4 * j + 3) (by omega)
  obtain ⟨F, hF⟩ := Closing.exists_filling_signature_eq (l := j + 1) hk h rfl N
    (Closing.uliftManifold.{u} M)
    ((Closing.uliftDiffeomorph.{u} M).toHomeomorph.symm.trans e) (Closing.Disc.ulift.{u} d) S Φ
    (Closing.Disc.isParallelizable_ulift d hpar) (Closing.Disc.isConnectedBelow_ulift d hconn)
  refine ⟨S, theta_mk_standardSphere hn ⟨Φ⟩, F, ?_⟩
  intro _
  obtain ⟨ε, hε, heq⟩ := hF
  rw [heq]
  refine mul_ne_zero ?_ hsig
  rcases hε with rfl | rfl <;> decide

end Novikov.HomotopySphere.EvenSurgery
