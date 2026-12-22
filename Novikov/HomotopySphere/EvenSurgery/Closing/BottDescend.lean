module

public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingStable

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

theorem stabilized_desc_ne_zero (j s K : ℕ) [Nonempty (Fin s)] (hs : 0 < s)
    (hsj : 4 * (j + 1) = s + 1)
    (ℓ : Ω^ (Fin s) (HandleSphere (s + 1)) (basePoint s hs))
    (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (a' : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin K) ℝ))
    (ha' : a' (basePoint s hs) = 1)
    (hφℓ : φ.comp (sphereCube s hs) = ℓ.1) (N0 : ℕ) (hN0 : 0 < N0)
    (hℓ : (show π_ s (HandleSphere (s + 1)) (basePoint s hs) from Quotient.mk _ ℓ) =
      (show π_ s (HandleSphere (s + 1)) (basePoint s hs) from Quotient.mk _ (cubeLoop hs)) ^ N0)
    (N : ℕ) (Em : Matrix (Fin N) (Fin K) ℝ) (hEm : Emᵀ * Em = 1)
    (D : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (Db : D (basePoint s hs) = 1)
    (hD : ∀ u, (D u : Matrix (Fin N) (Fin N) ℝ) =
      Em * (a' (φ u) : Matrix (Fin K) (Fin K) ℝ) * Emᵀ + (1 - Em * Emᵀ))
    (c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1))) (hc : ∀ i, IsLinearStableCocycle (c i))
    (hn : ∀ i, LinearNormalizedPontryagin i (c i))
    (na' : planeClass c (Nat.le_add_left K K)
      ((cubeSphereModel s).descLoop (clutchLoop hs a' ha' (cubeLoop hs))) j ≠ 0) :
    planeClass c (Nat.le_add_left N N) ((cubeSphereModel s).descLoop
      (clutchLoop hs D Db (cubeLoop hs))) j ≠ 0 := by
  obtain ⟨ρ, hρ, -⟩ := exists_reducedMap hs
  obtain ⟨g, gρ, gne⟩ := exists_stabilized_clutching j s K hs hsj a' ha' c hc hn na' N0 hN0 ℓ φ
    hφℓ hℓ N Em hEm D hD ρ hρ
  have e : g = (cubeSphereModel s).descLoop (clutchLoop hs D Db (cubeLoop hs)) := by
    refine ContinuousMap.ext fun y => ?_
    obtain ⟨z, rfl⟩ := (cubeSphereModel s).surj y
    have m : (cubeSphereModel s).map z = cubeCollapse (s + 1) z := rfl
    have l : (clutchLoop hs D Db (cubeLoop hs)).1 z = clutchPlane (D (sphereCube s hs (Fin.init z)))
        (Real.pi / 2 * (z (Fin.last s) : ℝ)) := rfl
    have q := gρ (sphereCube s hs (Fin.init z)) (z (Fin.last s))
    rw [hρ, Fin.snoc_init_self, ← m, ← l] at q
    exact q.trans ((cubeSphereModel s).descLoop_map _ z).symm
  rw [← e]
  exact gne

end Novikov.HomotopySphere.EvenSurgery.Closing
