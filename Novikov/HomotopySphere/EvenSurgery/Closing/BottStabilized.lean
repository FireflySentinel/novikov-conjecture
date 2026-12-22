module

public import Novikov.HomotopySphere.EvenSurgery.Closing.BottExtension
public import Novikov.HomotopySphere.EvenSurgery.Closing.BottDescend
public import Novikov.HomotopySphere.EvenSurgery.Closing.BottHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

theorem bott_stabilized_ne_zero (j s k : ℕ) (hs : 0 < s) [NeZero s] (hsj : 4 * (j + 1) = s + 1)
    (N0 : ℕ) (hN0 : 0 < N0)
    (ℓ : Ω^ (Fin (s)) (HandleSphere (s + 1)) (basePoint (s) hs))
    (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (a' : C(HandleSphere (s + 1), Rotations (k + 1)))
    (ha' : a' (basePoint (s) hs) = 1)
    (C : C(unitInterval × HandleSphere (s + 1), Rotations (k + 1)))
    (hφℓ : φ.comp (sphereCube (s) hs) = ℓ.1)
    (hℓ : (show π_ (s) (HandleSphere (s + 1)) (basePoint (s) hs) from
          Quotient.mk _ ℓ) =
        (show π_ (s) (HandleSphere (s + 1)) (basePoint (s) hs) from
          Quotient.mk _ (cubeLoop hs)) ^ N0)
    (C0 : ∀ u, C (0, u) = a' (φ u)) (Cb : ∀ τ, C (τ, basePoint (s) hs) = 1)
    (N : ℕ) (Em : Matrix (Fin N) (Fin (k + 1)) ℝ) (hEm : Emᵀ * Em = 1)
    (D : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (Db : D (basePoint (s) hs) = 1)
    (hD : ∀ u, (D u : Matrix (Fin N) (Fin N) ℝ) =
      Em * (C (1, u) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) * Emᵀ +
        (1 - Em * Emᵀ))
    (c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1))) (hc : ∀ i, IsLinearStableCocycle (c i))
    (hn : ∀ i, LinearNormalizedPontryagin i (c i))
    (na' : planeClass c (Nat.le_add_left (k + 1) (k + 1))
      ((cubeSphereModel (s)).descLoop (clutchLoop hs a' ha' (cubeLoop hs))) j ≠ 0) :
    planeClass c (Nat.le_add_left N N) ((cubeSphereModel (s)).descLoop
      (clutchLoop hs D Db (cubeLoop hs))) j ≠ 0 := by
  have q : (a'.comp φ) (basePoint (s) hs) = 1 := by
    change a' (φ (basePoint (s) hs)) = 1
    rw [← C0, Cb]
  have Dφb := rotationFamily_one Em hEm (a'.comp φ) q
  have hDφ : ∀ u, (rotationFamily Em hEm (a'.comp φ) u : Matrix (Fin N) (Fin N) ℝ) =
      Em * (a' (φ u) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) * Emᵀ +
        (1 - Em * Emᵀ) := fun u => rotationFamily_val Em hEm (a'.comp φ) u
  have nφ := stabilized_desc_ne_zero j (s) (k + 1) hs hsj ℓ φ a' ha' hφℓ
    N0 hN0 hℓ N Em hEm (rotationFamily Em hEm (a'.comp φ)) Dφb hDφ c hc hn na'
  have F0 : ∀ u, rotationFamily Em hEm C (0, u) = rotationFamily Em hEm (a'.comp φ) u :=
    fun u => rotationFamily_eq Em hEm C (a'.comp φ) (C0 u)
  have F1 : ∀ u, rotationFamily Em hEm C (1, u) = D u := fun u =>
    Subtype.ext ((rotationFamily_val Em hEm C (1, u)).trans (hD u).symm)
  have Fb : ∀ τ : unitInterval, rotationFamily Em hEm C (τ, basePoint (s) hs) = 1 :=
    fun τ => rotationFamily_one Em hEm C (Cb τ)
  exact desc_ne_zero_of_family hs c (rotationFamily Em hEm (a'.comp φ)) D Dφb Db
    (rotationFamily Em hEm C) F0 F1 Fb nφ

end Novikov.HomotopySphere.EvenSurgery.Closing
