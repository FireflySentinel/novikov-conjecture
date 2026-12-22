module

public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingFamily

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

theorem desc_ne_zero_of_family {s N j : ℕ} [Nonempty (Fin s)] (hs : 0 < s)
    (c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1)))
    (D0 D1 : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (h0 : D0 (basePoint s hs) = 1) (h1 : D1 (basePoint s hs) = 1)
    (F : C(unitInterval × HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (F0 : ∀ u, F (0, u) = D0 u) (F1 : ∀ u, F (1, u) = D1 u)
    (Fb : ∀ τ, F (τ, basePoint s hs) = 1)
    (ne : planeClass c (Nat.le_add_left N N)
      ((cubeSphereModel s).descLoop (clutchLoop hs D0 h0 (cubeLoop hs))) j ≠ 0) :
    planeClass c (Nat.le_add_left N N)
      ((cubeSphereModel s).descLoop (clutchLoop hs D1 h1 (cubeLoop hs))) j ≠ 0 := by
  obtain ⟨H, hH⟩ : ∃ H : C(unitInterval × (Fin s → unitInterval),
      Matrix.specialOrthogonalGroup (Fin N) ℝ), ∀ τ x, H (τ, x) = F (τ, sphereCube s hs x) :=
    ⟨F.comp ⟨fun z => (z.1, sphereCube s hs z.2),
      continuous_fst.prodMk ((sphereCube s hs).continuous.comp continuous_snd)⟩, fun _ _ => rfl⟩
  have coe (x : Fin s → unitInterval) : cubeLoop hs x = sphereCube s hs x := rfl
  have H0 (x) : H (0, x) = D0 (cubeLoop hs x) := by rw [hH, F0, coe]
  have H1 (x) : H (1, x) = D1 (cubeLoop hs x) := by rw [hH, F1, coe]
  have Hb (τ : unitInterval) (x) (hx : x ∈ Cube.boundary (Fin s)) : H (τ, x) = 1 := by
    rw [hH, sphereCube_boundary hs hx, Fb]
  rwa [← planeClass_clutch_eq hs c D0 D1 h0 h1 (cubeLoop hs) (cubeLoop hs) H H0 H1 Hb]

end Novikov.HomotopySphere.EvenSurgery.Closing
