module

public import Novikov.GaussMapClasses
public import Novikov.SerreClass.Projection.SphereClass
public import Novikov.SerreClass.Sphere.Grassmann

@[expose] public section

noncomputable section

open Set Function Topology
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

open PontryaginDef

theorem fg_homotopyGroup_orientedPlane {k d n : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : n + 1 < k)
    (hd : n + 1 < d) (x : OrientedPlane (k + d) k) :
    Group.FG (HomotopyGroup.Pi n (OrientedPlane (k + d) k) x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Novikov.Serre.fg_homotopyGroup_plane (k + d) k m (by omega) (by omega) x

end Novikov.HomotopySphere
