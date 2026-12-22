module

public import Novikov.HomotopySphere.Framed.Parallelizable.Bounds
public import Novikov.HomotopySphere.Framed.Parallelizable.Filling

@[expose] public section

namespace Novikov.HomotopySphere

universe u

theorem one_mem_pontryaginThomSet_iff {n : ℕ} (hn : 1 ≤ n) (M : OrientedHomotopySphere.{u} n) :
    (1 : StableStem n) ∈ pontryaginThomSet M ↔ BoundsParallelizable M :=
  ⟨boundsParallelizable_of_one_mem hn M, fun ⟨V, ⟨β⟩, hV⟩ => Framed.one_mem_of_filling hn M V β hV⟩

end Novikov.HomotopySphere
