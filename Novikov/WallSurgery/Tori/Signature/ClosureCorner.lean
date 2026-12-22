module

public import Novikov.WallSurgery.Tori.Signature.ClosureDef

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

def cornerCoords (v : EuclideanSpace ℝ (Fin k)) (θ : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => Real.cos θ * v i) (Real.sin θ))

theorem cornerPoint_coe (v : HandleSphere k) (θ : ℝ) :
    (cornerPoint v θ : EuclideanSpace ℝ (Fin (k + 1))) =
      cornerCoords (v : EuclideanSpace ℝ (Fin k)) θ := by
  simp only [cornerPoint, cornerCoords]

theorem cornerPoint_last (v : HandleSphere k) (θ : ℝ) :
    (cornerPoint v θ : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = Real.sin θ := by
  simp only [cornerPoint_coe, cornerCoords, PiLp.toLp_apply, Fin.snoc_last]

end Novikov.WallSurgery.Tori
