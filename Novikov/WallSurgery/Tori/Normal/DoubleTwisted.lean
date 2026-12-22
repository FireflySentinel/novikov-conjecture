module

public import Novikov.WallSurgery.Tori.Normal.DoubleClass

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n r m K : ℕ} {y : StructureRep k n}

namespace NormalFraming

variable (F : NormalFraming y r m K)

theorem continuous_twisted {Z : Type*} [TopologicalSpace Z] (t : Z → ℝ)
    (v : Z → EuclideanSpace ℝ (Fin k)) (Q : Z → Matrix (Fin m) (Fin m) ℝ) (ht : Continuous t)
    (hv : Continuous v) (hQ : Continuous Q) (h0 : ∀ z, 0 ≤ t z) :
    Continuous fun z => F.twisted (t z) (v z) (Q z) := by
  have L : Continuous fun z => F.twistMatrix (t z) (v z) :=
    Continuous.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin k) => F.twistMatrix p.1 p.2)
      (f := fun z => (t z, v z)) F.continuous_twistMatrix (ht.prodMk hv)
  exact continuous_conj_inverse L hQ fun z => (F.det_twistMatrix (h0 z) (v z)).ne_zero

end NormalFraming

end Novikov.WallSurgery.Tori
