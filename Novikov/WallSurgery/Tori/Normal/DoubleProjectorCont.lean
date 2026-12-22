module

public import Novikov.WallSurgery.Tori.Normal.DoubleClass
public import Novikov.WallSurgery.Tori.Normal.DoubleHomotopy
public import Novikov.WallSurgery.Tori.Normal.DoubleProjector
public import Novikov.WallSurgery.Tori.Normal.DoubleTwisted

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n r m K : ℕ} {y : StructureRep k n}

namespace NormalFraming

variable (F : NormalFraming y r m K)

theorem continuous_coreProj : Continuous fun p : unitInterval × y.manifold =>
    F.coreProj p.1 p.2 := by
  have v : Continuous fun p : unitInterval × y.manifold => discVec y p.2 :=
    (continuous_discVec y).comp continuous_snd
  have Q : Continuous fun p : unitInterval × y.manifold => 1 - (F.P p.2).1 :=
    continuous_const.sub (continuous_subtype_val.comp (F.P.continuous.comp continuous_snd))
  have T : Continuous fun p : unitInterval × y.manifold =>
      F.twisted p.1 (discVec y p.2) (1 - (F.P p.2).1) :=
    F.continuous_twisted (fun p : unitInterval × y.manifold => (p.1 : ℝ)) _ _
      (continuous_subtype_val.comp continuous_fst) v Q fun p => p.1.2.1
  unfold coreProj
  exact continuous_orthProj_comp T fun p => F.twisted_idem p.1.2.1 _ (F.P_proj p.2)

end NormalFraming

end Novikov.WallSurgery.Tori
