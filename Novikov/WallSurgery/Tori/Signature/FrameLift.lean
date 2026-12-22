module

public import Novikov.WallSurgery.Tori.Target
public import Novikov.WallSurgery.Tori.Signature.Shrink

@[expose] public section

noncomputable section

open Set Function Metric Topology

namespace Novikov.WallSurgery.Tori

def shrinkLift (j n : ℕ) (u : (targetCover j n).space) : (targetCover j n).space :=
  (shrinkBall u.1, u.2)

def unshrinkLift (j n : ℕ) (u : (targetCover j n).space) : (targetCover j n).space :=
  (growBall u.1, u.2)

theorem proj_shrinkLift (j n : ℕ) (u : (targetCover j n).space) :
    (targetCover j n).proj (shrinkLift j n u) = shrinkTarget j n ((targetCover j n).proj u) :=
  rfl

theorem proj_unshrinkLift (j n : ℕ) (u : (targetCover j n).space) :
    (targetCover j n).proj (unshrinkLift j n u) =
      (shrinkTarget j n).symm ((targetCover j n).proj u) :=
  rfl

theorem unshrinkLift_shrinkLift (j n : ℕ) (u : (targetCover j n).space) :
    unshrinkLift j n (shrinkLift j n u) = u :=
  Prod.ext (Subtype.ext (radialScale_cancel shrinkFactor_pos grow_shrink u.1.1)) rfl

theorem continuous_unshrinkLift (j n : ℕ) : Continuous (unshrinkLift j n) := by
  have grow : Continuous (growBall (j := j)) :=
    Continuous.subtype_mk ((continuous_growFactor.comp continuous_subtype_val.norm).smul
      continuous_subtype_val) _
  exact (grow.comp continuous_fst).prodMk continuous_snd

theorem unshrinkLift_smul (j n : ℕ) (a : FreeAbelian n) (u : (targetCover j n).space) :
    unshrinkLift j n (a • u) = a • unshrinkLift j n u :=
  Prod.ext rfl rfl

end Novikov.WallSurgery.Tori
