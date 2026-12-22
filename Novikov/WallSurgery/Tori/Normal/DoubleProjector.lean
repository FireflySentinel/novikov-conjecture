module

public import Novikov.WallSurgery.Tori.Normal.DoubleClass
public import Novikov.WallSurgery.Tori.Normal.DoubleHomotopy
public import Novikov.WallSurgery.Tori.Normal.GluedLift

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (glueInl glueInr)

variable {k n r m K : ℕ} {y : StructureRep k n}

namespace NormalFraming

variable (F : NormalFraming y r m K)

theorem twistMatrix_zero (v : EuclideanSpace ℝ (Fin k)) : F.twistMatrix 0 v = 1 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [F.twistMatrix_mulVec, one_mulVec, F.twistAmbient_apply, twistPath_zero]
  change F.J (F.leftJ _) + (_ - F.J (F.leftJ _)) = _
  abel

def coreProj (τ : ℝ) (x : y.manifold) : Matrix (Fin m) (Fin m) ℝ :=
  orthProj (F.twisted τ (discVec y x) (1 - (F.P x).1))

theorem coreProj_matched (τ : unitInterval) (a : CoreInterior y) (b : outerSet k n)
    (hab : Matched y a b) : F.coreProj τ a.val = F.normalProj :=
  F.jProj_twisted τ.2.1 a.val ((by norm_num : (3 / 4 : ℝ) < 7 / 8).trans (outer_norm y hab)) _

def projField (τ : unitInterval) : Double y → Matrix (Fin m) (Fin m) ℝ :=
  glueLift (isPartialMatching_matched y) (fun a : CoreInterior y => F.coreProj τ a.val)
    (fun _ : outerSet k n => F.normalProj) (fun a b hab => F.coreProj_matched τ a b hab)

theorem projField_core (τ : unitInterval) (a : CoreInterior y) :
    F.projField τ (glueInl (isPartialMatching_matched y) a) = F.coreProj τ a.val :=
  glueLift_inl (isPartialMatching_matched y) _ _
    (fun a b hab => F.coreProj_matched τ a b hab) a

theorem projField_outer (τ : unitInterval) (b : outerSet k n) :
    F.projField τ (glueInr (isPartialMatching_matched y) b) = F.normalProj :=
  glueLift_inr (isPartialMatching_matched y) _ _
    (fun a b hab => F.coreProj_matched τ a b hab) b

end NormalFraming

end Novikov.WallSurgery.Tori
