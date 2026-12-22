module

public import Novikov.WallSurgery.Tori.Signature.FrameTransport
public import Novikov.WallSurgery.Tori.Signature.FrameLift
public import Novikov.WallSurgery.Tori.Signature.SurgeryData
public import Novikov.WallSurgery.Tori.Cobordism

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (BundleOrientation IsNormalFrame)

variable {k n r m : ℕ} {y : StructureRep k n}

def Cobordism.FrameSignCompatible (c₀ c : Cobordism y y) (U : Set c₀.data.2.manifold)
    (ha : c.data.1.bundle.amb = c₀.data.1.bundle.amb + ((m + 1) + (m + 1)))
    (hr : c.data.1.bundle.rank = c₀.data.1.bundle.rank + (m + 1)) : Prop :=
  ∀ (ε₀ : BundleOrientation 1 (targetCover (k + 1) n) c₀.data.1.bundle)
    (ε₁ : BundleOrientation 1 (targetCover (k + 1) n) c.data.1.bundle),
    ∃ δ : ℤˣ, ∀ p ∈ U, ∀ u : (targetCover (k + 1) n).space,
      (targetCover (k + 1) n).proj u = c₀.data.2.map p → ∀ β,
        IsNormalFrame c₀.data.1.bundle ((targetCover (k + 1) n).proj u) β →
          ε₁.sign (shrinkLift (k + 1) n u)
              ((c.data.1.bundle.proj
                ((targetCover (k + 1) n).proj (shrinkLift (k + 1) n u))).comp
                  (doubledFrame ha hr β)) =
            δ * ε₀.sign u β

theorem frameSignCompatible_of_frames {c₀ c : Cobordism y y}
    (B : NormalBox (shrinkRep c₀.data.2) r m)
    (ha : c.data.1.bundle.amb = c₀.data.1.bundle.amb + ((m + 1) + (m + 1)))
    (hr : c.data.1.bundle.rank = c₀.data.1.bundle.rank + (m + 1))
    (frames : ∀ (ε : BundleOrientation 1 (targetCover (k + 1) n)
          (shrinkCoefficient c₀.data.1).bundle)
        (ε' : BundleOrientation 1 (targetCover (k + 1) n) c.data.1.bundle),
      ∃ δ : ℤˣ, ∀ u : (targetCover (k + 1) n).space,
        (∀ a, ‖a.2‖ ≤ 1 → B.tube a ≠ (targetCover (k + 1) n).proj u) → ∀ β,
          IsNormalFrame (shrinkCoefficient c₀.data.1).bundle ((targetCover (k + 1) n).proj u) β →
            (c.data.1.bundle.proj ((targetCover (k + 1) n).proj u)).comp (doubledFrame ha hr β) =
                doubledFrame ha hr β ∧
              ε'.sign u (doubledFrame ha hr β) = δ * ε.sign u β) :
    c₀.FrameSignCompatible c B.outside ha hr := by
  intro ε₀ ε₁
  obtain ⟨δ, hδ⟩ := frameSign_pullback c₀.data.1.bundle c.data.1.bundle (shrinkTarget (k + 1) n)
    (shrinkLift (k + 1) n) (unshrinkLift (k + 1) n) (continuous_unshrinkLift _ _)
    (proj_unshrinkLift _ _) (unshrinkLift_smul _ _) (unshrinkLift_shrinkLift _ _)
    (proj_shrinkLift _ _) (doubledFrame ha hr) (fun z => ∀ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ ≤ 1 → B.tube a ≠ z)
    frames ε₀ ε₁
  refine ⟨δ, fun p hp u hu β hβ => hδ u (fun a ha' e => ?_) β hβ⟩
  have e' : (shrinkRep c₀.data.2).map p = B.tube a :=
    (show (shrinkRep c₀.data.2).map p = shrinkTarget (k + 1) n (c₀.data.2.map p) from rfl).trans
      ((congrArg (shrinkTarget (k + 1) n) hu.symm).trans e.symm)
  exact hp ⟨a, ⟨mem_univ _, mem_closedBall_zero_iff.2 ha'⟩, (B.preimage p a e').symm⟩

end Novikov.WallSurgery.Tori
