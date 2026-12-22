module

public import Novikov.WallSurgery.Tori.CobordismFace
public import Novikov.WallSurgery.Odd.Transfer

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle appendStab)
open _root_.Novikov.WallSurgery.Even (BundleOrientation IsNormalFrame)
open _root_.Novikov.WallSurgery.Odd (detSign)

variable {k n : ℕ} {ξ η ζ : ProjectionBundle (Target (k + 1) n)}

def shiftRegroup {a b s t : ℕ} (h : a + s = b + t) :
    ((Fin a → ℝ) × (Fin s → ℝ)) ≃ₗ[ℝ] (Fin b → ℝ) × (Fin t → ℝ) :=
  ((appendStab a s).toLinearEquiv.trans
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm))).trans (appendStab b t).toLinearEquiv.symm

def IsShiftUnit (fold : C(Target (k + 1) n, Target (k + 1) n)) {s t : ℕ}
    (B : C(Target (k + 1) n, ((Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin ζ.amb → ℝ) × (Fin t → ℝ)))
    (shift : C(Target (k + 1) n, (Fin η.amb → ℝ) →L[ℝ] (Fin ζ.amb → ℝ)))
    (h₁ : ξ.rank + s = ζ.rank + t) (h₂ : η.rank = ζ.rank)
    (εξ : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ)
    (εη : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η) (δ : ℤˣ) :
    Prop :=
  ∀ (u u' : (targetCover (k + 1) n).space),
    (u' : Disc (k + 1) × (Fin n → ℝ)).2 = (u : Disc (k + 1) × (Fin n → ℝ)).2 →
    (targetCover (k + 1) n).proj u' = fold ((targetCover (k + 1) n).proj u) →
    ∀ (βξ : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
      (βη : (Fin η.rank → ℝ) →L[ℝ] (Fin η.amb → ℝ)),
      IsNormalFrame ξ ((targetCover (k + 1) n).proj u) βξ →
      IsNormalFrame η ((targetCover (k + 1) n).proj u') βη →
      ∀ M : ((Fin ξ.rank → ℝ) × (Fin s → ℝ)) →ₗ[ℝ] (Fin ζ.rank → ℝ) × (Fin t → ℝ),
        (∀ a, shift ((targetCover (k + 1) n).proj u)
              (βη (LinearEquiv.funCongrLeft ℝ ℝ (finCongr h₂) (M a).1)) =
            (B ((targetCover (k + 1) n).proj u) (βξ a.1, a.2)).1 ∧
          (M a).2 = (B ((targetCover (k + 1) n).proj u) (βξ a.1, a.2)).2) →
        εξ.sign u βξ * εη.sign u' βη *
          detSign (LinearMap.det ((shiftRegroup h₁).symm.toLinearMap ∘ₗ M)) = δ

def IsShiftCompatible (fold : C(Target (k + 1) n, Target (k + 1) n)) {s t : ℕ}
    (B : C(Target (k + 1) n, ((Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin ζ.amb → ℝ) × (Fin t → ℝ)))
    (shift : C(Target (k + 1) n, (Fin η.amb → ℝ) →L[ℝ] (Fin ζ.amb → ℝ)))
    (h₁ : ξ.rank + s = ζ.rank + t) (h₂ : η.rank = ζ.rank)
    (εξ : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ)
    (εη : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η) : Prop :=
  IsShiftUnit fold B shift h₁ h₂ εξ εη 1

end Novikov.WallSurgery.Tori
