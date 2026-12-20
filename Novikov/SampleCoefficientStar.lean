module

public import Novikov.CoefficientAdjoint
public import Novikov.GradedPairing

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut
open scoped Classical Matrix Matrix.Norms.Operator Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]
    {d : Type} [Fintype d] [DecidableEq d]

local notation "D" => Matrix d d (CutAlgebra α)

theorem coefficientLift_clm_adjoint (J : Matrix d d ℂ) (a : D) (g : G) :
    coefficientLift α d (scalarLift α J * aᴴ * scalarLift α J) g =
      wordAction α d g (coefficientPairing A J * (coefficientLift α d a g⁻¹)ᴴ * coefficientPairing A J) := by
  have he : coefficientLift α d (scalarLift α J * aᴴ * scalarLift α J) =
      CrossedProduct.single 1 (coefficientPairing A J) * coefficientLift α d aᴴ * CrossedProduct.single 1 (coefficientPairing A J) := by
    change coefficientLift α d (Moment.scalarPairing J * aᴴ * Moment.scalarPairing J) = _
    simp only [_root_.map_mul,coefficientLift_pairing]
  rw [he,CrossedProduct.mul_single_apply,CrossedProduct.single_mul_apply]
  simp only [inv_one,mul_one,one_mul,IsometricAction.one_apply,wordAction_pairing]
  rw [map_mul (wordAction α d g),map_mul (wordAction α d g)]
  simp only [wordAction_pairing]
  change coefficientPairing A J * coefficientLift α d aᴴ g * coefficientPairing A J = _
  rw [coefficientLift_star]

end Novikov.PathCalculus
