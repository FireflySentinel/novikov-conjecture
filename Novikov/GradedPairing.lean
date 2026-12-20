module

public import NovikovDefinitions.GradedPairing

public import Novikov.CorrectionPath
public import Novikov.BlockNorm

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Matrix Matrix.Norms.Operator

namespace Novikov.Cut

section Signed

variable {X R : Type*} [DecidableEq X] [Ring R]

omit [DecidableEq X] in
theorem signed_swap (deg : X → ZMod 2) (i : X × X) (v : R) :
    signed deg i.swap v = signed deg i v := by
  have h : oddPair deg i.swap ↔ oddPair deg i := and_comm
  by_cases hi : oddPair deg i <;> simp [signed, h, hi]

theorem pair_star [StarRing R] (deg : X → ZMod 2) {J : R} (hJ : star J = J) :
    star (pair deg J) = pair deg J := by
  ext i j
  change star (pair deg J j i) = _
  by_cases h : i.swap = j
  · subst j
    simp only [pair, Matrix.of_apply, Prod.swap_swap, ite_true, signed_swap]
    unfold signed
    split <;> simp [hJ]
  · have h' : j.swap ≠ i := fun he => h (by rw [← he, Prod.swap_swap])
    simp [pair,h,h']

variable [Fintype X]

theorem pair_mul_apply (deg : X → ZMod 2) (J : R) (a : Matrix (X × X) (X × X) R)
    (i j : X × X) : (pair deg J * a) i j = signed deg i J * a i.swap j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.swap]
  · simp [pair]
  · intro k _ hk
    simp [pair, Ne.symm hk]
  · simp

theorem mul_pair_apply (deg : X → ZMod 2) (J : R) (a : Matrix (X × X) (X × X) R)
    (i j : X × X) : (a * pair deg J) i j = a i j.swap * signed deg j J := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.swap]
  · simp [pair, signed_swap]
  · intro k _ hk
    have h : k.swap ≠ j := fun he => hk (by rw [← he, Prod.swap_swap])
    simp [pair,h]
  · simp

theorem pair_sq (deg : X → ZMod 2) {J : R} (hJ : J * J = 1) :
    pair deg J * pair deg J = 1 := by
  ext i j
  rw [pair_mul_apply, pair, Matrix.of_apply, Matrix.one_apply, Prod.swap_swap, signed_swap]
  split
  · unfold signed
    split <;> simp [hJ]
  · simp

end Signed

variable {d G A X : Type*} [Group G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype d] [DecidableEq d]

theorem scalarLift_selfAdjoint {a : Matrix d d ℂ} (ha : aᴴ = a) :
    star (scalarLift α a) = scalarLift α a := by
  ext i j
  change star (algebraMap ℂ (CutAlgebra α) (a j i)) = algebraMap ℂ _ (a i j)
  have hi : star (a j i) = a i j := congrFun (congrFun ha i) j
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, hi, Algebra.algebraMap_eq_smul_one]

omit [α.PreservesStar] in
theorem scalarLift_sq {a : Matrix d d ℂ} (ha : a * a = 1) :
    scalarLift α a * scalarLift α a = 1 := by
  rw [scalarLift, ← map_mul, ha, map_one]

variable [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem transferPairing_star (deg : X → ZMod 2) {Jc : Matrix d d ℂ} (h : Jcᴴ = Jc) :
    star (transferPairing α deg Jc) = transferPairing α deg Jc :=
  pair_star deg (scalarLift_selfAdjoint h)

omit [α.PreservesStar] in
theorem transferPairing_sq (deg : X → ZMod 2) {Jc : Matrix d d ℂ} (h : Jc * Jc = 1) :
    transferPairing α deg Jc * transferPairing α deg Jc = 1 :=
  pair_sq deg (scalarLift_sq h)

end Novikov.Cut
