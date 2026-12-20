module

public import NovikovDefinitions.CutAlgebra
public import Mathlib

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Matrix Matrix.Norms.Operator

namespace Novikov.Cut

section Signed

variable {X R : Type*} [DecidableEq X] [Ring R]

def oddPair (deg : X → ZMod 2) (i : X × X) : Prop := deg i.1 = 1 ∧ deg i.2 = 1

open scoped Classical in
def signed (deg : X → ZMod 2) (i : X × X) (v : R) : R := if oddPair deg i then -v else v

def pair (deg : X → ZMod 2) (J : R) : Matrix (X × X) (X × X) R :=
  Matrix.of fun i j => if i.swap = j then signed deg i J else 0

end Signed

variable {d G A X : Type*} [Group G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype d] [DecidableEq d]

scoped instance realNormedAlgebra : NormedAlgebra ℝ (CutAlgebra α) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

scoped instance realStarModule : StarModule ℝ (CutAlgebra α) where
  star_smul r a := by
    change star ((r:ℂ) • a) = (↑(star r):ℂ) • star a
    simp

def scalarLift (α : IsometricAction ℂ G A) (a : Matrix d d ℂ) :
    Matrix d d (CutAlgebra α) := (algebraMap ℂ (CutAlgebra α)).mapMatrix a

variable [Fintype X] [DecidableEq X]

def transferPairing (α : IsometricAction ℂ G A) (deg : X → ZMod 2) (Jc : Matrix d d ℂ) :=
  pair deg (scalarLift α Jc)

end Novikov.Cut
