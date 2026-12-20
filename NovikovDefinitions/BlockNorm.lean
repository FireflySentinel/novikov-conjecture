module

public import NovikovDefinitions.CutAlgebra
public import NovikovDefinitions.Domination
public import Mathlib

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Matrix.Norms.Operator

namespace Novikov.Cut

variable {d X G A : Type*} [Fintype d] [NonUnitalCStarAlgebra A]

def cNorm (a : Matrix d d A) : ℝ :=
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  ‖CStarMatrix.ofMatrix a‖

variable [Group G] {α : IsometricAction ℂ G A}

def scalarBlock (a : Matrix d d (CutAlgebra α)) : Matrix d d ℂ :=
  a.map fun b => (ofLp b).fst

def coeffBlock (a : Matrix d d (CutAlgebra α)) (g : G) : Matrix d d A :=
  a.map fun b => (ofLp b).snd g

def blockNorm (a : Matrix d d (CutAlgebra α)) : ℝ :=
  cNorm (scalarBlock a) + ∑' g, cNorm (coeffBlock a g)

variable [Fintype X]

local notation "T" => Matrix (X × X) (X × X) (Matrix d d (CutAlgebra α))

def pairNorm (a : T) : ℝ := domNorm (a.map blockNorm)

end Novikov.Cut
