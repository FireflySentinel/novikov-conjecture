module

public import NovikovDefinitions.FormalSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

namespace Novikov.Formal

open PowerSeries Word

namespace Ser

def yy : Ser := X * C (gen .y)

def curvature (w : Ser) : Ser := oo + D w + w*w

def upsilon (w : Ser) : Ser := yy + w*hh + hh*w

def symH (f : Ser) : Ser := (1/2 : ℝ) • (hh*f + f*hh)

def correction (w : Ser) : Ser := symH (curvature w)

def iterate : ℕ → Ser
  | 0 => 0
  | n+1 => iterate n + correction (iterate n)

def sLimit (a : ℕ → Ser) : Ser := mk fun n => coeff n (a (n+1))

def W : Ser := sLimit iterate

def U : Ser := upsilon W

def geom (u : Ser) (j : ℕ) : Ser := ∑ i ∈ Finset.range j, u ^ i

def V : Ser := sLimit (geom U)

def k : Ser := -symH V

end Ser

def cutoff (t : ℝ) : ℝ := Real.smoothTransition (7-t)

def sideCutoff (t : ℝ) : ℝ := Real.smoothTransition ((t-2)/2)

end Novikov.Formal
