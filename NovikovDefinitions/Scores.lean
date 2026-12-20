module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace Novikov

noncomputable section

def scoreKernel {G : Type*} [PseudoMetricSpace G] (r : ℝ) (x y : G) : ℝ :=
  min 1 (max 0 (2 - dist x y / r))

def scoreMass {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, |x i|

def scoreWeightedSquare {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ := ∑ i,(x i)^2 / w i

def scoreLambda (CG r η : ℝ) : ℝ := CG*(r+Real.log (1/η))/η

def scoreGlobalAction {G : Type*} [PseudoMetricSpace G] (r : ℝ) (x : G→₀ℝ) (i : G) : ℝ :=
  x.sum (fun j a=>scoreKernel r i j*a)

def scoreFiniteExtend {G : Type*} [DecidableEq G] (S : Finset G) (x : S→ℝ) : G→₀ℝ :=
  Finsupp.onFinset S (fun i=>if hi : i∈S then x ⟨i,hi⟩ else 0) (by
    intro i hi
    by_contra! h
    simp [h] at hi)

def scoreGlobalMass {G : Type*} (x : G→₀ℝ) : ℝ := x.sum (fun _ a=>|a|)

end

end Novikov
