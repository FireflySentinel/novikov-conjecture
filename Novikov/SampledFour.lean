module

public import NovikovDefinitions.SamplePairing
public import Novikov.AssembleSampleBlocks
public import Novikov.Projection
public import Novikov.InitialBlocks

@[expose] public section

noncomputable section

namespace Novikov.Cut

open PathCalculus Sampling Matrix
open scoped Matrix.Norms.Operator

variable {X R : Type*} [Fintype X] [DecidableEq X] {d : Type} [Fintype d] [DecidableEq d]

local notation "U" => (X × X)
local notation "C" => Matrix d d R
local notation "S" => Matrix U U C
local notation "F" => Matrix (Fin 4) (Fin 4) S

section Algebra

variable [Ring R]

theorem blockSlice_sampledFour (V : F) (t : Four × Four) :
    blockSlice slot t (sampledFour V) = V (fourNumber t.1) (fourNumber t.2) := by
  have e : ∀ k : Four, ∀ i : d, slot k i = fourSlot d (fourNumber k,i) := by
    rintro (((k|k)|k)|k) i <;> rfl
  have h := blockSlice_assembleSampleBlocks (fourSlot d) V (fourNumber t.1,fourNumber t.2)
  have se : ∀ k : Four, slot k = fun i : d => fourSlot d (fourNumber k,i) := fun k => funext (e k)
  simpa only [sampledFour,blockSlice,se] using h

theorem sampledFour_initial :
    sampledFour (projectionZero : F) = initialRaw := by
  ext x y i j
  change assembleSampleBlocks (fourSlot d) projectionZero x y i j = _
  rw [assembleSampleBlocks_apply]
  rcases i with ((i|i)|i)|i <;> rcases j with ((j|j)|j)|j <;>
    by_cases h : x = y <;> simp [fourSlot,projectionZero,initialRaw,h,Matrix.one_apply]

def sampledBlockPairing (J : S) : F := !![0,J,0,0; J,0,0,0; 0,0,J,0; 0,0,0,-J]

theorem sampledFour_pairing (deg : X → ZMod 2) (J : C) :
    sampledFour (sampledBlockPairing (pair deg J)) = pair deg (fourPairing J) := by
  ext x y i j
  change assembleSampleBlocks (fourSlot d) (sampledBlockPairing (pair deg J)) x y i j = _
  rw [assembleSampleBlocks_apply]
  by_cases h : x.swap = y
  · by_cases ho : oddPair deg x <;>
      rcases i with ((i|i)|i)|i <;> rcases j with ((j|j)|j)|j <;>
      simp [fourSlot,sampledBlockPairing,fourPairing,HermitianFormData.exchangeForm,pair,signed,h,ho]
  · rcases i with ((i|i)|i)|i <;> rcases j with ((j|j)|j)|j <;>
      simp [fourSlot,sampledBlockPairing,pair,h]

theorem sampledFour_orthogonal [StarRing R] (deg : X → ZMod 2) (J : C) (V : F)
    (h : star V * sampledBlockPairing (pair deg J) = sampledBlockPairing (pair deg J) * V) :
    star (sampledFour V) * pair deg (fourPairing J) =
      pair deg (fourPairing J) * sampledFour V := by
  have a := congrArg sampledFour h
  rw [map_mul,map_mul,sampledFour_pairing] at a
  exact a

end Algebra

theorem rearrangeFour_sampledFour_flat [NormedRing R] [NormedAlgebra ℝ R] (a : S) :
    rearrangeFour (sampledFour (projectionFlat a)) = flatApproximation a := by
  ext i j k l
  rcases i with ((i|i)|i)|i <;> rcases j with ((j|j)|j)|j <;> rfl

theorem continuous_sampledFour [NormedRing R] :
    Continuous (sampledFour (X:=X) (d:=d) (R:=R)) :=
  continuous_assembleSampleBlocks (fourSlot d)

end Novikov.Cut
