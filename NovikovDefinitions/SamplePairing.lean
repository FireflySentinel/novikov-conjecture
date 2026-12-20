module

public import Mathlib

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def exchangeForm (J : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 0 J J 0

end Novikov.HermitianFormData

namespace Novikov

open HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def freeHyperbolicPairing : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks 0 1 1 0

abbrev FourIndex (ι : Type*) := (((ι ⊕ ι) ⊕ ι) ⊕ ι)

def fourPairing (J : Matrix ι ι R) : Matrix (FourIndex ι) (FourIndex ι) R :=
  fromBlocks (fromBlocks (exchangeForm J) 0 0 J) 0 0 (-J)

end Novikov

namespace Novikov.PathCalculus

variable {I X d D R : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]

variable [Ring R] (e : I × d ≃ D)

local notation "U" => (X × X)
local notation "C" => Matrix d d R
local notation "S" => Matrix U U C

def assembleSampleBlocks : Matrix I I S ≃+* Matrix U U (Matrix D D R) :=
  (Matrix.compRingEquiv I U C).trans
    ((Matrix.reindexRingEquiv C (Equiv.prodComm I U)).trans
      ((Matrix.compRingEquiv U I C).symm.trans
        (((Matrix.compRingEquiv I d R).trans (Matrix.reindexRingEquiv R e)).mapMatrix)))

end Novikov.PathCalculus

namespace Novikov.Cut

open PathCalculus

abbrev Four := FourIndex Unit

def fourNumber : Four → Fin 4
  | .inl (.inl (.inl _)) => 0
  | .inl (.inl (.inr _)) => 1
  | .inl (.inr _) => 2
  | .inr _ => 3

def fourSlot (d : Type) : Fin 4 × d ≃ FourIndex d where
  toFun x := ![Sum.inl (.inl (.inl x.2)), .inl (.inl (.inr x.2)), .inl (.inr x.2),
    .inr x.2] x.1
  invFun
    | .inl (.inl (.inl i)) => (0,i)
    | .inl (.inl (.inr i)) => (1,i)
    | .inl (.inr i) => (2,i)
    | .inr i => (3,i)
  left_inv := by rintro ⟨i,j⟩; fin_cases i <;> rfl
  right_inv := by rintro (((i|i)|i)|i) <;> rfl

variable {X R : Type*} [Fintype X] [DecidableEq X] {d : Type} [Fintype d] [DecidableEq d]

local notation "U" => (X × X)
local notation "C" => Matrix d d R
local notation "S" => Matrix U U C
local notation "F" => Matrix (Fin 4) (Fin 4) S

variable [Ring R]

def sampledFour : F ≃+* Matrix U U (Matrix (FourIndex d) (FourIndex d) R) :=
  assembleSampleBlocks (fourSlot d)

end Novikov.Cut

namespace Novikov.Sampling

variable {R d S : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  [Fintype d] [DecidableEq d] [Fintype S] [DecidableEq S]

def initialRaw : Matrix S S (Matrix (FourIndex d) (FourIndex d) R) :=
  Matrix.diagonal fun _ => fromBlocks 0 0 0 1

end Novikov.Sampling
