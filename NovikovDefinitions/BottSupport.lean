module

public import Mathlib
public import NovikovDefinitions.CutAlgebra
public import NovikovDefinitions.BottGaps

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Bost WithLp

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A}

def Supported (S : Set G) (a : CrossedProduct α) : Prop := ∀ g ∉ S, a g = 0

def EntrySupported (S : Set G) (a : CutAlgebra α) : Prop :=
  ((ofLp a).fst ≠ 0 → (1 : G) ∈ S) ∧ Supported S (ofLp a).snd

variable {ι : Type*} [Fintype ι]

def MatrixSupported (S : ι → ι → Set G) (M : Matrix ι ι (CutAlgebra α)) : Prop :=
  ∀ i k, EntrySupported (S i k) (M i k)

def MatchSet (z : ι → EFin G) {m : ℕ} (t : ℕ → ℝ) (i k : ι) : Set G :=
  {g | ∀ j ∈ Finset.Icc 1 m, 6 * delta m ≤ t j →
    topSet (z i) j = (topSet (z k) j).map (MulAction.toPerm g).toEmbedding}

end Novikov.Cut
