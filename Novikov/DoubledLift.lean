module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Novikov.LTheory

variable {R : Type*} [Ring R] [StarRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]

def doubledLiftMatrix (x : Matrix κ κ R) : Matrix (κ ⊕ κ) (κ ⊕ κ) R :=
  fromBlocks (x+x-x*x*x) (x*x-1) (1-x*x) x

def doubledLiftInverse (x : Matrix κ κ R) : Matrix (κ ⊕ κ) (κ ⊕ κ) R :=
  fromBlocks x (1-x*x) (x*x-1) (x+x-x*x*x)

omit [StarRing R] in
theorem doubledLift_mul (x : Matrix κ κ R) : doubledLiftMatrix x*doubledLiftInverse x=1 := by
  rw [doubledLiftMatrix,doubledLiftInverse,fromBlocks_multiply,← fromBlocks_one]
  simp only [fromBlocks_inj]
  constructor
  · noncomm_ring
  constructor
  · noncomm_ring
  constructor <;> noncomm_ring

omit [StarRing R] in
theorem doubledLift_inverse_mul (x : Matrix κ κ R) : doubledLiftInverse x*doubledLiftMatrix x=1 := by
  rw [doubledLiftMatrix,doubledLiftInverse,fromBlocks_multiply,← fromBlocks_one]
  simp only [fromBlocks_inj]
  constructor
  · noncomm_ring
  constructor
  · noncomm_ring
  constructor <;> noncomm_ring

theorem map_doubledLiftMatrix {S : Type*} [Ring S] [StarRing S]
    (f : R →⋆ₙ+* S) (hf : f 1=1) (x : Matrix κ κ R)
    (h : x.map f * x.map f=1) :
    (doubledLiftMatrix x).map f=fromBlocks (x.map f) 0 0 (x.map f) := by
  simp [doubledLiftMatrix,fromBlocks_map,Matrix.map_mul,Matrix.map_one _ (map_zero f) hf,
    Matrix.map_sub,Matrix.map_add,h]

theorem map_doubledLiftInverse {S : Type*} [Ring S] [StarRing S]
    (f : R →⋆ₙ+* S) (hf : f 1=1) (x : Matrix κ κ R)
    (h : x.map f * x.map f=1) :
    (doubledLiftInverse x).map f=fromBlocks (x.map f) 0 0 (x.map f) := by
  simp [doubledLiftInverse,fromBlocks_map,Matrix.map_mul,Matrix.map_one _ (map_zero f) hf,
    Matrix.map_sub,Matrix.map_add,h]

end Novikov.LTheory
