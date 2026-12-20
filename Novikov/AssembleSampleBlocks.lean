module

public import NovikovDefinitions.SamplePairing
public import Novikov.BlockSlices

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Cut Matrix
open scoped Matrix.Norms.Operator Classical

variable {I X d D R : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]

section Assemble

variable [Ring R] (e : I × d ≃ D)

local notation "U" => (X × X)
local notation "C" => Matrix d d R
local notation "S" => Matrix U U C

theorem assembleSampleBlocks_apply (v : Matrix I I S) (x y : U) (i j : D) :
    assembleSampleBlocks e v x y i j = v (e.symm i).1 (e.symm j).1 x y (e.symm i).2 (e.symm j).2 := rfl

theorem blockSlice_assembleSampleBlocks (v : Matrix I I S) (t : I × I) :
    blockSlice (fun i a => e (i,a)) t (assembleSampleBlocks e v) = v t.1 t.2 := by
  ext x y a b
  change assembleSampleBlocks e v x y (e (t.1,a)) (e (t.2,b)) = v t.1 t.2 x y a b
  rw [assembleSampleBlocks_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem assembleSampleBlocks_star [StarRing R] (v : Matrix I I S) :
    assembleSampleBlocks e (star v) = star (assembleSampleBlocks e v) := rfl

theorem continuous_assembleSampleBlocks [TopologicalSpace R] : Continuous (assembleSampleBlocks (X:=X) (R:=R) e) := by
  apply continuous_matrix
  intro x y
  apply continuous_matrix
  intro i j
  simp only [assembleSampleBlocks_apply]
  fun_prop

end Assemble

end Novikov.PathCalculus
