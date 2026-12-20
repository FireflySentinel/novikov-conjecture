module

public import Novikov.PrefixCompression

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Function
open scoped NNReal

variable {G : Type*} [Group G]

theorem timeFunction_insert_before {n : ℕ} (i : Fin (n+1)) (v : Times n) (t : ℝ) (k : ℕ) (hk : k < i.val) :
    timeFunction (i.insertNth t v) k = timeFunction v k := by
  let j : Fin n := ⟨k,by omega⟩
  have h : j.castSucc < i := Fin.lt_def.mpr hk
  have he := Fin.succAbove_of_castSucc_lt i j h
  unfold timeFunction
  rw [dite_eq_left (by omega : k < n+1),dite_eq_left (by omega : k < n)]
  change Real.toNNReal ((i.insertNth t v : Times (n+1)) j.castSucc) = Real.toNNReal (v j)
  rw [← he,Fin.insertNth_apply_succAbove]

theorem timeFunction_insert_after {n : ℕ} (i : Fin (n+1)) (v : Times n) (t : ℝ) (k : ℕ)
    (hk : i.val ≤ k) (hk' : k < n) :
    timeFunction (i.insertNth t v) (k+1) = timeFunction v k := by
  let j : Fin n := ⟨k,hk'⟩
  have h : i ≤ j.castSucc := Fin.le_def.mpr hk
  have he := Fin.succAbove_of_le_castSucc i j h
  unfold timeFunction
  rw [dite_eq_left (by omega : k+1 < n+1),dite_eq_left hk']
  change Real.toNNReal ((i.insertNth t v : Times (n+1)) j.succ) = Real.toNNReal (v j)
  rw [← he,Fin.insertNth_apply_succAbove]

theorem incrementFunction_splitTuple_before {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) (a : G)
    (k : ℕ) (hk : k ≤ i.val) :
    incrementFunction (splitTuple i g a) k = update (incrementFunction g) i.val a k := by
  unfold incrementFunction
  rw [dite_eq_left (by omega : k < n+2)]
  by_cases h : k = i.val
  · subst k
    rw [update_self]
    change splitTuple i g a i.castSucc = a
    exact splitTuple_castSucc i g a
  · rw [update_of_ne h,dite_eq_left (by omega : k < n+1)]
    let j : Fin (n+1) := ⟨k,by omega⟩
    change splitTuple i g a j.castSucc = g j
    exact splitTuple_before i j (by change j.val < i.val; dsimp [j]; omega) g a

theorem incrementFunction_splitTuple_after {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) (a : G)
    (k : ℕ) (hk : i.val < k) (hk' : k < n+1) :
    incrementFunction (splitTuple i g a) (k+1) = incrementFunction g k := by
  unfold incrementFunction
  rw [dite_eq_left (by omega : k+1 < n+2),dite_eq_left hk']
  let j : Fin (n+1) := ⟨k,hk'⟩
  change splitTuple i g a j.succ = g j
  exact splitTuple_after i j (Fin.lt_def.mpr hk) g a

theorem incrementFunction_splitTuple_mid {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) (a : G) :
    incrementFunction (splitTuple i g a) (i.val+1) = a⁻¹*g i := by
  unfold incrementFunction
  rw [dite_eq_left (by omega : i.val+1 < n+2)]
  change splitTuple i g a i.succ = _
  exact splitTuple_succ i g a

theorem firstContext_splitTuple {n : ℕ} (l : OperatorWord) (i : Fin (n+1)) (hi : i.val=wordIntervals l)
    (v : Times n) (g : Fin (n+1)→G) (a : G) :
    firstContext l (i.insertNth 0 v) (splitTuple i g a) =
      expandedLeading (timeFunction v) (update (incrementFunction g) i.val a) l 0 0 := by
  unfold firstContext expandedLeading
  have he : splitTuple i g a 0 = update (incrementFunction g) i.val a 0 := by
    rw [← incrementFunction_splitTuple_before i g a 0 (Nat.zero_le _)]
    simp [incrementFunction]
  rw [he]
  congr 1
  apply expandAssignedAux_congr
  · intro k hk hk'
    apply timeFunction_insert_before i v 0 k
    omega
  · intro k hk hk'
    exact incrementFunction_splitTuple_before i g a k (by omega)

theorem lastContext_splitTuple {n : ℕ} (l r : OperatorWord) (i : Fin (n+1)) (hi : i.val=wordIntervals l)
    (hlen : wordIntervals l+wordIntervals r=n)
    (v : Times n) (g : Fin (n+1)→G) (a : G) :
    lastContext l r (i.insertNth 0 v) (splitTuple i g a) =
      .translation (a⁻¹*g i) :: expandAssignedAux (timeFunction v) (incrementFunction g) r i.val (1+i.val) := by
  unfold lastContext
  rw [← hi,show 1+i.val=i.val+1 by omega,incrementFunction_splitTuple_mid]
  congr 1
  rw [show i.val+1+1=(1+i.val)+1 by omega,expandAssignedAux_shift]
  rw [Nat.add_comm 1 i.val]
  apply expandAssignedAux_congr
  · intro k hk hk'
    exact timeFunction_insert_after i v 0 k hk (by omega)
  · intro k hk hk'
    exact incrementFunction_splitTuple_after i g a k (by omega) (by omega)

end Novikov.PathCalculus
