module

public import Novikov.PathZeroFaceCompression

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Function

variable {G : Type*} [Group G]

def mergeTuple {n : ℕ} (i : Fin (n+1)) (g : Fin (n+2)→G) : Fin (n+1)→G :=
  update (fun j => g (i.succ.succAbove j)) i (g i.castSucc*g i.succ)

def splitTuple {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) (a : G) : Fin (n+2)→G :=
  i.succ.insertNth (a⁻¹*g i) (update g i a)

theorem succAbove_succ_at {n : ℕ} (i : Fin (n+1)) :
    i.succ.succAbove i = i.castSucc := by
  apply Fin.succAbove_of_castSucc_lt
  exact Fin.castSucc_lt_succ

theorem mergeTuple_splitTuple {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) (a : G) :
    mergeTuple i (splitTuple i g a) = g := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [mergeTuple,splitTuple]
  · simp [mergeTuple,splitTuple,hj]

theorem splitTuple_mergeTuple {n : ℕ} (i : Fin (n+1)) (g : Fin (n+2)→G) :
    splitTuple i (mergeTuple i g) (g i.castSucc) = g := by
  funext j
  refine i.succ.succAboveCases ?_ (fun k => ?_) j
  · simp [splitTuple,mergeTuple]
  · by_cases hk : k=i
    · subst k
      simp [splitTuple]
    · simp [splitTuple,mergeTuple,hk]

def tupleCompressionEquiv (G : Type*) [Group G] {n : ℕ} (i : Fin (n+1)) :
    ((Fin (n+1)→G)×G) ≃ (Fin (n+2)→G) where
  toFun z := splitTuple i z.1 z.2
  invFun g := (mergeTuple i g,g i.castSucc)
  left_inv z := by
    rcases z with ⟨g,a⟩
    apply Prod.ext
    · exact mergeTuple_splitTuple i g a
    · change splitTuple i g a i.castSucc=a
      simp [splitTuple]
  right_inv g := splitTuple_mergeTuple i g

theorem splitTuple_castSucc {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) (a : G) :
    splitTuple i g a i.castSucc = a := by simp [splitTuple]

theorem splitTuple_succ {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) (a : G) :
    splitTuple i g a i.succ = a⁻¹*g i := by simp [splitTuple]

theorem splitTuple_before {n : ℕ} (i j : Fin (n+1)) (hj : j < i) (g : Fin (n+1)→G) (a : G) :
    splitTuple i g a j.castSucc = g j := by
  have h : j.castSucc < i.succ := by change j.val < i.val+1; omega
  have he := Fin.succAbove_of_castSucc_lt i.succ j h
  rw [← he]
  simp [splitTuple,ne_of_lt hj]

theorem splitTuple_after {n : ℕ} (i j : Fin (n+1)) (hj : i < j) (g : Fin (n+1)→G) (a : G) :
    splitTuple i g a j.succ = g j := by
  have h : i.succ ≤ j.castSucc := by change i.val+1≤j.val; omega
  have he := Fin.succAbove_of_le_castSucc i.succ j h
  rw [← he]
  simp [splitTuple,ne_of_gt hj]

def tuplePrefix {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) : List G :=
  List.ofFn fun j : Fin i.val => g ⟨j.val,by omega⟩

def tupleSuffix {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) : List G :=
  List.ofFn fun j : Fin (n-i.val) => g ⟨i.val+1+j.val,by omega⟩

omit [Group G] in
theorem ofFn_tuple_split {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) :
    List.ofFn g = tuplePrefix i g ++ [g i] ++ tupleSuffix i g := by
  rw [List.ofFn_congr (show n+1=i.val+(n-i.val+1) by omega),List.ofFn_add,List.ofFn_succ]
  simp only [tuplePrefix,tupleSuffix,List.append_assoc,List.singleton_append]
  congr 2
  apply congrArg List.ofFn
  funext j
  congr 1
  apply Fin.ext
  simp [Fin.natAdd,Fin.cast,Fin.succ]
  omega

theorem ofFn_splitTuple {n : ℕ} (i : Fin (n+1)) (g : Fin (n+1)→G) (a : G) :
    List.ofFn (splitTuple i g a) = tuplePrefix i g ++ [a,a⁻¹*g i] ++ tupleSuffix i g := by
  rw [List.ofFn_congr (show n+2=i.val+(n-i.val+2) by omega),List.ofFn_add,List.ofFn_succ,List.ofFn_succ]
  simp only [tuplePrefix,tupleSuffix,List.append_assoc,List.cons_append,List.nil_append]
  congr 2
  · funext j
    let k : Fin (n+1) := ⟨j.val,by omega⟩
    have hk : k < i := by exact Fin.lt_def.mpr j.isLt
    change splitTuple i g a k.castSucc = g k
    exact splitTuple_before i k hk g a
  · exact splitTuple_castSucc i g a
  · congr 1
    · exact splitTuple_succ i g a
    · apply congrArg List.ofFn
      funext j
      let k : Fin (n+1) := ⟨i.val+1+j.val,by omega⟩
      have hk : i < k := by exact Fin.lt_def.mpr (by dsimp [k]; omega)
      have he : Fin.cast (by omega : i.val+(n-i.val+2)=n+2) (Fin.natAdd i.val j.succ.succ) = k.succ := by
        apply Fin.ext
        simp [k,Fin.natAdd,Fin.cast,Fin.succ]
        omega
      rw [he,splitTuple_after i k hk]

end Novikov.PathCalculus
