module

public import NovikovDefinitions.FormalSolution
public import NovikovDefinitions.IntegratedWords

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Novikov.Formal Novikov.Formal.Ser

def localChoices : Letter → List (ℝ × OperatorLetter)
  | .h => [(1/2, ⟨.H,.x⟩),(1/2,⟨.H,.y⟩)]
  | .y => [(1/2, ⟨.Y,.x⟩),(1/2,⟨.Y,.y⟩)]
  | .o => [(1, ⟨.O,.x⟩),(1,⟨.O,.y⟩)]

def substitute : List Letter → List (ℝ × OperatorWord)
  | [] => [(1,[])]
  | l::u => (localChoices l).flatMap fun q => (substitute u).map fun r => (q.1*r.1,q.2::r.2)

def lLen (u : List Letter) : ℕ := u.count .h + u.count .y

def cutMultiplier {m : ℕ} (a : ℝ) : Times m → ℝ := fun u => a * cutoff (totalTime u)

def substituteWord (a : Ser) (m : ℕ) (u : FreeMonoid Letter)
    (hu : len u = m) (q : {q // q ∈ substitute u.toList}) : IntegratedWord m where
  word := q.1.2
  length_eq := by
    have aux (l : List Letter) (r : ℝ × OperatorWord) (hr : r ∈ substitute l) :
        wordIntervals r.2 = lLen l := by
      induction l generalizing r with
      | nil =>
        simp [substitute] at hr
        subst r
        rfl
      | cons a l ih =>
        obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
        have h := ih z hz
        cases a <;> simp [localChoices] at hp <;> rcases hp with rfl|rfl <;>
          simp [wordIntervals,OperatorKind.intervalCount,lLen] at h ⊢ <;> omega
    exact (aux _ _ q.2).trans hu
  multiplier := cutMultiplier ((layer a m u)*q.1.1)

end Novikov.IntegratedWords
