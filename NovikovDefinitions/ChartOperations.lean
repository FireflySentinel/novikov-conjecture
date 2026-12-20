module

public import NovikovDefinitions.Charts

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Function
open scoped BigOperators ContDiff NNReal Classical

namespace Novikov.PathCalculus

namespace Chart

variable {G : Type*} {n : ℕ}

def append (c : Chart G n) (g : G) (u : ℝ≥0) : Chart G (n+1) where
  labels := Fin.snoc c.labels g
  cuts := Fin.snoc (α := fun _ => ℝ) (fun i => c.cuts i - u) (-u)
  ordered := by
    intro i j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro _; rfl
      · intro _; simp [Fin.snoc_castSucc, Fin.snoc_last, c.nonpos]
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij; exact (not_le_of_gt (Fin.castSucc_lt_last j') hij).elim
      · intro hij
        simp only [Fin.snoc_castSucc]
        exact sub_le_sub_right (c.ordered (by exact hij)) _
  nonpos := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc]
      linarith [c.nonpos i', u.property]

variable [Group G]

def translate (g : G) (c : Chart G n) : Chart G n := { c with labels := (g * c.labels ·) }

end Chart


end Novikov.PathCalculus

