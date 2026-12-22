module

public import Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

namespace Novikov.WallSurgery.Odd

theorem exists_finset_support_three {α π : Type*} (s : Finset α) (f : α → MonoidAlgebra ℤ π)
    (a b : MonoidAlgebra ℤ π) :
    ∃ S : Finset π, (∀ x ∈ s, (f x).coeff.support ⊆ S) ∧ a.coeff.support ⊆ S ∧
      b.coeff.support ⊆ S := by
  classical
  exact ⟨s.biUnion (fun x => (f x).coeff.support) ∪ a.coeff.support ∪ b.coeff.support,
    fun x hx => (Finset.subset_biUnion_of_mem (fun x => (f x).coeff.support) hx).trans
      (Finset.subset_union_left.trans Finset.subset_union_left),
    Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right⟩

end Novikov.WallSurgery.Odd
