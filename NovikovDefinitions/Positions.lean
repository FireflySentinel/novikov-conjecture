module

public import Mathlib

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov.Cut

def EFin (G : Type*) := {f : G → ℝ // (∀ g, 0 ≤ f g) ∧ f.support.Finite ∧ ∑ᶠ g, f g = 1}

variable {X : Type*}

def dist1 (z z' : EFin X) : ℝ := ∑ᶠ x, |z.val x - z'.val x|

variable {G : Type*} [Group G] [MulAction G X]

def translate (g : G) (z : EFin X) : EFin X :=
  ⟨fun x => z.val (g⁻¹ • x), fun _ => z.property.1 _,
    z.property.2.1.preimage (MulAction.injective g⁻¹).injOn,
    (finsum_comp_equiv (MulAction.toPerm g⁻¹)).trans z.property.2.2⟩

def average (z y : EFin X) : EFin X := by
  let S := (z.property.2.1.union y.property.2.1).toFinset
  have hm : Function.support (fun x => (z.val x + y.val x) / 2) ⊆ (S : Set X) := by
    intro x hx
    by_contra h
    simp only [S, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_union, Function.mem_support,
      not_or, not_not] at h
    exact hx (by simp [h.1,h.2])
  refine ⟨fun x => (z.val x + y.val x) / 2, fun x =>
    div_nonneg (add_nonneg (z.property.1 x) (y.property.1 x)) (by norm_num),
      S.finite_toSet.subset hm,?_⟩
  have hz : z.val.support ⊆ (S : Set X) := fun _ h => by simp [S,h]
  have hy : y.val.support ⊆ (S : Set X) := fun _ h => by simp [S,h]
  rw [finsum_eq_sum_of_support_subset _ hm, ← Finset.sum_div, Finset.sum_add_distrib,
    ← finsum_eq_sum_of_support_subset _ hz, ← finsum_eq_sum_of_support_subset _ hy,
    z.property.2.2,y.property.2.2]
  norm_num

end Novikov.Cut
