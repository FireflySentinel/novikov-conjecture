module

public import NovikovDefinitions.Positions

public import Novikov.BottGaps
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov.Cut

variable {X : Type*}

theorem finite_union_support (z y : EFin X) :
    (z.val.support ∪ y.val.support).Finite :=
  z.property.2.1.union y.property.2.1

def supportPair (z y : EFin X) := (finite_union_support z y).toFinset

theorem mem_supportPair_left (z y : EFin X) : z.val.support ⊆ (supportPair z y : Set X) := by
  intro x hx
  simp [supportPair, hx]

theorem mem_supportPair_right (z y : EFin X) : y.val.support ⊆ (supportPair z y : Set X) := by
  intro x hx
  simp [supportPair, hx]

theorem sum_probability (z : EFin X) (S : Finset X) (hz : z.val.support ⊆ (S : Set X)) :
    ∑ x ∈ S, z.val x = 1 :=
  (finsum_eq_sum_of_support_subset _ hz).symm.trans z.property.2.2

theorem dist1_eq_sum {z y : EFin X} {S : Finset X} (hz : z.val.support ⊆ (S : Set X))
    (hy : y.val.support ⊆ (S : Set X)) : dist1 z y = ∑ x ∈ S, |z.val x - y.val x| := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra hn
  exact hx (by simp [Function.notMem_support.mp (fun h => hn (hz h)),
    Function.notMem_support.mp (fun h => hn (hy h))])

theorem dist1_le_two (z y : EFin X) : dist1 z y ≤ 2 := by
  let S := supportPair z y
  have hz := mem_supportPair_left z y
  have hy := mem_supportPair_right z y
  rw [dist1_eq_sum hz hy]
  calc
    _ ≤ ∑ x ∈ S, (z.val x + y.val x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa [abs_of_nonneg (z.property.1 x), abs_of_nonneg (y.property.1 x)]
        using abs_sub (z.val x) (y.val x)
    _ = 2 := by rw [Finset.sum_add_distrib, sum_probability z S hz, sum_probability y S hy]; norm_num

theorem average_support (z y : EFin X) :
    Function.support (fun x => (z.val x + y.val x) / 2) ⊆ z.val.support ∪ y.val.support := by
  intro x hx
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  exact hx (by simp [h.1, h.2])

@[simp] theorem average_apply (z y : EFin X) (x : X) :
    (average z y).val x = (z.val x + y.val x) / 2 := rfl

theorem average_comm (z y : EFin X) : average z y = average y z := by
  apply Subtype.ext
  funext x
  simp [add_comm]

theorem average_card (z y : EFin X) :
    (average z y).val.support.ncard ≤ z.val.support.ncard + y.val.support.ncard :=
  (Set.ncard_le_ncard (average_support z y) (finite_union_support z y)).trans
    (Set.ncard_union_le _ _)

theorem dist1_average (z y u v : EFin X) :
    dist1 (average z y) (average u v) ≤ (dist1 z u + dist1 y v) / 2 := by
  let S := supportPair z u ∪ supportPair y v
  have hz : z.val.support ⊆ (S : Set X) := by intro x hx; simp [S, supportPair, hx]
  have hy : y.val.support ⊆ (S : Set X) := by intro x hx; simp [S, supportPair, hx]
  have hu : u.val.support ⊆ (S : Set X) := by intro x hx; simp [S, supportPair, hx]
  have hv : v.val.support ⊆ (S : Set X) := by intro x hx; simp [S, supportPair, hx]
  have hl : (average z y).val.support ⊆ (S : Set X) :=
    (average_support z y).trans (Set.union_subset hz hy)
  have hr : (average u v).val.support ⊆ (S : Set X) :=
    (average_support u v).trans (Set.union_subset hu hv)
  rw [dist1_eq_sum hl hr, dist1_eq_sum hz hu, dist1_eq_sum hy hv, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [average_apply, average_apply, ← sub_div, add_sub_add_comm, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

def dist2 (z y : EFin X) := Real.sqrt (∑ᶠ x, (z.val x - y.val x) ^ 2)

theorem dist1_le_sqrt_card_mul_dist2 {z y : EFin X} {m : ℕ}
    (hz : z.val.support.ncard ≤ m) (hy : y.val.support.ncard ≤ m) :
    dist1 z y ≤ Real.sqrt (2 * m) * dist2 z y := by
  let S := supportPair z y
  have hs : S.card ≤ 2 * m := by
    have he : S.card = (z.val.support ∪ y.val.support).ncard := by
      simp [S, supportPair, Set.ncard_eq_toFinset_card _ (finite_union_support z y)]
    rw [he, two_mul]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hz hy)
  have hf : Function.support (fun x => (z.val x - y.val x) ^ 2) ⊆ (S : Set X) := by
    intro x hx
    by_contra h
    simp only [S, supportPair, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_union,
      Function.mem_support, not_or, not_not] at h
    exact hx (by simp [h.1, h.2])
  rw [dist1_eq_sum (mem_supportPair_left z y) (mem_supportPair_right z y), dist2,
    finsum_eq_sum_of_support_subset _ hf]
  have h := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1:ℝ)) (fun x => |z.val x - y.val x|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hs))
    (Real.sqrt_nonneg _))

variable {G : Type*} [Group G]

theorem translate_average (g : G) (z y : EFin G) :
    translate g (average z y) = average (translate g z) (translate g y) := rfl

theorem translate_support_card (g : G) (z : EFin G) :
    (translate g z).val.support.ncard = z.val.support.ncard := by
  change ((MulAction.toPerm g⁻¹) ⁻¹' z.val.support).ncard = _
  exact Set.ncard_preimage_of_injective_subset_range (MulAction.toPerm g⁻¹).injective
    (by rw [(MulAction.toPerm g⁻¹).surjective.range_eq]; exact Set.subset_univ _)

theorem kept_displacement {z y u v : EFin G} {g : G} {m : ℕ} {r : ℝ}
    (hz : z.val.support.ncard ≤ m) (hy : y.val.support.ncard ≤ m)
    (hu : u.val.support.ncard ≤ m) (hv : v.val.support.ncard ≤ m)
    (h₁ : dist2 z (translate g u) ≤ r) (h₂ : dist2 y (translate g v) ≤ r) :
    dist1 (average z y) (translate g (average u v)) ≤ Real.sqrt (2 * m) * r := by
  rw [translate_average]
  have h : 0 ≤ Real.sqrt (2 * (m:ℝ)) := Real.sqrt_nonneg _
  refine (dist1_average _ _ _ _).trans ?_
  have hx := (dist1_le_sqrt_card_mul_dist2 hz ((translate_support_card g u).trans_le hu)).trans
    (mul_le_mul_of_nonneg_left h₁ h)
  have hx' := (dist1_le_sqrt_card_mul_dist2 hy ((translate_support_card g v).trans_le hv)).trans
    (mul_le_mul_of_nonneg_left h₂ h)
  linarith

end Novikov.Cut
