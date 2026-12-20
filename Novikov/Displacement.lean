module

public import Novikov.Keep

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov.Cut

variable {G X Y : Type*}

theorem dist2_fin {a b : EFin G} (S : Finset G)
    (ha : a.val.support ⊆ (S : Set G)) (hb : b.val.support ⊆ (S : Set G)) :
    dist2 a b = dist (WithLp.toLp 2 (fun g : S => a.val g) : EuclideanSpace ℝ S)
      (WithLp.toLp 2 (fun g : S => b.val g)) := by
  have hs : Function.support (fun g => (a.val g - b.val g)^2) ⊆ (S : Set G) := by
    intro g hg
    by_contra hn
    exact hg (by simp [Function.notMem_support.mp (fun h => hn (ha h)),
      Function.notMem_support.mp (fun h => hn (hb h))])
  rw [dist2, finsum_eq_sum_of_support_subset _ hs, ← Finset.sum_attach,
    PiLp.dist_eq_of_L2]
  simp only [Real.dist_eq, sq_abs]
  rfl

theorem dist2_triangle (a b c : EFin G) : dist2 a c ≤ dist2 a b + dist2 b c := by
  let S := supportPair a b ∪ c.property.2.1.toFinset
  have ha : a.val.support ⊆ (S : Set G) := by intro g hg; simp [S, supportPair, hg]
  have hb : b.val.support ⊆ (S : Set G) := by intro g hg; simp [S, supportPair, hg]
  have hc : c.val.support ⊆ (S : Set G) := by intro g hg; simp [S, hg]
  rw [dist2_fin S ha hc, dist2_fin S ha hb, dist2_fin S hb hc]
  exact dist_triangle _ _ _

theorem dist2_comm (a b : EFin G) : dist2 a b = dist2 b a := by
  unfold dist2
  congr 1
  congr 1
  funext g
  ring

variable [Group G] {m : ℕ}

theorem dist2_translate (g : G) (a b : EFin G) :
    dist2 (translate g a) (translate g b) = dist2 a b := by
  unfold dist2
  exact congrArg Real.sqrt (finsum_comp_equiv (MulAction.toPerm g⁻¹)
    (f := fun i => (a.val i - b.val i)^2))

namespace SamplePosition

def bad (s : SamplePosition X G m) (r : ℝ) (i : X) (p : ℝ) (y : EFin G) : Prop :=
  min (s.q i) p ≤ 0.72 ∨ r / 2 < dist2 (s.μ i) y

theorem bad_of_not_keep (s : SamplePosition X G m) {r : ℝ} {g : G} {i j : X}
    {p : ℝ} {y : EFin G} (hq : |s.q j - p| < 0.01)
    (hπ : 0.72 < p → dist2 y (translate g (s.μ j)) ≤ r / 4)
    (h : ¬s.keepOne r i j g) :
    s.bad r i p y := by
  by_contra hn
  simp only [bad, not_or, not_le, not_lt, lt_min_iff] at hn
  have ht := dist2_triangle (s.μ i) y (translate g (s.μ j))
  have hr : 0 ≤ r := by linarith [show 0 ≤ dist2 (s.μ i) y from Real.sqrt_nonneg _]
  exact h ⟨by linarith [hn.1.1], by linarith [hn.1.2, (abs_lt.mp hq).1],
    by linarith [hπ hn.1.2, hn.2]⟩

theorem bad_second_of_not_keep (s : SamplePosition X G m) {r : ℝ} {g : G} {i j : X}
    {p : ℝ} {y : EFin G} (hq : |s.q j - p| < 0.01)
    (hπ : 0.72 < p → dist2 y (s.μ j) ≤ r / 4)
    (h : ¬s.keepOne r j i g) :
    min (s.q i) p ≤ 0.72 ∨ r / 2 < dist2 (translate g (s.μ i)) y := by
  have hh := s.bad_of_not_keep (g := g⁻¹) (i := i) (j := j) (y := translate g⁻¹ y)
    hq (fun hp => (dist2_translate _ _ _).trans_le (hπ hp))
    (mt (s.keepOne_reverse r j i g).mpr h)
  rw [bad, ← dist2_translate g (s.μ i), ← translate_mul, mul_inv_cancel, translate_one] at hh
  exact hh

end SamplePosition

end Novikov.Cut
