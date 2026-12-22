module

public import Novikov.TopologicalBordism.SmoothSignature
public import Novikov.ProjectivePontryaginNumbers
public import Novikov.HirzebruchNewtonCoefficient

@[expose] public section

noncomputable section

open CategoryTheory Novikov.PontryaginDef

namespace Novikov.HomotopySphere.EvenSurgery

theorem ordinarySignature_ne_zero_of_pontryagin (j : ℕ)
    (M : ClosedOrientedManifold.{0} (4 * (j + 1))) (hM : IsSmoothAtlas M) [Nonempty M.space]
    (p : ∀ i : Fin (j + 1), rationalCohomology M.space (4 * (i.val + 1)))
    (hp : ∀ i : Fin (j + 1), IsSmoothRationalPontryagin M i.val (p i))
    (low : ∀ i : Fin (j + 1), i.val < j → p i = 0)
    (top : p (Fin.last j) M.rationalFundamentalClass ≠ 0) : ordinarySignature M ≠ 0 := by
  classical
  intro zero
  have h := smooth_ordinarySignature_eq_hirzebruchNumber_of_pos j M hM
    (hirzebruchClassFromPontryagin M.space (j + 1) (j + 1) p) ⟨p, hp, rfl⟩
  rw [zero, Int.cast_zero] at h
  have coeff : (hirzebruchLPolynomial (j + 1) (j + 1)).coeff (Finsupp.single (Fin.last j) 1) ≠ 0 :=
    hirzebruchLPolynomial_linearCoeff_ne_zero (j + 1) (Fin.last j)
  unfold hirzebruchClassFromPontryagin at h
  rw [characteristicClassOfPolynomial_eval, Finset.sum_eq_single (Finsupp.single (Fin.last j) 1)]
    at h
  · have value : (∏ k, evenClass M.space (p k) ^ (Finsupp.single (Fin.last j) 1) k) =
        evenClass M.space (p (Fin.last j)) := by
      rw [Finset.prod_eq_single (Fin.last j)]
      · rw [Finsupp.single_eq_same, pow_one]
      · intro k _ hk
        rw [Finsupp.single_eq_of_ne hk, pow_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [value, ← apply_eq_evenEvaluation M.space (n := 2 * (j + 1)) (by omega)] at h
    exact mul_ne_zero coeff top h.symm
  · intro d hd ne
    rcases hirzebruchLPolynomial_support_linear_or_lower (j + 1) (Fin.last j) d hd with h | lower
    · exact absurd h ne
    have nz : d ≠ 0 := by
      rintro rfl
      have w := hirzebruchLPolynomial_weightedHomogeneous (j + 1) (j + 1)
        (MvPolynomial.mem_support_iff.mp hd)
      rw [map_zero] at w
      omega
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr nz
    have : (∏ k, evenClass M.space (p k) ^ d k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      have zeroClass : evenClass M.space (0 : rationalCohomology M.space (4 * (k.val + 1))) = 0 := by
        rw [evenClass_of M.space (n := 2 * (k.val + 1)) (by omega)]
        have cast0 : ∀ (a b : ℕ) (h : a = b), (h ▸ (0 : rationalCohomology M.space a)) =
            (0 : rationalCohomology M.space b) := by
          rintro a _ rfl
          rfl
        rw [cast0]
        exact map_zero _
      rw [low k (lower k hk), zeroClass, zero_pow (Finsupp.mem_support_iff.mp hk)]
    rw [this, map_zero, mul_zero]
  · intro h
    exact absurd (MvPolynomial.notMem_support_iff.mp h) coeff

end Novikov.HomotopySphere.EvenSurgery
