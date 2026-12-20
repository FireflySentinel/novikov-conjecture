module

public import Novikov.PairEstimate

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

variable {G : Type*} [SeminormedGroup G] {κ : ℝ}

def coordinateCost (q : TraceChart G) (i : Fin (q.n+1)) : ℝ :=
  let b : Fin (q.n+1+1) → G := Fin.snoc q.labels (q.labels (Fin.last q.n))
  dist (b i.castSucc) (b i.succ)

theorem coordinateCost_nonneg (q : TraceChart G) (i : Fin (q.n+1)) :
    0 ≤ coordinateCost q i := dist_nonneg

theorem sum_coordinateCost (q : TraceChart G) :
    ∑ i, coordinateCost q i ≤ labelsVariation dist q.labels := by
  rw [Fin.sum_univ_castSucc]
  simp only [coordinateCost,← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.succ_last,
    Fin.snoc_last,dist_self,add_zero,labelsVariation]
  exact le_add_of_nonneg_right dist_nonneg

theorem subset_coordinateCost (q : TraceChart G) (I : Finset ℤ)
    (hI : I ⊆ chartAxes (q.n+1)) :
    ∑ i ∈ I, coordinateCost q (extendedIndex q i) ≤ labelsVariation dist q.labels := by
  have hi : Set.InjOn (extendedIndex q) I := by
    intro i h j h' e
    exact (extendedIndex_val q i (hI h)).symm.trans
      ((congrArg (fun a : Fin (q.n+1) => (a.val:ℤ)) e).trans (extendedIndex_val q j (hI h')))
  rw [← Finset.sum_image hi]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => coordinateCost_nonneg q i)) (sum_coordinateCost q)

def jumpConstant (κ : ℝ) : ℝ := 1 + 2/κ

theorem jumpConstant_ge_one (hκ : 0 < κ) : 1 ≤ jumpConstant κ :=
  le_add_of_nonneg_right (by positivity)

theorem jumpCost_exp (hκ : 0 < κ) {x : ℝ} (hx : 0 ≤ x) :
    1+x ≤ jumpConstant κ * Real.exp (κ/2*x) := by
  have h : x ≤ 2/κ * Real.exp (κ/2*x) := by
    refine le_trans (b:= 2/κ*(κ/2*x)) ?_ ?_
    · field_simp
      exact le_rfl
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)
  rw [jumpConstant,add_mul,one_mul]
  exact add_le_add (Real.one_le_exp_iff.mpr (by positivity)) h

theorem extendedJump_product_le (q : TraceChart G) (I : Finset ℤ)
    (hI : I ⊆ chartAxes (q.n+1)) (hκ : 0 < κ) :
    ∏ i ∈ I, extendedJump q i ≤ jumpConstant κ ^ I.card *
      Real.exp (κ/2 * labelsVariation dist q.labels) := by
  calc
    _ ≤ ∏ i ∈ I, (jumpConstant κ * Real.exp (κ/2 * coordinateCost q (extendedIndex q i))) :=
      Finset.prod_le_prod₀ (fun i _ => extendedJump_nonneg q i)
        (fun i _ => jumpCost_exp hκ (coordinateCost_nonneg q _))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (subset_coordinateCost q I hI) (by positivity)))
        (pow_nonneg (zero_le_one.trans (jumpConstant_ge_one hκ)) _)

omit [SeminormedGroup G] in
theorem FullChart.terminalTrace_eq [Group G] (p : FullChart G) (l : List (SingleLetter G)) :
    terminalTrace ⟨p.1,p.2.labels⟩ l = ⟨(p.terminal l).1,(p.terminal l).2.labels⟩ := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    rw [FullChart.terminal_cons]
    have h := ih (p.next a)
    cases a <;> exact h

theorem absoluteInsertReidx_subset {n m : ℕ} {I : Finset ℤ} (hI : I ⊆ chartAxes (n+m)) :
    I.image (absoluteInsertReidx n) ⊆ chartAxes (n+m+1) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have h := Finset.mem_Ico.mp (hI hj)
  apply Finset.mem_Ico.mpr
  change 0 ≤ (if j < (n:ℤ) then j else j+1) ∧ (if j < (n:ℤ) then j else j+1) < ↑(n+m+1)
  split <;> omega

theorem absoluteJump_product_le (p : FullChart G) (l : List (SingleLetter G))
    (I : Finset ℤ) (hI : I ⊆ chartAxes (p.1+intervalNumber l)) (hκ : 0 < κ) :
    let q : TraceChart G := ⟨p.1,p.2.labels⟩
    ∏ i ∈ I.image (absoluteInsertReidx p.1), extendedJump (terminalTrace q l) i ≤
      jumpConstant κ ^ I.card *
        Real.exp (κ/2 * (labelsVariation dist p.2.labels + (l.map SingleLetter.cost).sum)) := by
  intro q
  have hi := absoluteInsertReidx_subset hI
  have hh : (terminalTrace q l).n = p.1+intervalNumber l := q.terminalTrace_count l
  rw [← hh] at hi
  have he := extendedJump_product_le (terminalTrace q l) _ hi hκ
  rw [Finset.card_image_of_injective _ (absoluteInsertReidx_injective _)] at he
  refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (pow_nonneg (zero_le_one.trans (jumpConstant_ge_one hκ)) _))
  rw [show terminalTrace q l = ⟨(p.terminal l).1,(p.terminal l).2.labels⟩ from
    p.terminalTrace_eq l]
  exact p.variation_terminal l

end Novikov.PathCalculus
