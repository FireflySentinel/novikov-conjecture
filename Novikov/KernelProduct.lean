module

public import NovikovDefinitions.KernelControl
public import Novikov.LengthSeriesBounds

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

theorem sum_enorm_product {I J : Type*} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) {B : ℝ}
    (h : ∀ i j, |f i| * |g j| ≤ B) :
    (∑ i, ‖f i‖ₑ) * ∑ j, ‖g j‖ₑ ≤ ENNReal.ofReal ((Fintype.card I : ℝ) * Fintype.card J * B) := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ : I, ∑ _ : J, ENNReal.ofReal B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← ofReal_norm,← ofReal_norm,Real.norm_eq_abs,Real.norm_eq_abs,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h i j)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp [nsmul_eq_mul,mul_assoc]

variable {G : Type*} [Group G] [Countable G] {m : ℕ}
    (C : ChartConnection G) (weight : RowIndex G → ℝ) (w z : SmoothedWord G)

theorem rowNorm_product_le (P Q : RowIndex G → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hw : w.path.jumps.card ≤ m) (hz : z.path.jumps.card ≤ m)
    (h : ∀ i, P i → ∀ j, Q j → ∀ I J,
      |w.weightedRowCoefficient C weight i I| * |z.weightedRowCoefficient C weight j J| ≤ B) :
    w.rowNorm C weight P * z.rowNorm C weight Q ≤ ENNReal.ofReal (4^m * B) := by
  rw [w.rowNorm_eq,z.rowNorm_eq]
  simp only [ENNReal.mul_iSup,ENNReal.iSup_mul,iSup_le_iff]
  intro j hj i hi
  refine (sum_enorm_product _ _ (h i hi j hj)).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_right _ hB
  simp only [SmoothedWord.Monomial,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  gcongr <;> norm_num

variable {N : ℕ} (s : PositionField G N) (r : ℝ) (b : Option Side)
    {l : RawSeries} (x : WordPoint G l)

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))

theorem absoluteTerm_le_product {B : ℝ} (hB : 0 ≤ B)
    (h : PairEntryBound C weight s r b x B) :
    absoluteTerm x C weight p s r b ≤ ENNReal.ofReal (|x.1.term.multiplier x.2| *
      (4^x.1.1 * B) * blockNorm (wordBlock p x.increments)) := by
  by_cases hx : x.active
  · let P := if b = some .x then s.leftBad r (x.side hx .x) x.increments.prod else fun _ => True
    let Q := if b = some .y then s.rightBad r (x.side hx .y) x.increments.prod else fun _ => True
    have ht := rowNorm_product_le C weight (x.side hx .x) (x.side hx .y) P Q hB
      (m:=x.1.1) (kernelSide_jumps _ hx.1 hx.2 _) (kernelSide_jumps _ hx.1 hx.2 _)
      (fun i hi j hj => h hx i j (fun he => by simpa [P,he] using hi)
        (fun he => by simpa [Q,he] using hj))
    rw [absoluteTerm,dite_eq_left hx,rowProduct,mul_assoc ‖_‖ₑ,← ofReal_norm,Real.norm_eq_abs,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_left (mul_le_mul_right ht _) _
  · simp [absoluteTerm,hx]

end Novikov.PathCalculus
