module

public import NovikovDefinitions.Domination

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section

namespace Novikov

open scoped Matrix.Norms.Operator NNReal

variable {X A : Type*} [Fintype X] [NormedAddCommGroup A]

variable {T U : Matrix (X × X) (X × X) A}

theorem Majorant.cost_nonneg (M : Majorant T) : 0 ≤ M.cost :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem domNorm_le (M : Majorant T) : domNorm T ≤ M.cost := by
  exact ciInf_le ⟨0, by rintro _ ⟨N, rfl⟩; exact N.cost_nonneg⟩ M

theorem domNorm_le_of_bound (L R : Matrix X X ℝ)
    (hL : ∀ x u, 0 ≤ L x u) (hR : ∀ y v, 0 ≤ R y v)
    (h : ∀ x u y v, ‖T (x, v) (u, y)‖ ≤ L x u * R y v) :
    domNorm T ≤ ‖L‖ * ‖R‖ := by
  let M : Majorant T :=
    { ι := Unit
      left := fun _ => L
      right := fun _ => R
      left_nonneg := fun _ => hL
      right_nonneg := fun _ => hR
      bound := by simpa using h }
  simpa [M, Majorant.cost] using domNorm_le M

theorem norm_row_le_op {Y : Type*} [Fintype Y] (M : Matrix X Y A) (x : X) :
    ∑ y, ‖M x y‖ ≤ ‖M‖ := by
  have h : (∑ y, ‖M x y‖₊) ≤ ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun z => ∑ y, ‖M z y‖₊) (Finset.mem_univ x)
  simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr h

theorem norm_entry_le_op {Y : Type*} [Fintype Y] (M : Matrix X Y A) (x : X) (y : Y) :
    ‖M x y‖ ≤ ‖M‖ := by
  exact (Finset.single_le_sum (f := fun z => ‖M x z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ y)).trans (norm_row_le_op M x)

instance majorantNonempty (T : Matrix (X × X) (X × X) A) : Nonempty (Majorant T) :=
  ⟨{ ι := Unit
     left := fun _ => Matrix.of fun _ _ => ‖T‖
     right := fun _ => Matrix.of fun _ _ => 1
     left_nonneg := fun _ _ _ => norm_nonneg T
     right_nonneg := fun _ _ _ => (zero_le_one : (0 : ℝ) ≤ 1)
     bound := by
       intro x u y v
       simpa using norm_entry_le_op T (x, v) (u, y) }⟩

theorem domNorm_nonneg (T : Matrix (X × X) (X × X) A) : 0 ≤ domNorm T :=
  le_ciInf Majorant.cost_nonneg

theorem norm_entry_le_domNorm (T : Matrix (X × X) (X × X) A) (p q : X × X) :
    ‖T p q‖ ≤ domNorm T := by
  obtain ⟨x, v⟩ := p
  obtain ⟨u, y⟩ := q
  refine le_ciInf fun M => (M.bound x u y v).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := norm_entry_le_op (M.left i) x u
  have h2 := norm_entry_le_op (M.right i) y v
  rw [Real.norm_eq_abs, abs_of_nonneg (M.left_nonneg i x u)] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg (M.right_nonneg i y v)] at h2
  exact mul_le_mul h1 h2 (M.right_nonneg i y v) (norm_nonneg _)

theorem domNorm_mono {B : Type*} [NormedAddCommGroup B] {V : Matrix (X × X) (X × X) B}
    (h : ∀ p q, ‖T p q‖ ≤ ‖V p q‖) : domNorm T ≤ domNorm V :=
  by
    refine le_ciInf fun M => ?_
    let N : Majorant T := { M with bound := fun x u y v => (h (x,v) (u,y)).trans (M.bound x u y v) }
    exact domNorm_le N

@[simp] theorem domNorm_zero : domNorm (0 : Matrix (X × X) (X × X) A) = 0 := by
  refine le_antisymm ?_ (domNorm_nonneg _)
  simpa using domNorm_le_of_bound (T := (0 : Matrix (X × X) (X × X) A)) 0 0
    (by simp) (by simp) (by simp)

theorem domNorm_eq_zero_iff : domNorm T = 0 ↔ T = 0 := by
  constructor
  · intro h
    ext p q
    exact norm_le_zero_iff.mp ((norm_entry_le_domNorm T p q).trans_eq h)
  · rintro rfl
    exact domNorm_zero

def Majorant.add (M : Majorant T) (N : Majorant U) : Majorant (T + U) where
  ι := M.ι ⊕ N.ι
  left := Sum.elim M.left N.left
  right := Sum.elim M.right N.right
  left_nonneg := by
    rintro (i | j)
    · exact M.left_nonneg i
    · exact N.left_nonneg j
  right_nonneg := by
    rintro (i | j)
    · exact M.right_nonneg i
    · exact N.right_nonneg j
  bound x u y v := by
    rw [Fintype.sum_sum_type]
    exact (norm_add_le _ _).trans (add_le_add (M.bound x u y v) (N.bound x u y v))

theorem domNorm_add_le (T U : Matrix (X × X) (X × X) A) :
    domNorm (T + U) ≤ domNorm T + domNorm U := by
  refine le_ciInf_add_ciInf fun M N => ?_
  refine (domNorm_le (M.add N)).trans_eq ?_
  change (∑ i : M.ι ⊕ N.ι, ‖Sum.elim M.left N.left i‖ * ‖Sum.elim M.right N.right i‖) = _
  rw [Fintype.sum_sum_type]
  rfl

@[simp] theorem domNorm_neg (T : Matrix (X × X) (X × X) A) :
    domNorm (-T) = domNorm T :=
  le_antisymm (domNorm_mono (by simp)) (domNorm_mono (by simp))

theorem domNorm_sub_le (T U : Matrix (X × X) (X × X) A) :
    domNorm (T - U) ≤ domNorm T + domNorm U := by
  simpa only [sub_eq_add_neg, domNorm_neg] using domNorm_add_le T (-U)

theorem domNorm_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (X × X) (X × X) A) :
    domNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, domNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (domNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

section Product

variable {B : Type*} [NormedRing B] {P Q : Matrix (X × X) (X × X) B}

private theorem prod_sum {I J : Type*} [Fintype I] [Fintype J] (f : I → ℝ) (g : J → ℝ) :
    (∑ i, f i) * (∑ j, g j) = ∑ p : I × J, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

def Majorant.mul (M : Majorant P) (N : Majorant Q) : Majorant (P * Q) where
  ι := M.ι × N.ι
  left := fun ij => M.left ij.1 * N.left ij.2
  right := fun ij => N.right ij.2 * M.right ij.1
  left_nonneg := by
    intro ij x u
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (M.left_nonneg _ _ _) (N.left_nonneg _ _ _)
  right_nonneg := by
    intro ij y v
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (N.right_nonneg _ _ _) (M.right_nonneg _ _ _)
  bound := by
    intro x u y v
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k : X × X, (∑ i, M.left i x k.1 * M.right i k.2 v) *
          (∑ j, N.left j k.1 u * N.right j y k.2) := by
        refine Finset.sum_le_sum fun k _ => (norm_mul_le _ _).trans ?_
        exact mul_le_mul (M.bound x k.1 k.2 v) (N.bound k.1 u y k.2)
          (norm_nonneg _) ((norm_nonneg _).trans (M.bound x k.1 k.2 v))
      _ = ∑ ij : M.ι × N.ι, (M.left ij.1 * N.left ij.2) x u *
          (N.right ij.2 * M.right ij.1) y v := by
        simp_rw [prod_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [Matrix.mul_apply, Matrix.mul_apply, prod_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

theorem domNorm_mul_le (P Q : Matrix (X × X) (X × X) B) :
    domNorm (P * Q) ≤ domNorm P * domNorm Q := by
  conv_rhs => rw [domNorm, Real.iInf_mul_of_nonneg (domNorm_nonneg Q)]
  refine le_ciInf fun M => ?_
  rw [domNorm, domNorm, Real.mul_iInf_of_nonneg M.cost_nonneg]
  refine (le_ciInf fun N => (domNorm_le (M.mul N)).trans ?_)
  unfold Majorant.cost
  rw [prod_sum]
  refine Finset.sum_le_sum fun ij _ => ?_
  change ‖M.left ij.1 * N.left ij.2‖ * ‖N.right ij.2 * M.right ij.1‖ ≤ _
  refine (mul_le_mul (Matrix.linfty_opNorm_mul _ _) (Matrix.linfty_opNorm_mul _ _)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

end Product

theorem row_bound_op {Y : Type*} [Fintype Y] {c : ℝ} (hc : 0 ≤ c)
    (M : Matrix X Y A) (h : ∀ x, ∑ y, ‖M x y‖ ≤ c) : ‖M‖ ≤ c := by
  let r : ℝ≥0 := ⟨c, hc⟩
  have e : ‖M‖₊ ≤ r := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun x _ => NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_sum]; simp only [coe_nnnorm]; exact h x
  exact NNReal.coe_le_coe.mpr e

theorem opNorm_le_card_domNorm (T : Matrix (X × X) (X × X) A) :
    ‖T‖ ≤ Fintype.card (X × X) * domNorm T := by
  refine row_bound_op (mul_nonneg (Nat.cast_nonneg _) (domNorm_nonneg _)) _ fun p => ?_
  calc
    _ ≤ ∑ _q : X × X, domNorm T := Finset.sum_le_sum fun q _ => norm_entry_le_domNorm T p q
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem domNorm_le_card_opNorm (T : Matrix (X × X) (X × X) A) :
    domNorm T ≤ Fintype.card (X × X) * ‖T‖ := by
  let K (a : ℝ) : Matrix X X ℝ := Matrix.of fun _ _ => a
  have hk (a : ℝ) (ha : 0 ≤ a) : ‖K a‖ ≤ Fintype.card X * a := by
    refine row_bound_op (mul_nonneg (Nat.cast_nonneg _) ha) _ fun x => ?_
    simp [K, Real.norm_eq_abs, abs_of_nonneg ha, nsmul_eq_mul]
  have h := domNorm_le_of_bound (T := T) (K ‖T‖) (K 1) (fun _ _ => norm_nonneg T)
    (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (fun x u y v => by
      simpa only [K, Matrix.of_apply, mul_one] using norm_entry_le_op T (x,v) (u,y))
  refine h.trans ((mul_le_mul (hk _ (norm_nonneg _)) (hk _ zero_le_one)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).trans_eq ?_)
  rw [Fintype.card_prod, Nat.cast_mul]
  ring

theorem domNorm_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A]
    (c : 𝕜) (T : Matrix (X × X) (X × X) A) :
    domNorm (c • T) ≤ ‖c‖ * domNorm T := by
  conv_rhs => rw [domNorm, Real.mul_iInf_of_nonneg (norm_nonneg c)]
  refine le_ciInf fun M => ?_
  let N : Majorant (c • T) :=
    { ι := M.ι
      left := fun i => ‖c‖ • M.left i
      right := M.right
      left_nonneg := fun i x u => mul_nonneg (norm_nonneg c) (M.left_nonneg i x u)
      right_nonneg := M.right_nonneg
      bound := by
        intro x u y v
        simp only [Matrix.smul_apply, norm_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (M.bound x u y v) (norm_nonneg c) }
  refine (domNorm_le N).trans_eq ?_
  change (∑ i : M.ι, ‖‖c‖ • M.left i‖ * ‖M.right i‖) = _
  simp only [Majorant.cost, norm_smul, norm_norm, mul_assoc, Finset.mul_sum]

theorem domNorm_nsmul_le (k : ℕ) (T : Matrix (X × X) (X × X) A) :
    domNorm (k • T) ≤ (k : ℝ) * domNorm T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (domNorm_add_le _ _).trans (add_le_add ih (le_refl _))

theorem domNorm_pow_le {B : Type*} [NormedRing B] [DecidableEq X]
    (P : Matrix (X × X) (X × X) B) {k : ℕ} (hk : 0 < k) :
    domNorm (P ^ k) ≤ domNorm P ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    exact (domNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (domNorm_nonneg _))

theorem domNorm_lipschitz :
    LipschitzWith (Fintype.card (X × X) : ℝ≥0) (domNorm (A := A) (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun T U => ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
  have ht := domNorm_add_le (T - U) U
  rw [sub_add_cancel] at ht
  have hu := domNorm_add_le (U - T) T
  rw [sub_add_cancel, ← domNorm_neg (U - T), neg_sub] at hu
  exact (abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ht, sub_le_iff_le_add.mpr hu⟩).trans
    (domNorm_le_card_opNorm _)

theorem continuous_domNorm : Continuous (domNorm (A := A) (X := X)) :=
  domNorm_lipschitz.continuous

theorem domNorm_diagonal_le [DecidableEq X] {f : X × X → A}
    (h : ∀ p, ‖f p‖ ≤ 1) : domNorm (Matrix.diagonal f) ≤ 1 := by
  have hi : ‖(1 : Matrix X X ℝ)‖ ≤ 1 := by
    refine row_bound_op zero_le_one _ fun x => ?_
    simp [Matrix.one_apply, apply_ite abs]
  refine (domNorm_le_of_bound (1 : Matrix X X ℝ) (1 : Matrix X X ℝ)
    (by intros; simp [Matrix.one_apply]; split <;> simp)
    (by intros; simp [Matrix.one_apply]; split <;> simp) ?_).trans ?_
  · intro x u y v
    by_cases hxu : x = u
    · subst u
      by_cases hyv : y = v
      · subst v
        simpa using h (x,y)
      · simp [hyv, Ne.symm hyv]
    · simp [Matrix.one_apply, hxu]
  · simpa only [one_mul] using mul_le_mul hi hi (norm_nonneg _) zero_le_one

theorem domNorm_le_swap {B : Type*} [NormedAddCommGroup B] {V : Matrix (X × X) (X × X) B}
    (h : ∀ p q, ‖T p q‖ ≤ ‖V q.swap p.swap‖) : domNorm T ≤ domNorm V := by
  refine le_ciInf fun M => ?_
  let N : Majorant T :=
    { ι := M.ι
      left := M.right
      right := M.left
      left_nonneg := M.right_nonneg
      right_nonneg := M.left_nonneg
      bound := fun x u y v => (h (x,v) (u,y)).trans (by
        simpa only [Prod.swap_prod_mk, mul_comm] using M.bound y v x u) }
  refine (domNorm_le N).trans_eq ?_
  change (∑ i : M.ι, ‖M.right i‖ * ‖M.left i‖) = _
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem domNorm_swap {B : Type*} [NormedAddCommGroup B] {V : Matrix (X × X) (X × X) B}
    (h : ∀ p q, ‖T p q‖ = ‖V q.swap p.swap‖) : domNorm T = domNorm V := by
  refine le_antisymm (domNorm_le_swap fun p q => (h p q).le) (domNorm_le_swap fun p q => ?_)
  simpa only [Prod.swap_swap] using (h q.swap p.swap).ge

end Novikov
