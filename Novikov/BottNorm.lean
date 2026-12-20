module

public import Novikov.BottBounds

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov.Cut

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι]

theorem seminorm_sum_le {κ : Type*} (q : RingSeminorm R) (s : Finset κ) (f : κ → R) :
    q (∑ k ∈ s, f k) ≤ ∑ k ∈ s, q (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk,Finset.sum_insert hk]
    exact (map_add_le_add q _ _).trans (add_le_add le_rfl ih)

def blockSeminorm (q : RingSeminorm R) : RingSeminorm (Matrix ι ι R) where
  toFun M := ∑ i, ∑ j, q (M i j)
  map_zero' := by simp
  add_le' M N := by
    simp only [Matrix.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => map_add_le_add q _ _
  neg' M := by simp
  mul_le' M N := by
    simp only [Matrix.mul_apply]
    calc
      _ ≤ ∑ i, ∑ j, ∑ k, q (M i k * N k j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => seminorm_sum_le q _ _
      _ ≤ ∑ i, ∑ j, ∑ k, q (M i k) * q (N k j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          map_mul_le_mul q _ _
      _ ≤ ∑ i, ∑ j, (∑ k, q (M i k))*(∑ k, q (N k j)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => apply_nonneg q (N k j))
            (Finset.mem_univ k)) (apply_nonneg q (M i k))
      _ = _ := by
        simp only [← Finset.mul_sum]
        have hsum : (∑ j, ∑ k, q (N k j)) = ∑ k, ∑ j, q (N k j) := Finset.sum_comm
        rw [hsum,Finset.sum_mul]

@[simp] theorem blockSeminorm_apply (q : RingSeminorm R) (M : Matrix ι ι R) :
    (blockSeminorm (ι := ι) q) M = ∑ i, ∑ j, q (M i j) := rfl

theorem blockSeminorm_entry_le (q : RingSeminorm R) (M : Matrix ι ι R) (i j : ι) :
    q (M i j) ≤ (blockSeminorm (ι := ι) q) M := by
  refine (Finset.single_le_sum (fun k _ => apply_nonneg q (M i k)) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => apply_nonneg q (M k l)) (Finset.mem_univ i)

theorem blockSeminorm_diagonal_le [DecidableEq ι] (q : RingSeminorm R) (D : ι → R)
    {C : ℝ} (h : ∀ i, q (D i) ≤ C) : (blockSeminorm (ι := ι) q) (Matrix.diagonal D) ≤ Fintype.card ι * C := by
  simp only [blockSeminorm_apply,Matrix.diagonal_apply]
  calc
    _ = ∑ i, q (D i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    _ ≤ ∑ _ : ι, C := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

def pullbackSeminorm {S : Type*} [Ring S] (q : RingSeminorm R) (f : S →+* R) :
    RingSeminorm S where
  toFun x := q (f x)
  map_zero' := by simp
  add_le' x y := by rw [map_add]; exact map_add_le_add q _ _
  neg' x := by simp
  mul_le' x y := by rw [map_mul]; exact map_mul_le_mul q _ _

@[simp] theorem pullbackSeminorm_apply {S : Type*} [Ring S] (q : RingSeminorm R)
    (f : S →+* R) (x : S) : pullbackSeminorm q f x = q (f x) := rfl

variable {X D : Type*} [Fintype X] [DecidableEq X] [NormedRing D]

def dominationSeminorm : RingSeminorm (Matrix (X×X) (X×X) D) where
  toFun := domNorm
  map_zero' := domNorm_zero
  add_le' := domNorm_add_le
  neg' := domNorm_neg
  mul_le' := domNorm_mul_le

omit [DecidableEq X] in
@[simp] theorem dominationSeminorm_apply (M : Matrix (X×X) (X×X) D) :
    (dominationSeminorm (X := X) (D := D)) M = domNorm M := rfl

def copySeminorm (q : RingSeminorm (Matrix ι ι R)) :
    (n : ℕ) → RingSeminorm (Matrix (IndexCopies ι n) (IndexCopies ι n) R)
  | 0 => q
  | n+1 => pullbackSeminorm (blockSeminorm (ι := Fin 3) (copySeminorm q n))
      (Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) R).symm.toRingHom

@[simp] theorem copySeminorm_comp (q : RingSeminorm (Matrix ι ι R)) (n : ℕ)
    (M : Matrix (Fin 3) (Fin 3) (Matrix (IndexCopies ι n) (IndexCopies ι n) R)) :
    (copySeminorm q (n+1)) (Matrix.comp _ _ _ _ _ M) =
      ∑ i, ∑ j, (copySeminorm q n) (M i j) := by
  change blockSeminorm (ι := Fin 3) (copySeminorm q n)
    ((Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) R).symm
      ((Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) R) M)) = _
  rw [RingEquiv.symm_apply_apply,blockSeminorm_apply]


section CopyEstimates

variable [DecidableEq ι] {K : Type*} [NormedField K] [Algebra K R]

omit [DecidableEq ι] in
theorem copySeminorm_smul_le (q : RingSeminorm (Matrix ι ι R))
    (hq : ∀ c : K, ∀ a : Matrix ι ι R, q (c•a) ≤ ‖c‖*q a) :
    ∀ n (c : K) (a : Matrix (IndexCopies ι n) (IndexCopies ι n) R),
      (copySeminorm q n) (c•a) ≤ ‖c‖*(copySeminorm q n) a := by
  intro n
  induction n with
  | zero => exact hq
  | succ n ih =>
    intro c a
    obtain ⟨M,rfl⟩ := (Matrix.comp (Fin 3) (Fin 3) (IndexCopies ι n) (IndexCopies ι n) R).surjective a
    rw [show c • Matrix.comp _ _ _ _ _ M = Matrix.comp _ _ _ _ _ (c•M) from rfl,
      copySeminorm_comp,copySeminorm_comp]
    simp only [Matrix.smul_apply,Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ih c (M s t)

variable [Algebra ℂ R]

theorem copySeminorm_diagonal_le (q : RingSeminorm (Matrix ι ι R))
    (hq : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal D) ≤ 1) :
    ∀ n (D : IndexCopies ι n → ℝ), (∀ i, |D i| ≤ 1) →
      (copySeminorm q n) (realDiagonal D) ≤ 3^n := by
  intro n
  induction n with
  | zero =>
    intro D hD
    simpa [copySeminorm] using hq D hD
  | succ n ih =>
    intro D hD
    have hcomp : realDiagonal (R := R) D = Matrix.comp _ _ _ _ _
        (Matrix.diagonal fun s : Fin 3 => realDiagonal (fun i : IndexCopies ι n => D (s,i))) := by
      simp [realDiagonal,Matrix.comp_diagonal_diagonal]
    rw [hcomp,copySeminorm_comp]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3,
        (copySeminorm q n) ((Matrix.diagonal fun s : Fin 3 => realDiagonal
          (fun i : IndexCopies ι n => D (s,i))) i j)) =
        ∑ i : Fin 3, (copySeminorm q n) (realDiagonal (fun k => D (i,k))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h
        simp [Matrix.diagonal_apply_ne _ (Ne.symm h)]
      · simp
    rw [hsum]
    calc
      _ ≤ ∑ _ : Fin 3, (3:ℝ)^n := Finset.sum_le_sum fun s _ => ih _ fun i => hD (s,i)
      _ = _ := by simp [pow_succ]; ring

variable [StarRing R] [StarModule ℂ R]

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem copySeminorm_sharp_le (q : RingSeminorm (Matrix ι ι R))
    {C : ℝ} (J : Matrix ι ι R)
    (hq : ∀ a : Matrix ι ι R, q (sharp J a) ≤ C*q a) :
    ∀ n (a : Matrix (IndexCopies ι n) (IndexCopies ι n) R),
      (copySeminorm q n) (sharp (blockPairing J n) a) ≤ C*(copySeminorm q n) a := by
  intro n
  induction n with
  | zero => exact hq
  | succ n ih =>
    intro a
    let f := Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) R
    obtain ⟨M,rfl⟩ := f.surjective a
    have hcomp : sharp (blockPairing J (n+1)) (f M) =
        f (signedPairing (blockPairing J n) * Mᴴ * signedPairing (blockPairing J n)) := by
      change f (signedPairing (blockPairing J n)) * f Mᴴ * f (signedPairing (blockPairing J n)) = _
      rw [map_mul,map_mul]
    rw [hcomp,show f M = Matrix.comp _ _ _ _ _ M from rfl,
      show f (signedPairing (blockPairing J n) * Mᴴ * signedPairing (blockPairing J n)) =
        Matrix.comp _ _ _ _ _ (signedPairing (blockPairing J n) * Mᴴ * signedPairing (blockPairing J n)) from rfl,
      copySeminorm_comp,copySeminorm_comp]
    have hb (s t : Fin 3) :
      (copySeminorm q n) ((signedPairing (blockPairing J n) * Mᴴ * signedPairing (blockPairing J n)) s t) ≤
        C * (copySeminorm q n) (M t s) := by
      rw [signedPairing,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
      fin_cases s <;> fin_cases t <;>
        simp [mul_neg,neg_mul,map_neg_eq_map] <;> exact ih _
    calc
      _ ≤ ∑ s : Fin 3, ∑ t : Fin 3, C * (copySeminorm q n) (M t s) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hb s t
      _ = _ := by
        simp only [← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun s t => (copySeminorm q n) (M t s))]

end CopyEstimates


section TopologicalNorm

variable {R : Type*} [NormedRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator

theorem copySeminorm_entry_norm_le (q : RingSeminorm (Matrix ι ι R))
    (hq : ∀ a i j, ‖a i j‖≤q a) :
    ∀ n (a : Matrix (IndexCopies ι n) (IndexCopies ι n) R) i j,
      ‖a i j‖ ≤ (copySeminorm q n) a := by
  intro n
  induction n with
  | zero => exact hq
  | succ n ih =>
    intro a
    obtain ⟨M,rfl⟩ := (Matrix.comp (Fin 3) (Fin 3) (IndexCopies ι n) (IndexCopies ι n) R).surjective a
    rintro ⟨s,i⟩ ⟨t,k⟩
    refine (ih (M s t) i k).trans ?_
    change _ ≤ (blockSeminorm (ι:=Fin 3) (copySeminorm q n)) M
    exact blockSeminorm_entry_le _ _ _ _

theorem copySeminorm_op_le (q : RingSeminorm (Matrix ι ι R))
    (hq : ∀ a i j, ‖a i j‖≤q a) (n : ℕ) (a : Matrix (IndexCopies ι n) (IndexCopies ι n) R) :
    ‖a‖ ≤ (Fintype.card (IndexCopies ι n) : ℝ)*(copySeminorm q n) a := by
  apply row_bound_op (by positivity)
  intro i
  calc
    _ ≤ ∑ _ : IndexCopies ι n, (copySeminorm q n) a :=
      Finset.sum_le_sum fun j _ => copySeminorm_entry_norm_le q hq n a i j
    _ = _ := by simp [nsmul_eq_mul]

omit [DecidableEq ι] in
theorem copySeminorm_continuous (q : RingSeminorm (Matrix ι ι R)) (hq : Continuous ⇑q) :
    ∀ n, Continuous ⇑(copySeminorm q n) := by
  intro n
  induction n with
  | zero => exact hq
  | succ n ih =>
    change Continuous (fun a : Matrix (IndexCopies ι (n+1)) (IndexCopies ι (n+1)) R =>
      ∑ s : Fin 3, ∑ t : Fin 3, (copySeminorm q n)
        ((Matrix.comp _ _ _ _ _).symm a s t))
    apply continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ih.comp ?_
    apply continuous_matrix
    intro i j
    change Continuous fun a : Matrix (IndexCopies ι (n+1)) (IndexCopies ι (n+1)) R => a (s,i) (t,j)
    fun_prop

end TopologicalNorm

end Novikov.Cut
