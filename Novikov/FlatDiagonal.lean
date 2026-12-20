module

public import Novikov.SamplingEndpoint

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix.Norms.Operator

variable {R ι : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [Fintype ι] [DecidableEq ι]

def diagonalProjectionAdd : Matrix ι ι R →+ Matrix (ι ⊕ ι) (ι ⊕ ι) R where
  toFun := diagonalProjection
  map_zero' := by simp [diagonalProjection]
  map_add' := by intro a b; ext (i | i) (j | j) <;> simp [diagonalProjection, smul_add]

omit [NormOneClass R] [CompleteSpace R] [DecidableEq ι] in
theorem diagonalProjection_mul (a b : Matrix ι ι R) :
    diagonalProjection a * diagonalProjection b = diagonalProjection (a*b) := by
  simp only [diagonalProjection, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1 <;> module

omit [NormOneClass R] [CompleteSpace R] in
theorem diagonalProjection_pow_pos (a : Matrix ι ι R) {n : ℕ} (hn : 0 < n) :
    (diagonalProjection a)^n = diagonalProjection (a^n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih => simp [pow_succ, ih, diagonalProjection_mul]

omit [NormOneClass R] [CompleteSpace R] [DecidableEq ι] in
theorem diagonalProjection_defect (a : Matrix ι ι R) :
    diagonalProjection a - diagonalProjection a*diagonalProjection a = diagonalProjection (a-a*a) := by
  rw [diagonalProjection_mul]
  exact (map_sub diagonalProjectionAdd a (a*a)).symm

omit [NormOneClass R] [CompleteSpace R] in
theorem diagonalProjection_tc (a : Matrix ι ι R) (n : ℕ) :
    tc n • (diagonalProjection a-diagonalProjection a*diagonalProjection a)^n =
      diagonalProjection (tc n • (a-a*a)^n) := by
  by_cases hn : n = 0
  · subst n
    simp [diagonalProjection]
  · rw [diagonalProjection_defect, diagonalProjection_pow_pos _ (Nat.pos_of_ne_zero hn)]
    exact (map_nsmul (diagonalProjectionAdd (R := R) (ι := ι)) (tc n) ((a-a*a)^n)).symm

omit [NormOneClass R] [CompleteSpace R] [Fintype ι] [DecidableEq ι] in
theorem continuous_diagonalProjectionAdd :
    Continuous (diagonalProjectionAdd (R := R) (ι := ι)) := by
  apply continuous_matrix
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    change Continuous (fun a : Matrix ι ι R => (1/2 : ℝ) • a i j) <;> fun_prop

omit [NormOneClass R] [CompleteSpace R] in
theorem summable_tc_diagonalProjection (a : Matrix ι ι R)
    (ha : Summable fun n => tc n • (a-a*a)^n) :
    Summable fun n => tc n • (diagonalProjection a-diagonalProjection a*diagonalProjection a)^n := by
  have hm := ha.hasSum.map (diagonalProjectionAdd (R := R) (ι := ι))
    continuous_diagonalProjectionAdd
  exact hm.summable.congr fun n => (diagonalProjection_tc a n).symm

omit [NormOneClass R] [CompleteSpace R] in
theorem hT_diagonalProjection (a : Matrix ι ι R)
    (ha : Summable fun n => tc n • (a-a*a)^n) :
    hT (diagonalProjection a-diagonalProjection a*diagonalProjection a) =
      diagonalProjection (hT (a-a*a)) := by
  have hm := ha.hasSum.map (diagonalProjectionAdd (R := R) (ι := ι))
    continuous_diagonalProjectionAdd
  exact (hm.congr_fun (diagonalProjection_tc a)).tsum_eq

omit [NormOneClass R] [CompleteSpace R] in
theorem idemFix_diagonalProjection (a : Matrix ι ι R)
    (ha : Summable fun n => tc n • (a-a*a)^n) :
    idemFix (diagonalProjection a) = diagonalProjection (idemFix a) := by
  unfold idemFix
  rw [hT_diagonalProjection a ha]
  have h₁ : (diagonalProjection a + diagonalProjection a - 1) *
      diagonalProjection (hT (a-a*a)) =
      diagonalProjection ((a+a-1)*hT (a-a*a)) := by
    simp only [sub_mul, add_mul, Matrix.one_mul, diagonalProjection_mul]
    let T := hT (a-a*a)
    have h := map_sub (diagonalProjectionAdd (R := R) (ι := ι)) (a*T+a*T) T
    rw [map_add] at h
    change diagonalProjection (a*T+a*T-T) = diagonalProjection (a*T)+diagonalProjection (a*T)-diagonalProjection T at h
    exact h.symm
  rw [h₁]
  exact (map_add (diagonalProjectionAdd (R := R) (ι := ι)) _ _).symm

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix.Norms.Operator

variable {R ι : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [Fintype ι] [DecidableEq ι]

def flatApproximation (a : Matrix ι ι R) :
    Matrix (((ι ⊕ ι) ⊕ ι) ⊕ ι) (((ι ⊕ ι) ⊕ ι) ⊕ ι) R :=
  fromBlocks (fromBlocks (diagonalProjection a) 0 0 0) 0 0 (1-a)

omit [NormOneClass R] [CompleteSpace R] in
theorem idemFix_flatApproximation (a : Matrix ι ι R)
    (ha : Summable fun n => tc n • (a-a*a)^n) :
    idemFix (flatApproximation a) = flatApproximation (idemFix a) := by
  have h0 : Summable fun n => tc n • ((0 : Matrix ι ι R)-0*0)^n := by
    convert summable_zero using 1
    ext n
    cases n <;> simp
  have hcomp : Summable fun n => tc n • ((1-a)-(1-a)*(1-a))^n := by
    rw [show 1-a-(1-a)*(1-a)=a-a*a by noncomm_ring]
    exact ha
  have hdiag := summable_tc_diagonalProjection a ha
  have hleft := summable_tc_blockDiag (diagonalProjection a) (0 : Matrix ι ι R) hdiag h0
  unfold flatApproximation
  rw [idemFix_blockDiag _ _ hleft hcomp, idemFix_blockDiag _ _ hdiag h0,
    idemFix_diagonalProjection a ha, idemFix_of_idem (show (0 : Matrix ι ι R)*0=0 by simp),
    idemFix_compl]

end Novikov.Sampling

namespace Novikov.Sampling

variable {A B : Type*} [NormedRing A] [NormOneClass A] [NormedRing B] [NormOneClass B]

omit [NormOneClass A] [NormOneClass B] in
theorem summable_tc_map (f : A →+* B) (hf : Continuous f) (a : A)
    (ha : Summable fun n => tc n • (a-a*a)^n) :
    Summable fun n => tc n • (f a-f a*f a)^n := by
  have h := ha.hasSum.map f.toAddMonoidHom hf
  exact h.summable.congr (fun n => by simp)

omit [NormOneClass A] [NormOneClass B] in
theorem idemFix_map (f : A →+* B) (hf : Continuous f) (a : A)
    (ha : Summable fun n => tc n • (a-a*a)^n) :
    f (idemFix a) = idemFix (f a) := by
  have h := ha.hasSum.map f.toAddMonoidHom hf
  have ht : f (hT (a-a*a)) = hT (f a-f a*f a) := by
    exact (h.congr_fun (fun n => by simp)).tsum_eq.symm
  simp only [idemFix, map_add, map_sub, map_mul, map_one, ht]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix
open scoped Matrix.Norms.Operator

variable {R ι : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [Fintype ι] [DecidableEq ι]

omit [NormOneClass R] [CompleteSpace R] in
theorem summable_tc_flatApproximation_right (a : Matrix ι ι R)
    (h : Summable fun n => tc n • (flatApproximation a-flatApproximation a*flatApproximation a)^n) :
    Summable fun n => tc n • (a-a*a)^n := by
  let f : Matrix (((ι ⊕ ι) ⊕ ι) ⊕ ι) (((ι ⊕ ι) ⊕ ι) ⊕ ι) R →+ Matrix ι ι R :=
    {toFun := fun z => z.submatrix Sum.inr Sum.inr,
      map_zero' := by ext i j; rfl,
      map_add' := by intro a b; ext i j; rfl}
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    change Continuous (fun z : Matrix (((ι ⊕ ι) ⊕ ι) ⊕ ι) (((ι ⊕ ι) ⊕ ι) ⊕ ι) R =>
      z (Sum.inr i) (Sum.inr j))
    fun_prop
  have h' := (h.hasSum.map f hf).summable
  refine h'.congr fun n => ?_
  simp only [Function.comp_apply]
  unfold flatApproximation
  rw [blockDiag_defect, blockDiag_pow, show 1 - a - (1-a)*(1-a)=a-a*a by noncomm_ring]
  ext i j
  rfl

end Novikov.Sampling
