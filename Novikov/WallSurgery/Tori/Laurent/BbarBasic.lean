module

public import Novikov.WallSurgery.Tori.Laurent.Coefficients
public import Novikov.WallSurgery.LGroup.NormalForm
public import Novikov.WallSurgery.Tori.Laurent.ProjectiveForm
public import Novikov.WallSurgery.Tori.Laurent.BbarAlgebra

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

def bbarMatrix (V : SU (1 : FreeAbelian n →* ℤˣ) k r) (lam lam1 : Matrix (Fin r) (Fin r) A) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R :=
  fromBlocks (lam.map (incl n))
    ((1 - zMon n 1) • ((V.1.val.toBlocks₁₁)ᴴ * V.1.val.toBlocks₂₂).map (incl n) - 1) 0
    (((1 - zMon n 1) * (1 - zMon n (-1))) • lam1.map (incl n))

theorem sign_succ_eq (k : ℕ) : sign (k + 1) = -sign k := by
  rw [sign, sign, pow_succ, mul_neg_one]


theorem sign_smul_eq {I J : Type*} (k : ℕ) (M : Matrix I J A) :
    sign (k + 1) • M = ((sign (k + 1) : ℤ) : A) • M :=
  (Int.cast_smul_eq_zsmul A _ M).symm

theorem sign_smul_eq_neg {I J : Type*} (k : ℕ) (M : Matrix I J A) :
    sign k • M = -(((sign (k + 1) : ℤ) : A) • M) := by
  rw [← sign_smul_eq, sign_succ_eq, neg_zsmul, neg_neg]

theorem sign_cast_mul_self (k : ℕ) : ((sign k : ℤ) : A) * ((sign k : ℤ) : A) = 1 := by
  rw [← Int.cast_mul, QuadraticQuotient.sign_mul_sign, Int.cast_one]

theorem star_sign_cast (k : ℕ) : star ((sign k : ℤ) : A) = ((sign k : ℤ) : A) :=
  star_intCast _

theorem relations (V : SU (1 : FreeAbelian n →* ℤˣ) k r) :
    Relations ((sign (k + 1) : ℤ) : A) V.1.val.toBlocks₁₁ V.1.val.toBlocks₁₂
      V.1.val.toBlocks₂₁ V.1.val.toBlocks₂₂ := by
  set e : A := ((sign (k + 1) : ℤ) : A) with he
  have ee : e * e = 1 := sign_cast_mul_self _
  set a := V.1.val.toBlocks₁₁ with ha
  set b := V.1.val.toBlocks₁₂ with hb
  set c := V.1.val.toBlocks₂₁ with hc
  set d := V.1.val.toBlocks₂₂ with hd
  have hv : V.1.val = fromBlocks a b c d := (fromBlocks_toBlocks _).symm
  have hs (M : Matrix (Fin r) (Fin r) A) : sign k • M = -(e • M) := sign_smul_eq_neg k M
  have hi : (V⁻¹).1.val = fromBlocks dᴴ (-(e • bᴴ)) (-(e • cᴴ)) aᴴ := by
    rw [← hs, ← hs]
    exact val_inv_eq V
  have h1 : fromBlocks dᴴ (-(e • bᴴ)) (-(e • cᴴ)) aᴴ * fromBlocks a b c d = 1 := by
    rw [← hi, ← hv]
    exact Units.inv_mul V.1
  have h2 : fromBlocks a b c d * fromBlocks dᴴ (-(e • bᴴ)) (-(e • cᴴ)) aᴴ = 1 := by
    rw [← hi, ← hv]
    exact Units.mul_inv V.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h1 h2
  obtain ⟨p11, p12, p21, p22⟩ := h1
  obtain ⟨q11, q12, q21, q22⟩ := h2
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, ← sub_eq_add_neg,
    neg_add_eq_sub] at p11 p12 p21 p22 q11 q12 q21 q22
  have cancel (M : Matrix (Fin r) (Fin r) A) : e • e • M = M := by rw [smul_smul, ee, one_smul]
  exact
    { r1 := p11
      r2 := sub_eq_zero.1 p12
      r3 := sub_eq_zero.1 p21
      r4 := p22
      r5 := q11
      r6 := by rw [sub_eq_zero.1 q12, cancel]
      r7 := sub_eq_zero.1 q21
      r8 := q22 }

theorem map_incl_conjTranspose' {I J : Type*} (M : Matrix I J A) :
    Mᴴ.map (incl n) = (M.map (incl n))ᴴ :=
  (untwisted (freeIncl n)).map_conjTranspose M

theorem map_incl_one' {I : Type*} [DecidableEq I] :
    (1 : Matrix I I A).map (incl n) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem map_incl_add' {I J : Type*} (M N : Matrix I J A) :
    (M + N).map (incl n) = M.map (incl n) + N.map (incl n) :=
  Matrix.map_add _ (_root_.map_add _) _ _

theorem map_incl_sub' {I J : Type*} (M N : Matrix I J A) :
    (M - N).map (incl n) = M.map (incl n) - N.map (incl n) :=
  Matrix.map_sub _ (_root_.map_sub _) _ _

theorem relations_map {e : A} {a b c d : Matrix (Fin r) (Fin r) A} {eR : R}
    (he : incl n e = eR) (h : Relations e a b c d) :
    Relations eR (a.map (incl n)) (b.map (incl n)) (c.map (incl n)) (d.map (incl n)) := by
  have hs (M : Matrix (Fin r) (Fin r) A) : (e • M).map (incl n) = eR • M.map (incl n) := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), he]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← map_incl_conjTranspose', ← Matrix.map_mul, ← hs, ← map_incl_sub']
  · rw [h.r1, map_incl_one']
  · rw [h.r2]
  · rw [h.r3]
  · rw [h.r4, map_incl_one']
  · rw [h.r5, map_incl_one']
  · rw [h.r6]
  · rw [h.r7]
  · rw [h.r8, map_incl_one']

theorem map_hyp_rel {e : A} {eR : R} (he : incl n e = eR) {M lam : Matrix (Fin r) (Fin r) A}
    (h : M = lam + e • lamᴴ) :
    M.map (incl n) = lam.map (incl n) + eR • (lam.map (incl n))ᴴ := by
  rw [h, map_incl_add', Matrix.map_smul' _ _ _ (map_mul _), he, map_incl_conjTranspose']

theorem hyp_rel_of_sign {M lam : Matrix (Fin r) (Fin r) A} (h : M = lam - sign k • lamᴴ) :
    M = lam + ((sign (k + 1) : ℤ) : A) • lamᴴ := by
  rw [h, sign_smul_eq_neg, sub_neg_eq_add]

theorem incl_sign (k : ℕ) : incl n ((sign k : ℤ) : A) = ((sign k : ℤ) : R) :=
  map_intCast _ _

theorem one_sub_zMon_mul :
    (1 - zMon n 1) * (1 - zMon n (-1)) = (1 - zMon n 1) + (1 - zMon n (-1)) := by
  linear_combination (zMon_mul_neg (n := n) 1)

theorem star_one_sub_zMon (j : ℤ) : star (1 - zMon n j) = 1 - zMon n (-j) := by
  rw [star_sub, star_one, star_zMon]

theorem bbarMatrix_eq (V : SU (1 : FreeAbelian n →* ℤˣ) k r) (lam lam1 : Matrix (Fin r) (Fin r) A) :
    bbarMatrix V lam lam1 = psiMatrix (1 - zMon n 1) (1 - zMon n (-1)) (lam.map (incl n))
      (lam1.map (incl n))
      (((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n)) := by
  rw [bbarMatrix, psiMatrix, Matrix.map_mul, map_incl_conjTranspose']

theorem all_simple {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : GL I (LaurentCoeff m)) : P ∈ simpleGL (w := (1 : FreeAbelian m →* ℤˣ)) I := by
  rw [Novikov.WallSurgery.Odd.simpleGL_eq_top]
  exact Subgroup.mem_top _

end Novikov.WallSurgery.Tori.EvenResidue
