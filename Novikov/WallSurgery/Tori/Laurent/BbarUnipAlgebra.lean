module

public import Novikov.WallSurgery.Tori.Laurent.BbarAlgebra
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open Matrix
open scoped Matrix

variable {S : Type*} [CommRing S] [StarRing S] {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
theorem conjTranspose_add_sign {e : S} (he : e * e = 1) (hse : star e = e) (D : Matrix m m S) :
    (D + e • Dᴴ)ᴴ = e • (D + e • Dᴴ) := by
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_conjTranspose, hse, smul_add,
    smul_smul, he, one_smul, add_comm]

theorem psiMatrix_right_unip {e w wb : S} (he : e * e = 1) (hse : star e = e)
    (hww : w * wb = w + wb) (hw : star w = wb) (hwb : star wb = w)
    {lam lam1 X P D κ : Matrix m m S} (hP : P = lam + e • lamᴴ) (hκ : κ = D + e • Dᴴ) :
    (fromBlocks (1 : Matrix m m S) (w • κ) 0 (1 : Matrix m m S))ᴴ * psiMatrix w wb lam lam1 X *
        fromBlocks 1 (w • κ) 0 1 =
      psiMatrix w wb lam (κᴴ * lam * κ + κᴴ * X + lam1 - e • D) (P * κ + X) +
        (fromBlocks 0 0 (wb • (κᴴ * lam)) ((e * w) • D) -
          e • (fromBlocks 0 0 (wb • (κᴴ * lam)) ((e * w) • D))ᴴ) := by
  have hκH : κᴴ = e • D + Dᴴ := by
    rw [hκ, conjTranspose_add_sign he hse, smul_add, smul_smul, he, one_smul]
  have cancel (M : Matrix m m S) : e • e • M = M := by rw [smul_smul, he, one_smul]
  have h12 : (wb • (κᴴ * lam))ᴴ = w • (lamᴴ * κ) := by
    rw [conjTranspose_smul, hwb, conjTranspose_mul, conjTranspose_conjTranspose]
  have h22 : ((e * w) • D)ᴴ = (e * wb) • Dᴴ := by
    rw [conjTranspose_smul, star_mul, hw, hse, mul_comm]
  have hE : (fromBlocks (1 : Matrix m m S) (w • κ) 0 (1 : Matrix m m S))ᴴ =
      fromBlocks 1 0 (wb • κᴴ) 1 := by
    rw [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, conjTranspose_smul, hw]
  rw [hE, psiMatrix, psiMatrix, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_conjTranspose, conjTranspose_zero, h12, h22, fromBlocks_smul]
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      smul_zero, neg_zero]
  · rw [hP]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, smul_zero,
      Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul]
    module
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, smul_zero,
      neg_zero, Matrix.smul_mul]
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_add, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    have hc : e * (e * wb) = wb := by rw [← mul_assoc, he, one_mul]
    rw [hc, hκH]
    simp only [Matrix.add_mul, Matrix.smul_mul, smul_add, smul_smul, hww]
    module

theorem psiMatrix_left_unip {e w wb : S} (he : e * e = 1) (hse : star e = e)
    (hww : w * wb = w + wb) (hw : star w = wb) (hwb : star wb = w)
    {a b c d lam lam1 D κ : Matrix m m S} (h : Relations e a b c d)
    (hP : aᴴ * c = lam + e • lamᴴ) (hQ : bᴴ * d = lam1 + e • lam1ᴴ) (hκ : κ = D + e • Dᴴ) :
    ∃ χ E E' : Matrix (m ⊕ m) (m ⊕ m) S, E * E' = 1 ∧
      Eᴴ * psiMatrix w wb lam lam1 (aᴴ * d) * E =
        psiMatrix w wb (lam + e • (cᴴ * D * c)) (lam1 + e • (dᴴ * D * d))
          ((a + κ * c)ᴴ * d) + (χ - e • χᴴ) := by
  have cancel (M : Matrix m m S) : e • e • M = M := by rw [smul_smul, he, one_smul]
  set U : Matrix (m ⊕ m) m S := fromRows (w • (dᴴ * D)) (-(e • (cᴴ * D))) with hU
  set γ : Matrix m (m ⊕ m) S := fromCols c (w • d) with hγ
  set Ψ := psiMatrix w wb lam lam1 (aᴴ * d) with hΨ
  have hγU : γ * U = 0 := by
    rw [hγ, hU, fromCols_mul_fromRows, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
      Matrix.mul_smul, ← Matrix.mul_assoc c, h.r7, Matrix.smul_mul, Matrix.mul_assoc d]
    module
  have hΔ : U * γ * (U * γ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc γ, hγU, Matrix.zero_mul, Matrix.mul_zero]
  set τ : Matrix m m S := d * lam * dᴴ - e • (c * lam1ᴴ * cᴴ) with hτ
  set ν₀ : Matrix m m S := wb • (Dᴴ * τ * D) with hν₀
  set ν₁ : Matrix (m ⊕ m) (m ⊕ m) S := fromBlocks 0 0 ((e * wb) • (dᴴ * D * c)) 0 with hν₁
  refine ⟨(U * γ)ᴴ * Ψ + γᴴ * ν₀ * γ + ν₁, 1 + U * γ, 1 - U * γ, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hΔ, add_zero,
      add_sub_cancel_right]
  have hγH : γᴴ = fromRows cᴴ (wb • dᴴ) := by
    rw [hγ, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_smul, hw]
  have hUH : Uᴴ = fromCols (wb • (Dᴴ * d)) (-(e • (Dᴴ * c))) := by
    rw [hU, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_smul,
      conjTranspose_neg, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose, hw, hse]
  have hG : Ψ + e • Ψᴴ = gramMatrix e w wb (aᴴ * c) (bᴴ * d) (aᴴ * d) (dᴴ * a) := by
    refine psi_add_smul_conjTranspose hw hwb hP hQ ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hPd : aᴴ * c * dᴴ = e • (aᴴ * d * cᴴ) := by
    rw [Matrix.mul_assoc, h.r7, Matrix.mul_smul, ← Matrix.mul_assoc]
  have had : a * dᴴ = 1 + e • (b * cᴴ) := by
    rw [← h.r5]
    abel
  have hYd : dᴴ * a * dᴴ = dᴴ + bᴴ * d * cᴴ := by
    rw [Matrix.mul_assoc, had, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, h.r2, Matrix.smul_mul, cancel]
  have hGU : (Ψ + e • Ψᴴ) * U = e • (γᴴ * D) := by
    have smul_rows (M N : Matrix m m S) : e • fromRows M N = fromRows (e • M) (e • N) := by
      refine Matrix.ext fun i j => ?_
      rcases i with i | i <;> rfl
    rw [hG, gramMatrix, hU, hγH, fromBlocks_mul_fromRows, fromRows_mul, smul_rows]
    refine congrArg₂ fromRows ?_ ?_
    · have e1 : aᴴ * c * (w • (dᴴ * D)) = w • (aᴴ * c * dᴴ * D) := by
        rw [Matrix.mul_smul, ← Matrix.mul_assoc]
      rw [e1, hPd]
      simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        ← Matrix.mul_assoc]
      module
    · have e1 : dᴴ * a * (dᴴ * D) = (dᴴ * a * dᴴ) * D := by rw [← Matrix.mul_assoc]
      have e2 : (e • (wb • (dᴴ * a) - 1)) * (w • (dᴴ * D)) =
          (e * w * wb) • (dᴴ * a * (dᴴ * D)) - (e * w) • (dᴴ * D) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul]
        module
      have e3 : ((w * wb) • (bᴴ * d)) * -(e • (cᴴ * D)) =
          -((e * w * wb) • (bᴴ * d * cᴴ * D)) := by
        simp only [Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc]
        module
      rw [e2, e3, e1, hYd, Matrix.add_mul, Matrix.smul_mul]
      have hc : e * w * wb = e * w + e * wb := by
        rw [mul_assoc, hww, mul_add]
      rw [hc]
      module
  have hdX : d * (aᴴ * d) = d + e • (c * (bᴴ * d)) := by
    have e1 : d * aᴴ = 1 + e • (c * bᴴ) := by
      rw [← h.r8]
      abel
    rw [← Matrix.mul_assoc, e1, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hτs : τ + e • τᴴ = e • (d * cᴴ) := by
    have e1 : τᴴ = d * lamᴴ * dᴴ - e • (c * lam1 * cᴴ) := by
      rw [hτ, conjTranspose_sub, conjTranspose_smul, hse]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e2 : τ + e • τᴴ = d * (aᴴ * c) * dᴴ - c * (bᴴ * d) * cᴴ := by
      rw [e1, smul_sub, cancel, hτ, hP, hQ]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      module
    have e3 : d * (aᴴ * c) * dᴴ = e • (d * cᴴ) + c * (bᴴ * d) * cᴴ := by
      have e4 : d * (aᴴ * c) * dᴴ = d * aᴴ * (c * dᴴ) := by simp only [Matrix.mul_assoc]
      have e5 : d * aᴴ * (d * cᴴ) = d * (aᴴ * d) * cᴴ := by simp only [Matrix.mul_assoc]
      rw [e4, h.r7, Matrix.mul_smul, e5, hdX, Matrix.add_mul, smul_add, Matrix.smul_mul, cancel]
    rw [e2, e3, add_sub_cancel_right]
  have hUU : Uᴴ * Ψ * U = ν₀ - e • ν₀ᴴ := by
    have hΨU : Ψ * U = fromRows
        (w • (lam * (dᴴ * D)) - (e * w) • (aᴴ * d * (cᴴ * D)) + e • (cᴴ * D))
        (-((e * w * wb) • (lam1 * (cᴴ * D)))) := by
      rw [hΨ, psiMatrix, hU, fromBlocks_mul_fromRows]
      refine congrArg₂ fromRows ?_ ?_
      · simp only [Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_neg, Matrix.smul_mul,
          Matrix.one_mul]
        module
      · simp only [Matrix.zero_mul, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul]
        module
    have hν : ν₀ᴴ = w • (Dᴴ * τᴴ * D) := by
      rw [hν₀, conjTranspose_smul, hwb]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hmid : (w * wb) • τ - (e * w) • (d * cᴴ) = wb • τ - (e * w) • τᴴ := by
      have e1 : d * cᴴ = e • τ + τᴴ := by
        have := congrArg (e • ·) hτs
        simp only [smul_add, cancel] at this
        exact this.symm
      have e2 : (e * w) • (e • τ) = w • τ := by
        rw [smul_smul, show e * w * e = w by rw [mul_comm e w, mul_assoc, he, mul_one]]
      rw [e1, smul_add, e2, hww]
      module
    have hbig : Uᴴ * Ψ * U = Dᴴ * ((w * wb) • τ - (e * w) • (d * cᴴ)) * D := by
      rw [Matrix.mul_assoc, hΨU, hUH, fromCols_mul_fromRows]
      have e1 : wb • (Dᴴ * d) *
          (w • (lam * (dᴴ * D)) - (e * w) • (aᴴ * d * (cᴴ * D)) + e • (cᴴ * D)) =
          (w * wb) • (Dᴴ * (d * lam * dᴴ) * D) -
            (e * w * wb) • (Dᴴ * (d * (aᴴ * d) * cᴴ) * D) + (e * wb) • (Dᴴ * (d * cᴴ) * D) := by
        simp only [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
          Matrix.mul_assoc]
        module
      have e2 : -(e • (Dᴴ * c)) * -((e * w * wb) • (lam1 * (cᴴ * D))) =
          (w * wb) • (Dᴴ * (c * lam1 * cᴴ) * D) := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show e * (e * w * wb) = w * wb by rw [mul_assoc e, ← mul_assoc, he, one_mul]]
        simp only [Matrix.mul_assoc]
      have e3 : d * (aᴴ * d) * cᴴ = d * cᴴ + e • (c * (bᴴ * d) * cᴴ) := by
        rw [hdX, Matrix.add_mul, Matrix.smul_mul]
      have e4 : c * (bᴴ * d) * cᴴ = c * lam1 * cᴴ + e • (c * lam1ᴴ * cᴴ) := by
        rw [hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [e1, e2, e3, e4, hτ]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_add, smul_smul]
      have c1 : e * w * wb * e = w * wb := by
        rw [mul_comm (e * w * wb) e, mul_assoc e, ← mul_assoc, he, one_mul]
      have c2 : e * w * wb * (e * e) = e * w * wb := by rw [he, mul_one]
      have c3 : e * wb = e * w * wb - e * w := by
        rw [mul_assoc, hww, mul_add]
        ring
      rw [c1, c2, c3]
      module
    rw [hbig, hmid, hν, hν₀]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    module
  have hX' : (a + κ * c)ᴴ * d = aᴴ * d + e • (cᴴ * κ * d) := by
    rw [conjTranspose_add, conjTranspose_mul, hκ, conjTranspose_add_sign he hse, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hdiff : e • (γᴴ * D * γ) - (psiMatrix w wb (lam + e • (cᴴ * D * c))
      (lam1 + e • (dᴴ * D * d)) ((a + κ * c)ᴴ * d) - Ψ) = ν₁ - e • ν₁ᴴ := by
    have hγDγ : γᴴ * D * γ = fromBlocks (cᴴ * D * c) (w • (cᴴ * D * d))
        (wb • (dᴴ * D * c)) ((w * wb) • (dᴴ * D * d)) := by
      rw [hγH, hγ, fromRows_mul, fromRows_mul_fromCols]
      refine fromBlocks_inj.2 ⟨rfl, ?_, ?_, ?_⟩
      · rw [Matrix.mul_smul]
      · rw [Matrix.smul_mul, Matrix.smul_mul]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hν1H : ν₁ᴴ = fromBlocks 0 ((e * w) • (cᴴ * Dᴴ * d)) 0 0 := by
      rw [hν₁, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_smul, star_mul, hwb,
        hse, mul_comm w e]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hγDγ, hν1H, hν₁, hΨ, psiMatrix, psiMatrix, hX', fromBlocks_smul, fromBlocks_smul]
    simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · simp only [smul_zero, neg_zero, add_zero]
      abel
    · have hk : cᴴ * κ * d = cᴴ * D * d + e • (cᴴ * Dᴴ * d) := by
        rw [hκ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [hk, smul_add, smul_smul, neg_add_rev, zero_add]
      module
    · simp only [smul_zero, neg_zero, add_zero]
      module
    · simp only [smul_zero, neg_zero, add_zero, smul_add]
      module
  have hEH : (1 + U * γ)ᴴ = 1 + (U * γ)ᴴ := by rw [conjTranspose_add, conjTranspose_one]
  have expand : (1 + U * γ)ᴴ * Ψ * (1 + U * γ) =
      Ψ + Ψ * (U * γ) + (U * γ)ᴴ * Ψ + (U * γ)ᴴ * Ψ * (U * γ) := by
    rw [hEH]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  have hχH : ((U * γ)ᴴ * Ψ + γᴴ * ν₀ * γ + ν₁)ᴴ = Ψᴴ * (U * γ) + γᴴ * ν₀ᴴ * γ + ν₁ᴴ := by
    rw [conjTranspose_add, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc γᴴ]
  have hΔΨΔ : (U * γ)ᴴ * Ψ * (U * γ) = γᴴ * ν₀ * γ - e • (γᴴ * ν₀ᴴ * γ) := by
    have e1 : (U * γ)ᴴ * Ψ * (U * γ) = γᴴ * (Uᴴ * Ψ * U) * γ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, hUU]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hGΔ : Ψ * (U * γ) + e • (Ψᴴ * (U * γ)) = e • (γᴴ * D * γ) := by
    have e1 : (Ψ + e • Ψᴴ) * (U * γ) = e • (γᴴ * D * γ) := by
      rw [← Matrix.mul_assoc, hGU, Matrix.smul_mul]
    rw [← e1, Matrix.add_mul, Matrix.smul_mul]
  rw [expand, hχH, hΔΨΔ]
  have h3 : e • (γᴴ * D * γ) = psiMatrix w wb (lam + e • (cᴴ * D * c)) (lam1 + e • (dᴴ * D * d))
      ((a + κ * c)ᴴ * d) - Ψ + (ν₁ - e • ν₁ᴴ) := by
    rw [← hdiff]
    abel
  have h4 : Ψ * (U * γ) = psiMatrix w wb (lam + e • (cᴴ * D * c)) (lam1 + e • (dᴴ * D * d))
      ((a + κ * c)ᴴ * d) - Ψ + (ν₁ - e • ν₁ᴴ) - e • (Ψᴴ * (U * γ)) := by
    rw [← h3, ← hGΔ]
    abel
  rw [h4]
  simp only [smul_add]
  abel

end Novikov.WallSurgery.Tori.EvenResidue
