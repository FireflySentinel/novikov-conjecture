module

public import Novikov.WallSurgery.Tori.Laurent.BbarMoves
public import Novikov.WallSurgery.Tori.Laurent.BbarUnip
public import Novikov.WallSurgery.Tori.Laurent.BbarZero

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

theorem vanishes_of_left_TU (V t : SU (1 : FreeAbelian n →* ℤˣ) k r)
    (ht : t ∈ TU (1 : FreeAbelian n →* ℤˣ) k r) (hv : Vanishes (t * V)) : Vanishes V := by
  obtain ⟨P, hP, Y, Z, D, hval, hPZ, hYP⟩ := val_eq_fromBlocks_of_mem_TU ht
  have hZ : (((star P)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A) = Z := by
    have h : (((star P)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A) * (P.val)ᴴ = 1 :=
      (star P).inv_mul
    calc (((star P)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A)
        = (((star P)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A) * ((P.val)ᴴ * Z) := by
          rw [hPZ, Matrix.mul_one]
      _ = Z := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  have hH : (hyperbolicSU (k := k) hP).1.val = fromBlocks P.val 0 0 Z := by
    rw [← hZ]
    exact val_blockGL _ _
  have hHi : ((hyperbolicSU (k := k) hP)⁻¹).1.val = fromBlocks Zᴴ 0 0 (P.val)ᴴ := by
    rw [val_inv_eq, hH, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, conjTranspose_zero, smul_zero]
  have hZP : Z * (P.val)ᴴ = 1 := mul_eq_one_comm.1 hPZ
  have hPZ' : P.val * Zᴴ = 1 := by
    have := congrArg conjTranspose hZP
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  set u := t * (hyperbolicSU hP)⁻¹ with hu
  have huval : u.1.val = fromBlocks 1 (Y * (P.val)ᴴ) 0 1 := by
    change t.1.val * ((hyperbolicSU (k := k) hP)⁻¹).1.val = _
    rw [hval, hHi, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hPZ', hZP]
  have e : t * V = u * (hyperbolicSU hP * V) := by
    rw [hu, mul_assoc, inv_mul_cancel_left]
  rw [e] at hv
  exact vanishes_of_left_hyp V hP (vanishes_of_left_unip (hyperbolicSU hP * V) u huval hYP hv)

theorem vanishes_of_right_TU (V t : SU (1 : FreeAbelian n →* ℤˣ) k r)
    (ht : t ∈ TU (1 : FreeAbelian n →* ℤˣ) k r) (hv : Vanishes (V * t)) : Vanishes V := by
  obtain ⟨P, hP, Y, Z, D, hval, hPZ, hYP⟩ := val_eq_fromBlocks_of_mem_TU ht
  have hZ : (((star P)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A) = Z := by
    have h : (((star P)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A) * (P.val)ᴴ = 1 :=
      (star P).inv_mul
    calc (((star P)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A)
        = (((star P)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A) * ((P.val)ᴴ * Z) := by
          rw [hPZ, Matrix.mul_one]
      _ = Z := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  have hH : (hyperbolicSU (k := k) hP).1.val = fromBlocks P.val 0 0 Z := by
    rw [← hZ]
    exact val_blockGL _ _
  have hHi : ((hyperbolicSU (k := k) hP)⁻¹).1.val = fromBlocks Zᴴ 0 0 (P.val)ᴴ := by
    rw [val_inv_eq, hH, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, conjTranspose_zero, smul_zero]
  have hZP : Zᴴ * P.val = 1 := by
    have := congrArg conjTranspose hPZ
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  set u := (hyperbolicSU hP)⁻¹ * t with hu
  have huval : u.1.val = fromBlocks 1 (Zᴴ * Y) 0 1 := by
    change ((hyperbolicSU (k := k) hP)⁻¹).1.val * t.1.val = _
    rw [hval, hHi, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hZP, hPZ]
  have hκ : Zᴴ * Y = Zᴴ * D * Z - sign k • (Zᴴ * D * Z)ᴴ := by
    have h : Zᴴ * Y = Zᴴ * (Y * (P.val)ᴴ) * Z := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc Y, hPZ, Matrix.mul_one]
    rw [h, hYP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Zᴴ Dᴴ]
  have e : V * t = V * hyperbolicSU hP * u := by
    rw [hu, mul_assoc, mul_inv_cancel_left]
  rw [e] at hv
  exact vanishes_of_right_hyp V hP (vanishes_of_right_unip (V * hyperbolicSU hP) u huval hκ hv)

theorem bbar_eq_zero (V : SU (1 : FreeAbelian n →* ℤˣ) k r) (hV : OddLGroup.mk V = 0)
    (lam lam1 : Matrix (Fin r) (Fin r) A)
    (h : (V.1.val.toBlocks₁₁)ᴴ * V.1.val.toBlocks₂₁ = lam - sign k • lamᴴ)
    (h1 : (V.1.val.toBlocks₁₂)ᴴ * V.1.val.toBlocks₂₂ = lam1 - sign k • lam1ᴴ) :
    EvenLGroup.mk (k := k + 1) ⟨r + r, (HermitianForm.ofMatrix (k + 1)
      (bbarMatrix V lam lam1)).reindex finSumFinEquiv,
      (bbar_isNonsingular V lam lam1 h h1).reindex _⟩ = 0 := by
  have hRU : StableSU.of (1 : FreeAbelian n →* ℤˣ) k r V ∈ RU (1 : FreeAbelian n →* ℤˣ) k := by
    have := congrArg Additive.toMul hV
    exact (QuotientGroup.eq_one_iff _).1 this
  obtain ⟨N, t₁, ht₁, t₂, ht₂, t₃, ht₃, e⟩ := exists_sumSU_sigmaSU_eq_of_mem_RU V hRU
  set σ := sigmaSU (1 : FreeAbelian n →* ℤˣ) k (r + N) with hσ
  have h0 : Vanishes (σ * t₂ * σ⁻¹) := by
    refine vanishes_of_toBlocks₁₂_eq_zero _ ?_
    obtain ⟨P, -, Y, Z, -, hval, -, -⟩ := val_eq_fromBlocks_of_mem_TU ht₂
    have hv : (σ * t₂ * σ⁻¹).1.val = fromBlocks 0 1 (sign k • 1) 0 * fromBlocks P.val Y 0 Z *
        fromBlocks 0 (sign k • 1) 1 0 := by
      rw [← hval]
      rfl
    rw [hv, fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₁₂]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have h2 : Vanishes (t₁ * σ * t₂ * σ⁻¹) := by
    refine vanishes_of_left_TU _ t₁⁻¹ (inv_mem ht₁) ?_
    rwa [show t₁⁻¹ * (t₁ * σ * t₂ * σ⁻¹) = σ * t₂ * σ⁻¹ by
      simp only [mul_assoc, inv_mul_cancel_left]]
  have h3 : Vanishes (sumSU V (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N)) := by
    rw [e]
    refine vanishes_of_right_TU _ t₃⁻¹ (inv_mem ht₃) ?_
    rwa [mul_inv_cancel_right]
  have q := sigma_quadratic n k N
  obtain ⟨ha, hb, hc, hd⟩ := toBlocks_sumSU V (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N)
  have f : ((sumSU V (sigmaSU _ k N)).1.val.toBlocks₁₁)ᴴ *
      (sumSU V (sigmaSU _ k N)).1.val.toBlocks₂₁ =
        blockDiag lam 0 - sign k • (blockDiag lam (0 : Matrix (Fin N) (Fin N) A))ᴴ := by
    rw [ha, hc]
    exact blockDiag_quadratic _ _ _ _ _ _ h q.1
  have f1 : ((sumSU V (sigmaSU _ k N)).1.val.toBlocks₁₂)ᴴ *
      (sumSU V (sigmaSU _ k N)).1.val.toBlocks₂₂ =
        blockDiag lam1 0 - sign k • (blockDiag lam1 (0 : Matrix (Fin N) (Fin N) A))ᴴ := by
    rw [hb, hd]
    exact blockDiag_quadratic _ _ _ _ _ _ h1 q.2
  have s := bClass_sumSU V (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N) lam lam1 0 0 h h1 q.1 q.2 f f1
  rw [bClass_sigma, add_zero, h3 _ _ f f1] at s
  exact s.symm

end Novikov.WallSurgery.Tori.EvenResidue
