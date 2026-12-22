module

public import Novikov.WallSurgery.Tori.Laurent.BbarForm

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

theorem vanishes_of_right_hyp (V : SU (1 : FreeAbelian n →* ℤˣ) k r)
    {C : GL (Fin r) A} (hC : C ∈ simpleGL (w := (1 : FreeAbelian n →* ℤˣ)) (Fin r))
    (hv : Vanishes (V * hyperbolicSU hC)) : Vanishes V := by
  intro lam lam1 h h1
  set Z : Matrix (Fin r) (Fin r) A := (((star C)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A)
    with hZ
  have CZ : (C.val)ᴴ * Z = 1 := (star C).mul_inv
  have ZC : Z * (C.val)ᴴ = 1 := (star C).inv_mul
  have hH : (hyperbolicSU (k := k) hC).1.val = fromBlocks C.val 0 0 Z := val_blockGL _ _
  have hval : (V * hyperbolicSU hC).1.val = fromBlocks (V.1.val.toBlocks₁₁ * C.val)
      (V.1.val.toBlocks₁₂ * Z) (V.1.val.toBlocks₂₁ * C.val) (V.1.val.toBlocks₂₂ * Z) := by
    change V.1.val * (hyperbolicSU (k := k) hC).1.val = _
    conv_lhs => rw [hH, ← fromBlocks_toBlocks V.1.val, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add]
  have h' : ((V * hyperbolicSU hC).1.val.toBlocks₁₁)ᴴ * (V * hyperbolicSU hC).1.val.toBlocks₂₁ =
      (C.val)ᴴ * lam * C.val - sign k • ((C.val)ᴴ * lam * C.val)ᴴ := by
    have e : (V.1.val.toBlocks₁₁ * C.val)ᴴ * (V.1.val.toBlocks₂₁ * C.val) =
        (C.val)ᴴ * ((V.1.val.toBlocks₁₁)ᴴ * V.1.val.toBlocks₂₁) * C.val := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hval, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, e, h]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h1' : ((V * hyperbolicSU hC).1.val.toBlocks₁₂)ᴴ * (V * hyperbolicSU hC).1.val.toBlocks₂₂ =
      Zᴴ * lam1 * Z - sign k • (Zᴴ * lam1 * Z)ᴴ := by
    have e : (V.1.val.toBlocks₁₂ * Z)ᴴ * (V.1.val.toBlocks₂₂ * Z) =
        Zᴴ * ((V.1.val.toBlocks₁₂)ᴴ * V.1.val.toBlocks₂₂) * Z := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hval, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂, e, h1]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  set CR := (C.val).map (incl n) with hCR
  set ZR := Z.map (incl n) with hZR
  have CZR : CRᴴ * ZR = 1 := by
    rw [hCR, hZR, ← map_incl_conjTranspose', ← Matrix.map_mul, CZ, map_incl_one']
  have ZCR : ZR * CRᴴ = 1 := by
    rw [hCR, hZR, ← map_incl_conjTranspose', ← Matrix.map_mul, ZC, map_incl_one']
  have CZR' : ZRᴴ * CR = 1 := by
    have := congrArg conjTranspose CZR
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  have ZCR' : CR * ZRᴴ = 1 := mul_eq_one_comm.1 CZR'
  refine (bClass_eq_of_qEquiv (V' := V * hyperbolicSU hC) (h' := h') (h1' := h1')
    (fromBlocks CR 0 0 ZR) (fromBlocks ZRᴴ 0 0 CRᴴ) ?_ (QEquiv.of_eq ?_)).trans (hv _ _ h' h1')
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ZCR', ZCR, fromBlocks_one]
  · have eX : (((V * hyperbolicSU hC).1.val.toBlocks₁₁).map (incl n))ᴴ *
        ((V * hyperbolicSU hC).1.val.toBlocks₂₂).map (incl n) =
        CRᴴ * (((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n)) *
          ZR := by
      rw [hval, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂, Matrix.map_mul, Matrix.map_mul,
        ← hCR, ← hZR]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [bbarMatrix_eq, bbarMatrix_eq, eX, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, map_incl_conjTranspose', map_incl_conjTranspose', ← hCR, ← hZR]
    simp only [psiMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_zero, sub_zero, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, CZR]

theorem vanishes_of_left_hyp (V : SU (1 : FreeAbelian n →* ℤˣ) k r)
    {C : GL (Fin r) A} (hC : C ∈ simpleGL (w := (1 : FreeAbelian n →* ℤˣ)) (Fin r))
    (hv : Vanishes (hyperbolicSU hC * V)) : Vanishes V := by
  intro lam lam1 h h1
  set Z : Matrix (Fin r) (Fin r) A := (((star C)⁻¹ : GL (Fin r) A) : Matrix (Fin r) (Fin r) A)
    with hZ
  have CZ : (C.val)ᴴ * Z = 1 := (star C).mul_inv
  have hH : (hyperbolicSU (k := k) hC).1.val = fromBlocks C.val 0 0 Z := val_blockGL _ _
  have hval : (hyperbolicSU hC * V).1.val = fromBlocks (C.val * V.1.val.toBlocks₁₁)
      (C.val * V.1.val.toBlocks₁₂) (Z * V.1.val.toBlocks₂₁) (Z * V.1.val.toBlocks₂₂) := by
    change (hyperbolicSU (k := k) hC).1.val * V.1.val = _
    conv_lhs => rw [hH, ← fromBlocks_toBlocks V.1.val, fromBlocks_multiply]
    simp only [Matrix.zero_mul, add_zero, zero_add]
  have key (X Y : Matrix (Fin r) (Fin r) A) : (C.val * X)ᴴ * (Z * Y) = Xᴴ * Y := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C.val)ᴴ, CZ, Matrix.one_mul]
  have h' : ((hyperbolicSU hC * V).1.val.toBlocks₁₁)ᴴ * (hyperbolicSU hC * V).1.val.toBlocks₂₁ =
      lam - sign k • lamᴴ := by
    rw [hval, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, key, h]
  have h1' : ((hyperbolicSU hC * V).1.val.toBlocks₁₂)ᴴ * (hyperbolicSU hC * V).1.val.toBlocks₂₂ =
      lam1 - sign k • lam1ᴴ := by
    rw [hval, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂, key, h1]
  refine (bClass_eq_of_qEquiv (V' := hyperbolicSU hC * V) (h' := h') (h1' := h1') 1 1
    (Matrix.one_mul _) (QEquiv.of_eq ?_)).trans (hv _ _ h' h1')
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, bbarMatrix, bbarMatrix, hval,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂, key]

end Novikov.WallSurgery.Tori.EvenResidue
