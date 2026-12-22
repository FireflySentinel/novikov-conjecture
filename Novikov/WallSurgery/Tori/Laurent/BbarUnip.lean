module

public import Novikov.WallSurgery.Tori.Laurent.BbarForm
public import Novikov.WallSurgery.Tori.Laurent.BbarZeroAlgebra

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

theorem vanishes_of_right_unip (V t : SU (1 : FreeAbelian n →* ℤˣ) k r)
    {κ D : Matrix (Fin r) (Fin r) A} (ht : t.1.val = fromBlocks 1 κ 0 1)
    (hκ : κ = D - sign k • Dᴴ) (hv : Vanishes (V * t)) : Vanishes V := by
  intro lam lam1 h h1
  set eA : A := ((sign (k + 1) : ℤ) : A) with heA
  have hκ' : κ = D + eA • Dᴴ := by rw [hκ, sign_smul_eq_neg, sub_neg_eq_add]
  have hval : (V * t).1.val = fromBlocks V.1.val.toBlocks₁₁
      (V.1.val.toBlocks₁₁ * κ + V.1.val.toBlocks₁₂) V.1.val.toBlocks₂₁
      (V.1.val.toBlocks₂₁ * κ + V.1.val.toBlocks₂₂) := by
    change V.1.val * t.1.val = _
    conv_lhs => rw [ht, ← fromBlocks_toBlocks V.1.val, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_one]
  set L : Matrix (Fin r) (Fin r) A := κᴴ * lam * κ +
    κᴴ * ((V.1.val.toBlocks₁₁)ᴴ * V.1.val.toBlocks₂₂) + lam1 - eA • D with hL
  have h' : ((V * t).1.val.toBlocks₁₁)ᴴ * (V * t).1.val.toBlocks₂₁ = lam - sign k • lamᴴ := by
    rw [hval, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, h]
  have h1' : ((V * t).1.val.toBlocks₁₂)ᴴ * (V * t).1.val.toBlocks₂₂ = L - sign k • Lᴴ := by
    rw [hval, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂]
    exact sign_of_hyp_rel (right_unip_quadratic (sign_cast_mul_self _) (star_sign_cast _)
      (relations V) (hyp_rel_of_sign h) (hyp_rel_of_sign h1) hκ')
  have he : incl n eA = ((sign (k + 1) : ℤ) : R) := incl_sign _
  have hs (M : Matrix (Fin r) (Fin r) A) :
      (eA • M).map (incl n) = ((sign (k + 1) : ℤ) : R) • M.map (incl n) := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), he]
  have hκR : κ.map (incl n) = D.map (incl n) +
      ((sign (k + 1) : ℤ) : R) • (D.map (incl n))ᴴ := by
    rw [hκ', map_incl_add', hs, map_incl_conjTranspose']
  have hPR : ((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₁).map (incl n) =
      lam.map (incl n) + ((sign (k + 1) : ℤ) : R) • (lam.map (incl n))ᴴ := by
    rw [← map_incl_conjTranspose', ← Matrix.map_mul]
    exact map_hyp_rel he (hyp_rel_of_sign h)
  have key := psiMatrix_right_unip (sign_cast_mul_self (n := n + 1) (k + 1)) (star_sign_cast _)
    one_sub_zMon_mul (star_one_sub_zMon 1) (by rw [star_one_sub_zMon, neg_neg])
    (lam1 := lam1.map (incl n))
    (X := ((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n))
    hPR hκR
  have eL : L.map (incl n) = (κ.map (incl n))ᴴ * lam.map (incl n) * κ.map (incl n) +
      (κ.map (incl n))ᴴ *
        (((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n)) +
      lam1.map (incl n) - ((sign (k + 1) : ℤ) : R) • D.map (incl n) := by
    rw [hL, map_incl_sub', map_incl_add', map_incl_add', hs]
    simp only [Matrix.map_mul, map_incl_conjTranspose']
  have eX : (((V * t).1.val.toBlocks₁₁).map (incl n))ᴴ *
      ((V * t).1.val.toBlocks₂₂).map (incl n) =
      ((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₁).map (incl n) * κ.map (incl n) +
        ((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n) := by
    rw [hval, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂, map_incl_add', Matrix.map_mul,
      Matrix.mul_add, Matrix.mul_assoc]
  refine (bClass_eq_of_qEquiv (V' := V * t) (h' := h') (h1' := h1')
    (fromBlocks 1 ((1 - zMon n 1) • κ.map (incl n)) 0 1)
    (fromBlocks 1 (-((1 - zMon n 1) • κ.map (incl n))) 0 1) ?_
    (qEquiv_of_eq_add (χ := fromBlocks 0 0 ((1 - zMon n (-1)) • ((κ.map (incl n))ᴴ *
      lam.map (incl n)))
      ((((sign (k + 1) : ℤ) : R) * (1 - zMon n 1)) • D.map (incl n))) ?_)).trans
    (hv _ _ h' h1')
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, neg_add_cancel]
  · rw [bbarMatrix_eq, bbarMatrix_eq, eX, eL]
    exact key

theorem vanishes_of_left_unip (V t : SU (1 : FreeAbelian n →* ℤˣ) k r)
    {κ D : Matrix (Fin r) (Fin r) A} (ht : t.1.val = fromBlocks 1 κ 0 1)
    (hκ : κ = D - sign k • Dᴴ) (hv : Vanishes (t * V)) : Vanishes V := by
  intro lam lam1 h h1
  set eA : A := ((sign (k + 1) : ℤ) : A) with heA
  have hκ' : κ = D + eA • Dᴴ := by rw [hκ, sign_smul_eq_neg, sub_neg_eq_add]
  set a := V.1.val.toBlocks₁₁ with ha
  set b := V.1.val.toBlocks₁₂ with hb
  set c := V.1.val.toBlocks₂₁ with hc
  set d := V.1.val.toBlocks₂₂ with hd
  have hval : (t * V).1.val = fromBlocks (a + κ * c) (b + κ * d) c d := by
    change t.1.val * V.1.val = _
    conv_lhs => rw [ht, ← fromBlocks_toBlocks V.1.val, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, ← ha, ← hb, ← hc, ← hd]
  set L : Matrix (Fin r) (Fin r) A := lam + eA • (cᴴ * D * c) with hL
  set L1 : Matrix (Fin r) (Fin r) A := lam1 + eA • (dᴴ * D * d) with hL1
  have h' : ((t * V).1.val.toBlocks₁₁)ᴴ * (t * V).1.val.toBlocks₂₁ = L - sign k • Lᴴ := by
    rw [hval, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁]
    exact sign_of_hyp_rel (left_unip_quadratic (sign_cast_mul_self _) (star_sign_cast _)
      (hyp_rel_of_sign h) hκ')
  have h1' : ((t * V).1.val.toBlocks₁₂)ᴴ * (t * V).1.val.toBlocks₂₂ = L1 - sign k • L1ᴴ := by
    rw [hval, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂]
    exact sign_of_hyp_rel (left_unip_quadratic (sign_cast_mul_self _) (star_sign_cast _)
      (hyp_rel_of_sign h1) hκ')
  have he : incl n eA = ((sign (k + 1) : ℤ) : R) := incl_sign _
  have hs (M : Matrix (Fin r) (Fin r) A) :
      (eA • M).map (incl n) = ((sign (k + 1) : ℤ) : R) • M.map (incl n) := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), he]
  have hκR : κ.map (incl n) = D.map (incl n) +
      ((sign (k + 1) : ℤ) : R) • (D.map (incl n))ᴴ := by
    rw [hκ', map_incl_add', hs, map_incl_conjTranspose']
  have hPR : (a.map (incl n))ᴴ * c.map (incl n) =
      lam.map (incl n) + ((sign (k + 1) : ℤ) : R) • (lam.map (incl n))ᴴ := by
    rw [← map_incl_conjTranspose', ← Matrix.map_mul]
    exact map_hyp_rel he (hyp_rel_of_sign h)
  have hQR : (b.map (incl n))ᴴ * d.map (incl n) =
      lam1.map (incl n) + ((sign (k + 1) : ℤ) : R) • (lam1.map (incl n))ᴴ := by
    rw [← map_incl_conjTranspose', ← Matrix.map_mul]
    exact map_hyp_rel he (hyp_rel_of_sign h1)
  obtain ⟨χ, E, E', hE, key⟩ := psiMatrix_left_unip (sign_cast_mul_self (n := n + 1) (k + 1))
    (star_sign_cast _) one_sub_zMon_mul (star_one_sub_zMon 1)
    (by rw [star_one_sub_zMon, neg_neg]) (relations_map he (relations V))
    hPR hQR hκR
  have eL : L.map (incl n) = lam.map (incl n) + ((sign (k + 1) : ℤ) : R) •
      ((c.map (incl n))ᴴ * D.map (incl n) * c.map (incl n)) := by
    rw [hL, map_incl_add', hs]
    simp only [Matrix.map_mul, map_incl_conjTranspose']
  have eL1 : L1.map (incl n) = lam1.map (incl n) + ((sign (k + 1) : ℤ) : R) •
      ((d.map (incl n))ᴴ * D.map (incl n) * d.map (incl n)) := by
    rw [hL1, map_incl_add', hs]
    simp only [Matrix.map_mul, map_incl_conjTranspose']
  have eX : (((t * V).1.val.toBlocks₁₁).map (incl n))ᴴ *
      ((t * V).1.val.toBlocks₂₂).map (incl n) =
      (a.map (incl n) + κ.map (incl n) * c.map (incl n))ᴴ * d.map (incl n) := by
    rw [hval, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂, map_incl_add', Matrix.map_mul]
  refine (bClass_eq_of_qEquiv (V' := t * V) (h' := h') (h1' := h1') E E' hE
    (qEquiv_of_eq_add (χ := χ) ?_)).trans (hv _ _ h' h1')
  rw [bbarMatrix_eq, bbarMatrix_eq, eX, eL, eL1]
  exact key

end Novikov.WallSurgery.Tori.EvenResidue
