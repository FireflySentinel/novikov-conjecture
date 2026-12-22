module

public import Novikov.WallSurgery.Tori.Laurent.BbarForm
public import Novikov.WallSurgery.Tori.Laurent.BbarZeroAlgebra
public import Novikov.WallSurgery.Tori.Laurent.BbarIso

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

theorem mk_eq_zero_of_isIsometric_hyperbolic {π : Type*} [Group π] {w : π →* ℤˣ} {j s : ℕ}
    (a : SimpleHermitianForm w j) (h : a.form.IsIsometric (HermitianForm.hyperbolic w j s)) :
    EvenLGroup.mk a = 0 := by
  change EvenLGroup.mk a = EvenLGroup.mk SimpleHermitianForm.zero
  refine EvenLGroup.mk_eq_mk ⟨0, s, ?_⟩
  have : IsEmpty (Fin (SimpleHermitianForm.zero : SimpleHermitianForm w j).rank) :=
    inferInstanceAs (IsEmpty (Fin 0))
  exact (HermitianForm.isIsometric_sum_of_isEmpty a.form
    (HermitianForm.hyperbolic w j 0)).symm.trans (h.trans
      ((HermitianForm.isIsometric_sum_of_isEmpty (HermitianForm.hyperbolic w j s)
        SimpleHermitianForm.zero.form).trans (HermitianForm.isIsometric_sum_comm _ _)))

theorem bClass_eq_zero_of_hyperbolic {V : SU (1 : FreeAbelian n →* ℤˣ) k r}
    {lam lam1 : Matrix (Fin r) (Fin r) A} {h h1}
    (E E' : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) (hE : E * E' = 1) (hE' : E' * E = 1)
    (q : QEquiv (k + 1) (Eᴴ * bbarMatrix V lam lam1 * E) (fromBlocks 0 1 0 0)) :
    bClass V lam lam1 h h1 = 0 := by
  refine mk_eq_zero_of_isIsometric_hyperbolic (s := r) _ ?_
  exact (isIsometric_reindex_of_qEquiv E E' hE hE' q finSumFinEquiv).trans
    (HermitianForm.isIsometric_reindex _ _).symm

theorem vanishes_of_toBlocks₁₂_eq_zero (V : SU (1 : FreeAbelian n →* ℤˣ) k r)
    (hb : V.1.val.toBlocks₁₂ = 0) : Vanishes V := by
  intro lam lam1 h h1
  have he : incl n ((sign (k + 1) : ℤ) : A) = ((sign (k + 1) : ℤ) : R) := incl_sign _
  have hQ := map_hyp_rel he (hyp_rel_of_sign h1)
  rw [hb, conjTranspose_zero, Matrix.zero_mul, Matrix.map_zero _ (map_zero _)] at hQ
  have hX : ((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n) = 1 := by
    have r4 := (relations V).r4
    rw [hb, Matrix.mul_zero, smul_zero, sub_zero] at r4
    rw [← map_incl_conjTranspose', ← Matrix.map_mul, r4, map_incl_one']
  have indep := psiMatrix_indep (sign_cast_mul_self (n := n + 1) (k + 1))
    (one_sub_zMon_mul (n := n)) (star_one_sub_zMon 1) (lam := lam.map (incl n)) (X := 1) hQ
  have q : QEquiv (k + 1) (bbarMatrix V lam lam1)
      (psiMatrix (1 - zMon n 1) (1 - zMon n (-1)) (lam.map (incl n)) 0 1) := by
    rw [bbarMatrix_eq, hX]
    exact qEquiv_of_eq_add indep
  obtain ⟨E, E', h₁, h₂, key⟩ := psiMatrix_b_zero (w := 1 - zMon n 1)
    (wb := 1 - zMon n (-1)) (z := zMon n 1) (zi := zMon n (-1)) (zMon_mul_neg 1) rfl
    (by rw [star_zMon, neg_neg]) (lam.map (incl n))
  refine bClass_eq_zero_of_hyperbolic E E' h₁ h₂ ?_
  rw [← key]
  exact q.conj E

theorem bClass_sigma (N : ℕ)
    (h : ((sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₁₁)ᴴ *
      (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₂₁ = 0 - sign k • (0 : Matrix _ _ A)ᴴ)
    (h1 : ((sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₁₂)ᴴ *
      (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₂₂ =
        0 - sign k • (0 : Matrix _ _ A)ᴴ) :
    bClass (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N) 0 0 h h1 = 0 := by
  obtain ⟨E, E', h₁, h₂, key⟩ := psiMatrix_sigma (S := R) (m := Fin N) (w := 1 - zMon n 1)
    (wb := 1 - zMon n (-1))
  refine bClass_eq_zero_of_hyperbolic E E' h₁ h₂ (QEquiv.of_eq ?_)
  have ha : (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₁₁ = 0 :=
    toBlocks_fromBlocks₁₁ (0 : Matrix (Fin N) (Fin N) A) 1 (sign k • 1) 0
  rw [bbarMatrix_eq, ha, Matrix.map_zero _ (map_zero _), conjTranspose_zero, Matrix.zero_mul]
  exact key

theorem sigma_quadratic (n k N : ℕ) :
    ((sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₁₁)ᴴ *
        (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₂₁ =
          0 - sign k • (0 : Matrix (Fin N) (Fin N) (LaurentCoeff n))ᴴ ∧
      ((sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₁₂)ᴴ *
        (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₂₂ =
          0 - sign k • (0 : Matrix (Fin N) (Fin N) (LaurentCoeff n))ᴴ := by
  have ha : (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₁₁ = 0 :=
    toBlocks_fromBlocks₁₁ (0 : Matrix (Fin N) (Fin N) (LaurentCoeff n)) 1 (sign k • 1) 0
  have hd : (sigmaSU (1 : FreeAbelian n →* ℤˣ) k N).1.val.toBlocks₂₂ = 0 :=
    toBlocks_fromBlocks₂₂ (0 : Matrix (Fin N) (Fin N) (LaurentCoeff n)) 1 (sign k • 1) 0
  rw [ha, hd, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero, sub_zero]
  exact ⟨rfl, rfl⟩

section Sum

variable {s : ℕ}

theorem toBlocks_sumSU (V : SU (1 : FreeAbelian n →* ℤˣ) k r)
    (W : SU (1 : FreeAbelian n →* ℤˣ) k s) :
    (sumSU V W).1.val.toBlocks₁₁ = (fromBlocks V.1.val.toBlocks₁₁ 0 0
        W.1.val.toBlocks₁₁).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∧
      (sumSU V W).1.val.toBlocks₁₂ = (fromBlocks V.1.val.toBlocks₁₂ 0 0
        W.1.val.toBlocks₁₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∧
      (sumSU V W).1.val.toBlocks₂₁ = (fromBlocks V.1.val.toBlocks₂₁ 0 0
        W.1.val.toBlocks₂₁).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∧
      (sumSU V W).1.val.toBlocks₂₂ = (fromBlocks V.1.val.toBlocks₂₂ 0 0
        W.1.val.toBlocks₂₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  have h (x y : (Fin r ⊕ Fin s) ⊕ (Fin r ⊕ Fin s)) :
      (sumSU V W).1.val (sumIndex r s x) (sumIndex r s y) = blockSum V.1.val W.1.val x y := by
    rw [← val_sumSU V W]
    rfl
  have h' (i j : Fin r ⊕ Fin s) (p q : Fin (r + s) → Fin (r + s) ⊕ Fin (r + s))
      (p' q' : Fin r ⊕ Fin s → (Fin r ⊕ Fin s) ⊕ (Fin r ⊕ Fin s))
      (hp : p (finSumFinEquiv i) = sumIndex r s (p' i))
      (hq : q (finSumFinEquiv j) = sumIndex r s (q' j)) :
      (sumSU V W).1.val (p (finSumFinEquiv i)) (q (finSumFinEquiv j)) =
        blockSum V.1.val W.1.val (p' i) (q' j) := by
    rw [hp, hq, h]
  have key (p q : Fin (r + s) → Fin (r + s) ⊕ Fin (r + s))
      (p' q' : Fin r ⊕ Fin s → (Fin r ⊕ Fin s) ⊕ (Fin r ⊕ Fin s))
      (hp : ∀ i, p (finSumFinEquiv i) = sumIndex r s (p' i))
      (hq : ∀ j, q (finSumFinEquiv j) = sumIndex r s (q' j))
      (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) (LaurentCoeff n))
      (hM : ∀ i j, blockSum V.1.val W.1.val (p' i) (q' j) = M i j) :
      Matrix.of (fun i j => (sumSU V W).1.val (p i) (q j)) =
        M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rw [Matrix.of_apply, h' i j p q p' q' (hp i) (hq j), hM, submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨key Sum.inl Sum.inl Sum.inl Sum.inl (fun _ => rfl) (fun _ => rfl) _ fun _ _ => rfl,
    key Sum.inl Sum.inr Sum.inl Sum.inr (fun _ => rfl) (fun _ => rfl) _ fun _ _ => rfl,
    key Sum.inr Sum.inl Sum.inr Sum.inl (fun _ => rfl) (fun _ => rfl) _ fun _ _ => rfl,
    key Sum.inr Sum.inr Sum.inr Sum.inr (fun _ => rfl) (fun _ => rfl) _ fun _ _ => rfl⟩

def blockDiag (M : Matrix (Fin r) (Fin r) A) (N : Matrix (Fin s) (Fin s) A) :
    Matrix (Fin (r + s)) (Fin (r + s)) A :=
  (fromBlocks M 0 0 N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem blockDiag_quadratic (a c lam : Matrix (Fin r) (Fin r) A)
    (a' c' lam' : Matrix (Fin s) (Fin s) A) (h : aᴴ * c = lam - sign k • lamᴴ)
    (h' : a'ᴴ * c' = lam' - sign k • lam'ᴴ) :
    (blockDiag a a')ᴴ * blockDiag c c' =
      blockDiag lam lam' - sign k • (blockDiag lam lam')ᴴ := by
  have e : (fromBlocks a 0 0 a')ᴴ * fromBlocks c 0 0 c' =
      fromBlocks lam 0 0 lam' - sign k • (fromBlocks lam 0 0 lam')ᴴ := by
    rw [fromBlocks_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      smul_zero, neg_zero, h, h', ← sub_eq_add_neg]
  rw [blockDiag, blockDiag, blockDiag, conjTranspose_submatrix, conjTranspose_submatrix,
    submatrix_mul_equiv, e]
  rfl

theorem bClass_sumSU (V : SU (1 : FreeAbelian n →* ℤˣ) k r)
    (W : SU (1 : FreeAbelian n →* ℤˣ) k s) (lam lam1 : Matrix (Fin r) (Fin r) A)
    (mu mu1 : Matrix (Fin s) (Fin s) A) (h h1) (g g1) (f f1) :
    bClass (sumSU V W) (blockDiag lam mu) (blockDiag lam1 mu1) f f1 =
      bClass V lam lam1 h h1 + bClass W mu mu1 g g1 := by
  obtain ⟨ha, -, -, hd⟩ := toBlocks_sumSU V W
  set e := hypSumEquiv r s with he
  have hX : (((sumSU V W).1.val.toBlocks₁₁).map (incl n))ᴴ *
      ((sumSU V W).1.val.toBlocks₂₂).map (incl n) =
      (fromBlocks (((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n)) 0 0
        (((W.1.val.toBlocks₁₁).map (incl n))ᴴ *
          (W.1.val.toBlocks₂₂).map (incl n))).submatrix finSumFinEquiv.symm
            finSumFinEquiv.symm := by
    rw [ha, hd, ← submatrix_map, ← submatrix_map, conjTranspose_submatrix, submatrix_mul_equiv,
      fromBlocks_map, fromBlocks_map]
    simp only [Matrix.map_zero _ (map_zero (incl n)), fromBlocks_conjTranspose,
      fromBlocks_multiply, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
  have hbb : (bbarMatrix (sumSU V W) (blockDiag lam mu) (blockDiag lam1 mu1)).submatrix e e =
      fromBlocks (bbarMatrix V lam lam1) 0 0 (bbarMatrix W mu mu1) := by
    rw [bbarMatrix_eq, bbarMatrix_eq, bbarMatrix_eq, hX, blockDiag, blockDiag,
      ← submatrix_map, ← submatrix_map, fromBlocks_map, fromBlocks_map]
    simp only [Matrix.map_zero _ (map_zero (incl n))]
    refine Matrix.ext fun x y => ?_
    rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
      simp [psiMatrix, e, hypSumEquiv, Matrix.one_apply, Fin.ext_iff] <;> omega
  have hform : (HermitianForm.ofMatrix (w := (1 : FreeAbelian (n + 1) →* ℤˣ)) (k + 1)
        (bbarMatrix V lam lam1)).sum (HermitianForm.ofMatrix (k + 1) (bbarMatrix W mu mu1)) =
      (HermitianForm.ofMatrix (k + 1)
        (bbarMatrix (sumSU V W) (blockDiag lam mu) (blockDiag lam1 mu1))).reindex e.symm := by
    rw [HermitianForm.ofMatrix_sum, HermitianForm.ofMatrix_reindex, Equiv.symm_symm, hbb]
  rw [bClass, bClass, bClass, EvenLGroup.mk_add_mk]
  refine EvenLGroup.mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
  change ((HermitianForm.ofMatrix (w := (1 : FreeAbelian (n + 1) →* ℤˣ)) (k + 1)
      (bbarMatrix (sumSU V W) (blockDiag lam mu) (blockDiag lam1 mu1))).reindex
        finSumFinEquiv).IsIsometric
    ((((HermitianForm.ofMatrix (k + 1) (bbarMatrix V lam lam1)).reindex finSumFinEquiv).sum
      ((HermitianForm.ofMatrix (k + 1) (bbarMatrix W mu mu1)).reindex finSumFinEquiv)).reindex
        finSumFinEquiv)
  refine (HermitianForm.isIsometric_reindex _ _).symm.trans ?_
  refine HermitianForm.IsIsometric.trans ?_ (HermitianForm.isIsometric_reindex _ _)
  refine HermitianForm.IsIsometric.trans ?_
    ((HermitianForm.isIsometric_reindex _ _).sum (HermitianForm.isIsometric_reindex _ _))
  rw [hform]
  exact HermitianForm.isIsometric_reindex _ _

end Sum

end Novikov.WallSurgery.Tori.EvenResidue
