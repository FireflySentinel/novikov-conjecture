module

public import Novikov.WallSurgery.Tori.Laurent.EvenSwap
public import Novikov.WallSurgery.Tori.Laurent.EvenParam
public import Novikov.WallSurgery.Tori.Laurent.Section

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k : ℕ}

local notation "C" => LaurentCoeff (n + 1)

local notation "D" => LaurentCoeff (n + 2)

theorem exists_paramData (a : SimpleHermitianForm (1 : FreeAbelian (n + 1) →* ℤˣ) (k + 1)) :
    ∃ (Ψ κ : Matrix (Fin a.rank) (Fin a.rank) (LaurentCoeff (n + 1)))
      (U' : SU (1 : FreeAbelian (n + 2) →* ℤˣ) (k + 1) a.rank),
      a.form.gram * Ψ = 1 ∧ Ψ * a.form.gram = 1 ∧ a.form.gramᴴ = sign (k + 1) • a.form.gram ∧
      Ψᴴ = sign (k + 1) • Ψ ∧ κ + sign (k + 1) • κᴴ = Ψ ∧
      (∀ i j, ∀ d < 0, coef n d (κ i j) = 0) ∧
      OddLGroup.map (untwisted (swapLast n))
        (residueSection (n + 1) (k + 1) (EvenLGroup.mk a)) = OddLGroup.mk U' ∧
      ∀ N : ℕ, Bounded (N : ℤ) a.form.gram → ParamData k a.rank N (a.form.gram.map (alpha n))
        (Ψ.map (alpha n)) (κ.map (alpha n)) U' := by
  set r := a.rank with hr
  set Φ := a.form.gram with hΦdef
  obtain ⟨ψ, hψa⟩ := a.form.exists_ofMatrix
  have herm : IsHermitianLift k Φ ψ := ⟨by
    rw [hΦdef]
    conv_lhs => rw [hψa]
    exact Wall.HermitianForm.gram_ofMatrix ψ⟩
  obtain ⟨Ψ, ΦΨ, ΨΦ⟩ := (isEvenMatrix_gram (k := k) a.isNonsingular).inverse
  set ε := sign (k + 1) with hε
  have εε : ε * ε = 1 := QuadraticQuotient.sign_mul_sign
  have hΦH : Φᴴ = ε • Φ := herm.conjTranspose
  have hΨH : Ψᴴ = ε • Ψ := by
    have h₁ : Ψᴴ * Φᴴ = 1 := by rw [← conjTranspose_mul, ΦΨ, conjTranspose_one]
    have h₂ : (ε • Ψ) * Φᴴ = 1 := by
      rw [hΦH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, εε, one_smul, ΨΦ]
    have h₃ : Φᴴ * (ε • Ψ) = 1 := by
      rw [hΦH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, εε, one_smul, ΦΨ]
    calc Ψᴴ = Ψᴴ * (Φᴴ * (ε • Ψ)) := by rw [h₃, Matrix.mul_one]
      _ = ε • Ψ := by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  set κ₀ := Ψ * ψ * Ψ with hκ₀
  set χ := κ₀ - κ₀.map (truncGE n 0) with hχ
  set κ := κ₀ + (ε • χᴴ - χ) with hκ
  have hstar : Φ = ψ + ε • star ψ := herm.eq
  have hε' : ε = 1 ∨ ε = -1 := sign_cases (k + 1)
  obtain ⟨κsum, κM⟩ := kappa_identities (S := Matrix (Fin r) (Fin r) C) ε hε' ψ Φ Ψ χ hstar
    ΦΨ ΨΦ hΨH
  change κ + ε • κᴴ = Ψ at κsum
  change κᴴ * ψ * Ψ + Ψᴴ * ψ * κ - Ψᴴ * ψ * Ψ =
    (ε • (Ψ * ψ * (ε • χᴴ - χ)) + ε • χ) - ε • (ε • (Ψ * ψ * (ε • χᴴ - χ)) + ε • χ)ᴴ at κM
  have χneg : ∀ i j, ∀ d, 0 ≤ d → coef n d (χ i j) = 0 := by
    intro i j d hd
    rw [hχ, Matrix.sub_apply, map_apply, map_sub, coef_truncGE, ite_eq_left hd, sub_self]
  have κnonneg : ∀ i j, ∀ d < 0, coef n d (κ i j) = 0 := by
    intro i j d hd
    have e : κ i j = truncGE n 0 (κ₀ i j) + ε • star (χ j i) := by
      rw [hκ, hχ]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply,
        map_apply]
      abel
    rw [e, map_add, coef_truncGE, ite_eq_right (by omega), zero_add, map_zsmul, coef_star,
      χneg j i (-d) (by omega), star_zero, smul_zero]
  set P : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) C := fromBlocks 1 κ 1 (κ - Ψ) with hP
  set Q : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) C :=
    fromBlocks (1 - κ * Φ) (κ * Φ) Φ (-Φ) with hQ
  have PQ : P * Q = 1 := by
    have e₃ : 1 * (1 - κ * Φ) + (κ - Ψ) * Φ = 0 := by
      rw [Matrix.one_mul, Matrix.sub_mul, ΨΦ]
      abel
    have e₄ : 1 * (κ * Φ) + (κ - Ψ) * -Φ = 1 := by
      rw [Matrix.one_mul, Matrix.mul_neg, Matrix.sub_mul, ΨΦ]
      abel
    have e₁ : 1 * (1 - κ * Φ) + κ * Φ = 1 := by rw [Matrix.one_mul, sub_add_cancel]
    have e₂ : 1 * (κ * Φ) + κ * -Φ = 0 := by
      rw [Matrix.one_mul, Matrix.mul_neg, add_neg_cancel]
    rw [hP, hQ, fromBlocks_multiply, e₁, e₂, e₃, e₄, fromBlocks_one]
  have QP : Q * P = 1 := by
    have e₁ : (1 - κ * Φ) * 1 + κ * Φ * 1 = 1 := by
      rw [Matrix.mul_one, Matrix.mul_one, sub_add_cancel]
    have e₂ : (1 - κ * Φ) * κ + κ * Φ * (κ - Ψ) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc κ Φ Ψ, ΦΨ,
        Matrix.mul_one]
      abel
    have e₃ : Φ * 1 + -Φ * 1 = 0 := by rw [Matrix.mul_one, Matrix.mul_one, add_neg_cancel]
    have e₄ : Φ * κ + -Φ * (κ - Ψ) = 1 := by
      rw [Matrix.neg_mul, Matrix.mul_sub, ΦΨ]
      abel
    rw [hP, hQ, fromBlocks_multiply, e₁, e₂, e₃, e₄, fromBlocks_one]
  have hPiso : (a.form.sum a.form.neg).comp P =
      Wall.HermitianForm.hyperbolic (1 : FreeAbelian (n + 1) →* ℤˣ) (k + 1) r := by
    have sumform : a.form.sum a.form.neg =
        Wall.HermitianForm.ofMatrix (k + 1) (fromBlocks ψ 0 0 (-ψ)) := by
      conv_lhs => rw [hψa]
      rw [Wall.HermitianForm.neg_ofMatrix, Wall.HermitianForm.ofMatrix_sum]
    rw [sumform, Wall.HermitianForm.ofMatrix_comp, Wall.HermitianForm.hyperbolic]
    set X22 := ε • (Ψ * ψ * (ε • χᴴ - χ)) + ε • χ with hX22
    set X21 : Matrix (Fin r) (Fin r) C := ε • 1 - Ψ * ψᴴ with hX21
    refine Wall.HermitianForm.ofMatrix_eq_ofMatrix_iff.2 ⟨fromBlocks 0 0 X21 X22, ?_⟩
    have hψH : ψᴴ = ε • (Φ - ψ) := by
      have e : Φ - ψ = ε • ψᴴ := by rw [herm.eq, add_sub_cancel_left]
      rw [e, smul_smul, εε, one_smul]
    have X21H : X21ᴴ = ε • 1 - ψ * Ψᴴ := by
      rw [hX21, conjTranspose_sub, conjTranspose_zsmul, conjTranspose_one, conjTranspose_mul,
        conjTranspose_conjTranspose]
    have M12 : ψ * κ + -ψ * (κ - Ψ) = ψ * Ψ := by
      rw [Matrix.neg_mul, Matrix.mul_sub]
      abel
    have M21 : Ψᴴ * ψ = X21 := by
      have e : Ψ * ψᴴ = ε • (1 - Ψ * ψ) := by rw [hψH, Matrix.mul_smul, Matrix.mul_sub, ΨΦ]
      rw [hX21, e, smul_sub, sub_sub_cancel, hΨH, Matrix.smul_mul]
    have prod : Pᴴ * fromBlocks ψ 0 0 (-ψ) * P = fromBlocks 0 (ψ * Ψ) (Ψᴴ * ψ)
        (κᴴ * ψ * Ψ + Ψᴴ * ψ * κ - Ψᴴ * ψ * Ψ) := by
      rw [hP, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
      congr 1
      · simp
      · simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]
        exact M12
      · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
          conjTranspose_sub, Matrix.mul_neg, Matrix.sub_mul]
        abel
      · simp only [Matrix.mul_zero, add_zero, zero_add, conjTranspose_sub,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]
        abel
    have rel : fromBlocks (0 : Matrix (Fin r) (Fin r) C) 0 X21 X22 -
        ε • (fromBlocks (0 : Matrix (Fin r) (Fin r) C) 0 X21 X22)ᴴ =
        fromBlocks 0 (-(ε • X21ᴴ)) X21 (X22 - ε • X22ᴴ) := by
      rw [fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
        fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [prod, rel, fromBlocks_add, zero_add, zero_add, zero_add, κM, M21]
    congr 1
    rw [X21H, smul_sub, smul_smul, εε, one_smul, hΨH, Matrix.mul_smul, smul_smul, εε, one_smul]
    abel
  set d := SectionData.ofBases (a := a.form) (m := r) P Q PQ QP hPiso with hd
  have S : residueSection (n + 1) (k + 1) (EvenLGroup.mk a) = OddLGroup.mk d.U :=
    residueSection_mk a d.U d.P d.Q d.hPQ d.hQP d.hP d.hU
  set U' := Novikov.Wall.suMap (untwisted (swapLast n)) (k + 1) r d.U with hU'
  have U'mk : OddLGroup.map (untwisted (swapLast n))
      (residueSection (n + 1) (k + 1) (EvenLGroup.mk a)) = OddLGroup.mk U' := by
    rw [S, OddLGroup.map_mk]
  refine ⟨Ψ, κ, U', ΦΨ, ΨΦ, hΦH, hΨH, κsum, κnonneg, U'mk, fun N bΦ => ?_⟩
  have dP : d.P = P := rfl
  have dQ : d.Q = Q := rfl
  set Φ' := Φ.map (alpha n) with hΦ'
  set Ψ' := Ψ.map (alpha n) with hΨ'
  set κ' := κ.map (alpha n) with hκ'
  have mapone : (1 : Matrix (Fin r) (Fin r) C).map (alpha n) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have ΦΨ' : Φ' * Ψ' = 1 := by rw [hΦ', hΨ', ← Matrix.map_mul, ΦΨ, mapone]
  have ΨΦ' : Ψ' * Φ' = 1 := by rw [hΦ', hΨ', ← Matrix.map_mul, ΨΦ, mapone]
  set ζ : C := zMon n 1 with hζ
  set ζi : C := zMon n (-1) with hζi
  have ζζ : ζ * ζi = 1 := zMon_mul_neg 1
  have zD (j : ℤ) : (zDiag (n + 1) (Fin r) j).map (swapHom n) =
      fromBlocks 1 0 0 (incl (n + 1) (zMon n j) • 1) := by
    have e : (zMon (n + 1) j • (1 : Matrix (Fin r) (Fin r) D)).map (swapHom n) =
        incl (n + 1) (zMon n j) • 1 := by
      rw [Matrix.map_smul' _ _ _ (map_mul _), swapHom_zMon,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [zDiag, fromBlocks_map, e, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_zero _ (map_zero _)]
  have mapswap {α' β' : Type} (M : Matrix α' β' C) :
      (M.map (incl (n + 1))).map (swapHom n) = M.map (alpha n) :=
    Matrix.ext fun i j => swapHom_incl (M i j)
  have valInv : (U'⁻¹).1.val = Q.map (alpha n) * fromBlocks 1 0 0 (incl (n + 1) ζi • 1) *
      P.map (alpha n) := by
    have e : (U'⁻¹).1.val = (d.U⁻¹).1.val.map (swapHom n) := by
      rw [hU', ← map_inv]
      rfl
    rw [e, d.val_inv, Matrix.map_mul, Matrix.map_mul, mapswap, mapswap, zD, dP, dQ]
  have Pmap : P.map (alpha n) = fromBlocks 1 κ' 1 (κ' - Ψ') := by
    rw [hP, fromBlocks_map, mapone, Matrix.map_sub _ (map_sub _)]
  have Qmap : Q.map (alpha n) = fromBlocks (1 - κ' * Φ') (κ' * Φ') Φ' (-Φ') := by
    rw [hQ, fromBlocks_map, Matrix.map_sub _ (map_sub _), Matrix.map_neg _ (map_neg _),
      Matrix.map_mul, mapone]
  refine
    { ΦΨ := ΦΨ'
      ΨΦ := ΨΦ'
      ΦH := ?_
      ΨH := ?_
      κsum := ?_
      κnonneg := ?_
      bound := ?_
      valInv := ?_ }
  · rw [hΦ', ← map_alpha_conjTranspose, hΦH, Matrix.map_smul _ _ (map_zsmul _ _)]
  · rw [hΨ', ← map_alpha_conjTranspose, hΨH, Matrix.map_smul _ _ (map_zsmul _ _)]
  · have h := congrArg (fun M : Matrix (Fin r) (Fin r) C => M.map (alpha n)) κsum
    rw [Matrix.map_add _ (map_add _), Matrix.map_smul _ _ (map_zsmul _ _),
      map_alpha_conjTranspose] at h
    exact h
  · intro i j d hd
    rw [hκ', map_apply, coef_alpha, κnonneg i j d hd, map_zero]
  · intro i j d hd
    rw [hΦ', map_apply, coef_alpha] at hd
    exact bΦ i j d fun e => hd (by rw [e, map_zero])
  · have Pmap : P.map (alpha n) = fromBlocks 1 κ' 1 (κ' - Ψ') := by
      rw [hP, fromBlocks_map, mapone, Matrix.map_sub _ (map_sub _)]
    have Qmap : Q.map (alpha n) = fromBlocks (1 - κ' * Φ') (κ' * Φ') Φ' (-Φ') := by
      rw [hQ, fromBlocks_map, Matrix.map_sub _ (map_sub _), Matrix.map_neg _ (map_neg _),
        Matrix.map_mul, mapone]
    rw [valInv, Qmap, Pmap]

end Novikov.WallSurgery.Tori.EvenResidue
