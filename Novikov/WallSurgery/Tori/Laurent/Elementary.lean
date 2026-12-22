module

public import Novikov.WallSurgery.Tori.Laurent.Coefficients
public import Novikov.WallSurgery.Tori.Laurent.ProjectiveForm

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open _root_.Novikov.WallSurgery.Odd (simpleGL_eq_top oddClass_mul oddClass_of_mem_TU
  oddClass_one oddClass_eq_of_lagrangian)
open Matrix
open scoped Matrix

variable {n k r s t : ℕ}

local notation "Λ" => LaurentCoeff (n + 1)

theorem mem_TU_of_toBlocks₂₁ (E : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k t)
    (h0 : E.1.val.toBlocks₂₁ = 0) : E ∈ TU (1 : FreeAbelian (n + 1) →* ℤˣ) k t := by
  have h1 : (E.1.val.toBlocks₂₂)ᴴ * E.1.val.toBlocks₁₁ = 1 := by
    have h := congrArg (fun M : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) Λ => M.toBlocks₁₁)
      (Units.inv_mul E.1)
    change ((E⁻¹).1.val * E.1.val).toBlocks₁₁ =
      (1 : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) Λ).toBlocks₁₁ at h
    rw [val_inv_eq, ← fromBlocks_one, toBlocks_fromBlocks₁₁] at h
    conv_lhs at h => rw [← fromBlocks_toBlocks E.1.val, h0]
    simpa only [fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero] using h
  refine ⟨h0, ⟨E.1.val.toBlocks₁₁, (E.1.val.toBlocks₂₂)ᴴ, mul_eq_one_comm.1 h1, h1⟩, ?_, rfl⟩
  rw [simpleGL_eq_top]
  trivial

theorem oddClass_eq_zero_of_toBlocks₁₂ (E : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k t)
    (h0 : E.1.val.toBlocks₁₂ = 0) : OddLGroup.mk E = 0 := by
  set σ := sigmaSU (1 : FreeAbelian (n + 1) →* ℤˣ) k t
  have h : OddLGroup.mk (σ * E * σ⁻¹) = 0 := by
    refine oddClass_of_mem_TU (mem_TU_of_toBlocks₂₁ _ ?_)
    have e : σ.1.val * E.1.val * (σ⁻¹).1.val =
        fromBlocks E.1.val.toBlocks₂₂ (sign k • E.1.val.toBlocks₂₁) 0 E.1.val.toBlocks₁₁ := by
      change fromBlocks 0 1 (sign k • 1) 0 * E.1.val * fromBlocks 0 (sign k • 1) 1 0 = _
      conv_lhs => rw [← fromBlocks_toBlocks E.1.val, h0]
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        QuadraticQuotient.sign_mul_sign, one_smul]
    change (σ.1.val * E.1.val * (σ⁻¹).1.val).toBlocks₂₁ = 0
    rw [e, toBlocks_fromBlocks₂₁]
  rw [oddClass_mul, oddClass_mul, add_right_comm, ← oddClass_mul σ, mul_inv_cancel, oddClass_one,
    zero_add] at h
  exact h

def unitaryOfQEquiv (U V : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) Λ) (hUV : U * V = 1)
    (hVU : V * U = 1) (h : QEquiv k (Uᴴ * hyp (n + 1) t * U) (hyp (n + 1) t)) :
    SU (1 : FreeAbelian (n + 1) →* ℤˣ) k t :=
  ⟨⟨U, V, hUV, hVU⟩, HermitianForm.mem_unitaryGroup_ofMatrix_iff.2 (ofMatrix_eq_of_qEquiv h), by
    rw [simpleGL_eq_top]
    trivial⟩

theorem exists_sum_unitary
    (T T' : Matrix ((Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s)) ((Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s)) Λ)
    (h₁ : T * T' = 1) (h₂ : T' * T = 1)
    (h : QEquiv k (Tᴴ * fromBlocks (hyp (n + 1) r) 0 0 (hyp (n + 1) s) * T)
      (fromBlocks (hyp (n + 1) r) 0 0 (hyp (n + 1) s))) :
    ∃ E : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k (r + s),
      E.1.val = T.submatrix (hypSumEquiv r s).symm (hypSumEquiv r s).symm := by
  have hh : hyp (n + 1) (r + s) = (fromBlocks (hyp (n + 1) r) 0 0 (hyp (n + 1) s)).submatrix
      (hypSumEquiv r s).symm (hypSumEquiv r s).symm := by
    rw [← hyp_submatrix_hypSumEquiv, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  refine ⟨unitaryOfQEquiv (T.submatrix (hypSumEquiv r s).symm (hypSumEquiv r s).symm)
    (T'.submatrix (hypSumEquiv r s).symm (hypSumEquiv r s).symm)
    (by rw [submatrix_mul_equiv, h₁, submatrix_one_equiv])
    (by rw [submatrix_mul_equiv, h₂, submatrix_one_equiv]) ?_, rfl⟩
  obtain ⟨χ, hχ⟩ := h
  refine ⟨χ.submatrix (hypSumEquiv r s).symm (hypSumEquiv r s).symm, ?_⟩
  rw [hh, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hχ,
    conjTranspose_submatrix]
  rfl

def transvectionMatrix (k : ℕ) (f : Matrix (Fin r ⊕ Fin r) (Fin s) Λ)
    (Θ : Matrix (Fin s) (Fin s) Λ) :
    Matrix ((Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s)) ((Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s)) Λ :=
  fromBlocks 1 (fromCols (-f) 0) (fromRows 0 (fᴴ * symm k (hyp (n + 1) r)))
    (fromBlocks 1 0 (-Θ) 1)

theorem transvectionMatrix_mul (f g : Matrix (Fin r ⊕ Fin r) (Fin s) Λ)
    (Θ Θ' : Matrix (Fin s) (Fin s) Λ) :
    transvectionMatrix k f Θ * transvectionMatrix k g Θ' =
      transvectionMatrix k (f + g) (Θ + Θ' + fᴴ * symm k (hyp (n + 1) r) * g) := by
  rw [transvectionMatrix, transvectionMatrix, transvectionMatrix, fromBlocks_multiply]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · rw [fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul]
  · rw [Matrix.one_mul, fromCols_mul_fromBlocks]
    refine Matrix.ext fun i j => ?_
    rcases j with j | j
    · simp only [Matrix.add_apply, fromCols_apply_inl, Matrix.mul_one, Matrix.zero_mul, add_zero,
        Matrix.neg_apply]
      ring
    · simp only [Matrix.add_apply, fromCols_apply_inr, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        Matrix.zero_apply]
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i
    · simp only [Matrix.add_apply, fromRows_apply_inl, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, Matrix.zero_apply]
    · simp only [Matrix.add_apply, fromRows_apply_inr, Matrix.one_mul, Matrix.mul_zero, zero_add,
        conjTranspose_add, Matrix.add_mul]
  · rw [fromRows_mul_fromCols, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, fromBlocks_add, Matrix.mul_neg, neg_zero]
    refine fromBlocks_inj.2 ⟨rfl, rfl, ?_, rfl⟩
    abel

theorem transvectionMatrix_zero :
    transvectionMatrix k (0 : Matrix (Fin r ⊕ Fin r) (Fin s) Λ) 0 = 1 := by
  rw [transvectionMatrix, conjTranspose_zero, Matrix.zero_mul, neg_zero, neg_zero, fromCols_zero,
    fromRows_zero, fromBlocks_one, fromBlocks_one]

theorem qEquiv_transvectionMatrix (f : Matrix (Fin r ⊕ Fin r) (Fin s) Λ)
    (Θ : Matrix (Fin s) (Fin s) Λ) (hΘ : QEquiv k Θ (fᴴ * hyp (n + 1) r * f)) :
    QEquiv k ((transvectionMatrix k f Θ)ᴴ *
        fromBlocks (hyp (n + 1) r) 0 0 (hyp (n + 1) s) * transvectionMatrix k f Θ)
      (fromBlocks (hyp (n + 1) r) 0 0 (hyp (n + 1) s)) := by
  obtain ⟨χ₁, hΘ⟩ := hΘ
  set ψ := hyp (n + 1) r with hψ
  set M := symm k ψ with hM
  set h := hyp (n + 1) s with hh
  set B : Matrix (Fin r ⊕ Fin r) (Fin s ⊕ Fin s) Λ := fromCols (-f) 0 with hB
  set C : Matrix (Fin s ⊕ Fin s) (Fin r ⊕ Fin r) Λ := fromRows 0 (fᴴ * M) with hC
  set D : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) Λ := fromBlocks 1 0 (-Θ) 1 with hD
  have hhC : h * C = fromRows (fᴴ * M) 0 := by
    rw [hh, hC, hyp, fromBlocks_mul_fromRows]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hCh : Cᴴ * h = 0 := by
    rw [hh, hC, hyp, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero,
      fromCols_mul_fromBlocks]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, fromCols_zero]
  have hBψ : Bᴴ * ψ = fromRows (-(fᴴ * ψ)) 0 := by
    rw [hB, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_neg,
      conjTranspose_zero, fromRows_mul, Matrix.neg_mul, Matrix.zero_mul]
  have hψB : ψ * B = fromCols (-(ψ * f)) 0 := by
    rw [hB, mul_fromCols, Matrix.mul_neg, Matrix.mul_zero]
  have hBψB : Bᴴ * ψ * B = fromBlocks (fᴴ * ψ * f) 0 0 0 := by
    rw [hBψ, hB, fromRows_mul_fromCols]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_zero, Matrix.zero_mul,
      neg_zero]
  have hDhC : Dᴴ * (h * C) = fromRows (fᴴ * M) 0 := by
    rw [hhC, hD, fromBlocks_conjTranspose, fromBlocks_mul_fromRows]
    simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero]
  have hhD : h * D = fromBlocks (-Θ) 1 0 0 := by
    rw [hh, hD, hyp, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_zero, add_zero,
      Matrix.mul_one]
  have hDhD : Dᴴ * (h * D) = fromBlocks (-Θ) 1 0 0 := by
    rw [hhD, hD, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero]
  have e : (transvectionMatrix k f Θ)ᴴ * fromBlocks ψ 0 0 h * transvectionMatrix k f Θ =
      fromBlocks ψ (ψ * B) (Bᴴ * ψ + Dᴴ * (h * C)) (Bᴴ * ψ * B + Dᴴ * (h * D)) := by
    change (fromBlocks 1 B C D)ᴴ * fromBlocks ψ 0 0 h * fromBlocks 1 B C D = _
    rw [fromBlocks_conjTranspose, conjTranspose_one, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add, hCh]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_assoc]
  have hsum : -(fᴴ * ψ) + fᴴ * M = sign k • (fᴴ * ψᴴ) := by
    rw [hM, symm, Matrix.mul_add, Matrix.mul_smul]
    abel
  have h21 : Bᴴ * ψ + Dᴴ * (h * C) = fromRows (sign k • (fᴴ * ψᴴ)) 0 := by
    rw [hBψ, hDhC, ← hsum]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i
    · rfl
    · exact add_zero 0
  have h22 : Bᴴ * ψ * B + Dᴴ * (h * D) = fromBlocks (fᴴ * ψ * f - Θ) 1 0 0 := by
    rw [hBψB, hDhD, fromBlocks_add, ← sub_eq_add_neg, zero_add, add_zero]
  rw [e, h21, h22, hψB]
  refine ⟨fromBlocks 0 (fromCols (-(ψ * f)) 0) 0 (fromBlocks (-χ₁) 0 0 0), ?_⟩
  have hY : (fromCols (-(ψ * f)) 0 : Matrix (Fin r ⊕ Fin r) (Fin s ⊕ Fin s) Λ)ᴴ =
      fromRows (-(fᴴ * ψᴴ)) 0 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_neg, conjTranspose_zero,
      conjTranspose_mul]
  rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero, hY,
    fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_neg, fromBlocks_smul,
    fromBlocks_smul]
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [smul_zero, neg_zero, add_zero]
  · simp only [smul_zero, neg_zero, add_zero, zero_add]
  · simp only [zero_add]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i
    · simp only [Matrix.neg_apply, Matrix.smul_apply, fromRows_apply_inl, smul_neg, neg_neg]
    · simp only [Matrix.neg_apply, Matrix.smul_apply, fromRows_apply_inr, Matrix.zero_apply,
        smul_zero, neg_zero]
  · rw [hh, hyp, fromBlocks_add]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [hΘ]
      simp only [smul_neg, neg_neg]
      abel
    all_goals simp only [smul_zero, neg_zero, add_zero]

theorem exists_transvection (f : Matrix (Fin r ⊕ Fin r) (Fin s) Λ)
    (Θ : Matrix (Fin s) (Fin s) Λ) (hΘ : QEquiv k Θ (fᴴ * hyp (n + 1) r * f)) :
    ∃ E : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k (r + s),
      E.1.val = (Matrix.fromBlocks 1 (Matrix.fromCols (-f) 0)
          (Matrix.fromRows 0 (fᴴ * symm k (hyp (n + 1) r)))
          (Matrix.fromBlocks 1 0 (-Θ) 1)).submatrix
            (hypSumEquiv r s).symm (hypSumEquiv r s).symm ∧
        OddLGroup.mk E = 0 := by
  set M := symm k (hyp (n + 1) r) with hM
  have e₁ : Θ + (fᴴ * M * f - Θ) + fᴴ * M * -f = 0 := by
    rw [Matrix.mul_neg]
    abel
  have e₂ : fᴴ * M * f - Θ + Θ + (-f)ᴴ * M * f = 0 := by
    rw [conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul]
    abel
  have h₁ : transvectionMatrix k f Θ * transvectionMatrix k (-f) (fᴴ * M * f - Θ) = 1 := by
    rw [transvectionMatrix_mul, add_neg_cancel, ← hM, e₁, transvectionMatrix_zero]
  have h₂ : transvectionMatrix k (-f) (fᴴ * M * f - Θ) * transvectionMatrix k f Θ = 1 := by
    rw [transvectionMatrix_mul, neg_add_cancel, ← hM, e₂, transvectionMatrix_zero]
  obtain ⟨E, hE⟩ := exists_sum_unitary (k := k) _ _ h₁ h₂ (qEquiv_transvectionMatrix f Θ hΘ)
  refine ⟨E, hE, oddClass_eq_zero_of_toBlocks₁₂ E (Matrix.ext fun i j => ?_)⟩
  change E.1.val (.inl i) (.inr j) = 0
  rw [hE, submatrix_apply]
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)).surjective j
  have hi (x : Fin r ⊕ Fin s) : (hypSumEquiv r s).symm (.inl (finSumFinEquiv x)) =
      (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin s) (Fin s)).symm (.inl x) := by
    rw [Equiv.symm_apply_eq]
    exact (congrArg (fun z => (finSumFinEquiv.sumCongr finSumFinEquiv) z)
      (Equiv.apply_symm_apply (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin s) (Fin s))
        (.inl x))).symm
  have hj (x : Fin r ⊕ Fin s) : (hypSumEquiv r s).symm (.inr (finSumFinEquiv x)) =
      (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin s) (Fin s)).symm (.inr x) := by
    rw [Equiv.symm_apply_eq]
    exact (congrArg (fun z => (finSumFinEquiv.sumCongr finSumFinEquiv) z)
      (Equiv.apply_symm_apply (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin s) (Fin s))
        (.inr x))).symm
  rw [hi, hj]
  rcases i with i | i <;> rcases j with j | j
  · change (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) (.inl i) (.inr j) = 0
    exact one_apply_ne Sum.inl_ne_inr
  · rfl
  · rfl
  · rfl

theorem exists_shear (η : Matrix (Fin s) (Fin s) Λ) (hη : QEquiv k ηᴴ 0) :
    ∃ E : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k (r + s),
      E.1.val = (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 1 η 0 1)).submatrix
          (hypSumEquiv r s).symm (hypSumEquiv r s).symm ∧
        OddLGroup.mk E = 0 := by
  have hmul (a b : Matrix (Fin s) (Fin s) Λ) :
      (fromBlocks 1 0 0 (fromBlocks 1 a 0 1) :
        Matrix ((Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s)) ((Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s)) Λ) *
          fromBlocks 1 0 0 (fromBlocks 1 b 0 1) =
        fromBlocks 1 0 0 (fromBlocks 1 (b + a) 0 1) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one]
  have hone : (fromBlocks 1 0 0 (fromBlocks 1 0 0 1) :
      Matrix ((Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s)) ((Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s)) Λ) = 1 := by
    rw [fromBlocks_one, fromBlocks_one]
  have h : QEquiv k ((fromBlocks 1 0 0 (fromBlocks 1 η 0 1))ᴴ *
        fromBlocks (hyp (n + 1) r) 0 0 (hyp (n + 1) s) * fromBlocks 1 0 0 (fromBlocks 1 η 0 1))
      (fromBlocks (hyp (n + 1) r) 0 0 (hyp (n + 1) s)) := by
    have e : (fromBlocks 1 0 0 (fromBlocks 1 η 0 1))ᴴ *
          fromBlocks (hyp (n + 1) r) 0 0 (hyp (n + 1) s) * fromBlocks 1 0 0 (fromBlocks 1 η 0 1) =
        fromBlocks (hyp (n + 1) r) 0 0 (fromBlocks 0 1 0 ηᴴ) := by
      rw [fromBlocks_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
        fromBlocks_multiply]
      simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      refine congrArg _ ?_
      rw [hyp, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [e]
    refine QEquiv.fromBlocks (QEquiv.refl _) ?_
    obtain ⟨χ, hχ⟩ := hη
    rw [zero_add] at hχ
    refine ⟨fromBlocks 0 0 0 χ, ?_⟩
    rw [hyp, fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, fromBlocks_add, hχ]
    simp only [conjTranspose_zero, smul_zero, neg_zero, add_zero, zero_add, sub_eq_add_neg]
  obtain ⟨E, hE⟩ := exists_sum_unitary (k := k) (fromBlocks 1 0 0 (fromBlocks 1 η 0 1))
    (fromBlocks 1 0 0 (fromBlocks 1 (-η) 0 1))
    (by rw [hmul, neg_add_cancel, hone]) (by rw [hmul, add_neg_cancel, hone]) h
  refine ⟨E, hE, oddClass_of_mem_TU (mem_TU_of_toBlocks₂₁ E (Matrix.ext fun i j => ?_))⟩
  change E.1.val (.inr i) (.inl j) = 0
  rw [hE, submatrix_apply]
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)).surjective j
  have hi (x : Fin r ⊕ Fin s) : (hypSumEquiv r s).symm (.inl (finSumFinEquiv x)) =
      (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin s) (Fin s)).symm (.inl x) := by
    rw [Equiv.symm_apply_eq]
    exact (congrArg (fun z => (finSumFinEquiv.sumCongr finSumFinEquiv) z)
      (Equiv.apply_symm_apply (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin s) (Fin s))
        (.inl x))).symm
  have hj (x : Fin r ⊕ Fin s) : (hypSumEquiv r s).symm (.inr (finSumFinEquiv x)) =
      (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin s) (Fin s)).symm (.inr x) := by
    rw [Equiv.symm_apply_eq]
    exact (congrArg (fun z => (finSumFinEquiv.sumCongr finSumFinEquiv) z)
      (Equiv.apply_symm_apply (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin s) (Fin s))
        (.inr x))).symm
  rw [hj, hi]
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem oddClass_eq_include_aug_of_trunc (γ : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r)
    (h : ∀ y : Fin r → Λ, ∃ y' : Fin r → Λ,
      (fun i => truncGE n 0 ((γ.1.val *ᵥ Sum.elim y 0) i)) = γ.1.val *ᵥ Sum.elim y' 0) :
    OddLGroup.mk γ = OddLGroup.map (untwisted (freeIncl n))
      (OddLGroup.map (untwisted (freeInit n)) (OddLGroup.mk γ)) := by
  set β := suMap (untwisted (freeIncl n)) k r (suMap (untwisted (freeInit n)) k r γ)
  change OddLGroup.mk γ = OddLGroup.mk β
  have elim_add (y y' : Fin r → Λ) : (Sum.elim (y + y') 0 : Fin r ⊕ Fin r → Λ) =
      Sum.elim y 0 + Sum.elim y' 0 := by
    funext i
    rcases i with i | i
    · rfl
    · exact (add_zero (0 : Λ)).symm
  have elim_smul (c : Λ) (y : Fin r → Λ) : (Sum.elim (c • y) 0 : Fin r ⊕ Fin r → Λ) =
      c • Sum.elim y 0 := by
    funext i
    rcases i with i | i
    · rfl
    · exact (mul_zero c).symm
  have elim_zero : (Sum.elim 0 0 : Fin r ⊕ Fin r → Λ) = 0 := by
    funext i
    rcases i with i | i <;> rfl
  let span (U : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) :
      Submodule Λ (Fin r ⊕ Fin r → Λ) :=
    { carrier := {x | ∃ y : Fin r → Λ, x = U *ᵥ Sum.elim y 0}
      zero_mem' := ⟨0, by rw [elim_zero, mulVec_zero]⟩
      add_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
        exact ⟨y + y', by rw [elim_add, mulVec_add]⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl⟩
        exact ⟨c • y, by rw [elim_smul, mulVec_smul]⟩ }
  set L := span γ.1.val
  have htr0 (x : Fin r ⊕ Fin r → Λ) (hx : x ∈ L) : (fun i => truncGE n 0 (x i)) ∈ L := by
    obtain ⟨y, rfl⟩ := hx
    exact h y
  have htr (N : ℤ) (x : Fin r ⊕ Fin r → Λ) (hx : x ∈ L) : (fun i => truncGE n N (x i)) ∈ L := by
    have e : (fun i => truncGE n N (x i)) =
        zMon n N • fun i => truncGE n 0 ((zMon n (-N) • x) i) := by
      funext i
      refine laurent_ext fun j => ?_
      change _ = coef n j (zMon n N * truncGE n 0 (zMon n (-N) * x i))
      rw [coef_zMon_mul, coef_truncGE, coef_truncGE, coef_zMon_mul,
        show j - N - -N = j by ring]
      exact if_congr (by omega) rfl rfl
    rw [e]
    exact L.smul_mem _ (htr0 _ (L.smul_mem _ hx))
  have hcoef (j : ℤ) (x : Fin r ⊕ Fin r → Λ) (hx : x ∈ L) : (fun i => incl n (coef n j (x i))) ∈ L := by
    have e : (fun i => incl n (coef n j (x i))) =
        zMon n (-j) • ((fun i => truncGE n j (x i)) - fun i => truncGE n (j + 1) (x i)) := by
      funext i
      refine laurent_ext fun m => ?_
      change _ = coef n m (zMon n (-j) * (truncGE n j (x i) - truncGE n (j + 1) (x i)))
      rw [coef_zMon_mul, map_sub, coef_truncGE, coef_truncGE, coef_incl, sub_neg_eq_add]
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left rfl, zero_add, ite_eq_left le_rfl, ite_eq_right (by omega), sub_zero]
      · rw [ite_eq_right hm]
        by_cases hm' : 0 ≤ m
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_self]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    rw [e]
    exact L.smul_mem _ (L.sub_mem (htr j x hx) (htr (j + 1) x hx))
  set ρ := (incl n).comp (aug n) with hρ
  have hρincl (a : LaurentCoeff n) : ρ (incl n a) = incl n a := by
    rw [hρ, RingHom.comp_apply, aug_incl]
  have hdecomp (x : Fin r ⊕ Fin r → Λ) :
      ∃ S : Finset ℤ, ∀ i, zSupport (x i) ⊆ S :=
    ⟨Finset.univ.biUnion fun i => zSupport (x i),
      fun i => Finset.subset_biUnion_of_mem (fun i => zSupport (x i)) (Finset.mem_univ i)⟩
  have haug (x : Fin r ⊕ Fin r → Λ) (hx : x ∈ L) : ρ ∘ x ∈ L := by
    obtain ⟨S, hS⟩ := hdecomp x
    have e : ρ ∘ x = ∑ j ∈ S, fun i => incl n (coef n j (x i)) := by
      funext i
      rw [Finset.sum_apply, ← map_sum]
      change incl n (aug n (x i)) = _
      refine congrArg (incl n) ?_
      conv_lhs => rw [← sum_zMon_mul_incl_coef (x i) (hS i)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, aug_zMon, one_mul, aug_incl]
    rw [e]
    exact L.sum_mem fun j _ => hcoef j x hx
  have hβ (v : Fin r ⊕ Fin r → Λ) : β.1.val *ᵥ (ρ ∘ v) = ρ ∘ (γ.1.val *ᵥ v) := by
    have e : β.1.val = γ.1.val.map ρ := rfl
    rw [e]
    exact funext fun i => (RingHom.map_mulVec ρ γ.1.val v i).symm
  have hρelim (y : Fin r → Λ) : ρ ∘ (Sum.elim y 0 : Fin r ⊕ Fin r → Λ) = Sum.elim (ρ ∘ y) 0 := by
    funext i
    rcases i with i | i
    · rfl
    · exact map_zero ρ
  have h₁ (x : Fin r ⊕ Fin r → Λ) (hx : x ∈ L) : x ∈ span β.1.val := by
    obtain ⟨S, hS⟩ := hdecomp x
    have e : x = ∑ j ∈ S, zMon n j • fun i => incl n (coef n j (x i)) := by
      funext i
      rw [Finset.sum_apply]
      exact (sum_zMon_mul_incl_coef (x i) (hS i)).symm
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    obtain ⟨y, hy⟩ := hcoef j x hx
    refine ⟨ρ ∘ y, ?_⟩
    have e' : ρ ∘ (fun i => incl n (coef n j (x i))) = fun i => incl n (coef n j (x i)) :=
      funext fun i => hρincl _
    rw [← hρelim, hβ, ← hy, e']
  have h₂ (y : Fin r → Λ) : β.1.val *ᵥ Sum.elim y 0 ∈ L := by
    have e : (Sum.elim y 0 : Fin r ⊕ Fin r → Λ) =
        ∑ i, y i • Sum.elim (Pi.single i 1 : Fin r → Λ) 0 := by
      funext j
      rw [Finset.sum_apply]
      rcases j with j | j
      · change y j = ∑ i, y i * (Pi.single i 1 : Fin r → Λ) j
        rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi.symm, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
      · exact (Finset.sum_eq_zero fun i _ => mul_zero (y i)).symm
    rw [e, mulVec_sum]
    refine L.sum_mem fun i _ => ?_
    rw [mulVec_smul]
    refine L.smul_mem _ ?_
    have e' : ρ ∘ (Sum.elim (Pi.single i 1) 0 : Fin r ⊕ Fin r → Λ) =
        (Sum.elim (Pi.single i 1) 0 : Fin r ⊕ Fin r → Λ) := by
      rw [hρelim]
      refine congrArg (fun z : Fin r → Λ => (Sum.elim z 0 : Fin r ⊕ Fin r → Λ)) (funext fun j => ?_)
      change ρ ((Pi.single i 1 : Fin r → Λ) j) = (Pi.single i 1 : Fin r → Λ) j
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne hj, map_zero]
    rw [← e', hβ]
    exact haug _ ⟨Pi.single i 1, rfl⟩
  refine oddClass_eq_of_lagrangian γ β fun x => ⟨fun hx => h₁ x hx, ?_⟩
  rintro ⟨y, rfl⟩
  exact h₂ y

end Novikov.WallSurgery.Tori
