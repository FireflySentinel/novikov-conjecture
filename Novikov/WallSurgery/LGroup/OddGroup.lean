module

public import Novikov.WallSurgery.LGroup.Odd
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix
open scoped Matrix commutatorElement

variable {π : Type*} [Group π] {w : π →* ℤˣ} {k r : ℕ}

local notation "Λ" => OrientedGroupRing w

section Relations

variable (A : SU w k r)

theorem conjTranspose_mul_sigma_mul :
    (A.1.val)ᴴ * (sigmaGL w k r).val * A.1.val = (sigmaGL w k r).val := by
  have hψ : (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) +
      sign k • (fromBlocks 0 1 0 0)ᴴ = (sigmaGL w k r).val := by
    change _ = fromBlocks 0 1 (sign k • 1) 0
    rw [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
    simp
  have gram (M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) :
      (HermitianForm.ofMatrix (w := w) k M).gram = M + sign k • Mᴴ := by
    refine Matrix.ext fun i j => ?_
    change star (Pi.single i 1) ⬝ᵥ _ *ᵥ Pi.single j 1 = _
    rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply]
  have h := congrArg HermitianForm.gram ((mem_unitaryGroup_iff_comp _ _).1 A.2.1)
  rw [HermitianForm.hyperbolic, HermitianForm.ofMatrix_comp, gram, gram, hψ] at h
  refine Eq.trans ?_ h
  rw [← hψ]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem val_inv_eq : (A⁻¹).1.val =
    fromBlocks (A.1.val.toBlocks₂₂)ᴴ (sign k • (A.1.val.toBlocks₁₂)ᴴ)
      (sign k • (A.1.val.toBlocks₂₁)ᴴ) (A.1.val.toBlocks₁₁)ᴴ := by
  have h : (sigmaGL w k r).inv * (A.1.val)ᴴ * (sigmaGL w k r).val * A.1.val = 1 := by
    have h := congrArg (fun M => (sigmaGL w k r).inv * M) (conjTranspose_mul_sigma_mul A)
    simp only [← Matrix.mul_assoc] at h
    rw [h, (sigmaGL w k r).inv_val]
  have h' : (A⁻¹).1.val = (sigmaGL w k r).inv * (A.1.val)ᴴ * (sigmaGL w k r).val := by
    have hA : A.1.val * (A⁻¹).1.val = 1 := Units.mul_inv A.1
    calc (A⁻¹).1.val = (sigmaGL w k r).inv * (A.1.val)ᴴ * (sigmaGL w k r).val * A.1.val *
          (A⁻¹).1.val := by rw [h, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hA, Matrix.mul_one]
  rw [h']
  change fromBlocks 0 (sign k • 1) 1 0 * (A.1.val)ᴴ * fromBlocks 0 1 (sign k • 1) 0 = _
  conv_lhs => rw [← fromBlocks_toBlocks A.1.val]
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, QuadraticQuotient.sign_mul_sign,
    one_smul]

theorem exists_toBlocks_eq_sub :
    (∃ χ : Matrix (Fin r) (Fin r) Λ,
      (A.1.val.toBlocks₁₁)ᴴ * A.1.val.toBlocks₂₁ = χ - sign k • χᴴ) ∧
    ∃ χ : Matrix (Fin r) (Fin r) Λ,
      (A.1.val.toBlocks₁₂)ᴴ * A.1.val.toBlocks₂₂ = χ - sign k • χᴴ := by
  obtain ⟨χ, hχ⟩ := HermitianForm.ofMatrix_eq_ofMatrix_iff.1
    (HermitianForm.mem_unitaryGroup_ofMatrix_iff.1 A.2.1)
  have h : (A.1.val)ᴴ * fromBlocks 0 1 0 0 * A.1.val =
      fromBlocks ((A.1.val.toBlocks₁₁)ᴴ * A.1.val.toBlocks₂₁)
        ((A.1.val.toBlocks₁₁)ᴴ * A.1.val.toBlocks₂₂)
        ((A.1.val.toBlocks₁₂)ᴴ * A.1.val.toBlocks₂₁)
        ((A.1.val.toBlocks₁₂)ᴴ * A.1.val.toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks A.1.val]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp
  rw [h] at hχ
  refine ⟨⟨χ.toBlocks₁₁, ?_⟩, χ.toBlocks₂₂, ?_⟩
  · have := congrArg toBlocks₁₁ hχ
    rw [toBlocks_fromBlocks₁₁] at this
    refine this.trans (Matrix.ext fun i j => ?_)
    exact zero_add _
  · have := congrArg toBlocks₂₂ hχ
    rw [toBlocks_fromBlocks₂₂] at this
    refine this.trans (Matrix.ext fun i j => ?_)
    exact zero_add _

end Relations

def signGL (w : π →* ℤˣ) (r : ℕ) : GL (Fin r ⊕ Fin r) (OrientedGroupRing w) :=
  blockGL 1 (diagonalSignGL fun _ => -1)

theorem val_signGL : (signGL w r).val = fromBlocks 1 0 0 (-1) := by
  have h : ((diagonalSignGL fun _ => -1 : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) = -1 := by
    change diagonal _ = _
    rw [← diagonal_one, diagonal_neg]
    simp
  rw [signGL, val_blockGL, h, Units.val_one]

theorem signGL_mul_signGL : signGL w r * signGL w r = 1 := by
  refine Units.ext ?_
  rw [Units.val_mul, val_signGL, fromBlocks_multiply, Units.val_one, ← fromBlocks_one]
  simp

def primeSU (A : SU w k r) : SU w k r := by
  refine ⟨signGL w r * A.1 * signGL w r, ?_, ?_⟩
  swap
  · have h : signGL w r ∈ simpleGL (Fin r ⊕ Fin r) :=
      blockGL_mem_simpleGL (one_mem _) (diagonalSignGL_mem_simpleGL _)
    exact mul_mem (mul_mem h A.2.2) h
  refine HermitianForm.mem_unitaryGroup_ofMatrix_iff.2
    (HermitianForm.ofMatrix_eq_ofMatrix_iff.2 ?_)
  obtain ⟨χ, hχ⟩ := HermitianForm.ofMatrix_eq_ofMatrix_iff.1
    (HermitianForm.mem_unitaryGroup_ofMatrix_iff.1 A.2.1)
  set D : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ := (signGL w r).val with hD
  have hDH : Dᴴ = D := by
    rw [hD, val_signGL, fromBlocks_conjTranspose]
    simp
  have hψ : D * fromBlocks 0 1 0 0 * D =
      -(fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) := by
    rw [hD, val_signGL, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
    simp
  have hDD : D * D = 1 := by
    rw [hD, ← Units.val_mul, signGL_mul_signGL, Units.val_one]
  refine ⟨-(D * χ * D), ?_⟩
  change (D * A.1.val * D)ᴴ * fromBlocks 0 1 0 0 * (D * A.1.val * D) = _
  have h : (D * A.1.val * D)ᴴ * fromBlocks 0 1 0 0 * (D * A.1.val * D) =
      -(D * ((A.1.val)ᴴ * fromBlocks 0 1 0 0 * A.1.val) * D) := by
    have e : D * (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) * D =
        -fromBlocks 0 1 0 0 := hψ
    calc (D * A.1.val * D)ᴴ * fromBlocks 0 1 0 0 * (D * A.1.val * D)
        = D * (A.1.val)ᴴ * (D * fromBlocks 0 1 0 0 * D) * A.1.val * D := by
          simp only [conjTranspose_mul, hDH, Matrix.mul_assoc]
      _ = -(D * ((A.1.val)ᴴ * fromBlocks 0 1 0 0 * A.1.val) * D) := by
          rw [e]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [h, hχ]
  have hself : D * (fromBlocks 0 1 0 0 + (χ - sign k • χᴴ)) * D =
      -fromBlocks 0 1 0 0 + (D * χ * D - sign k • (D * χ * D)ᴴ) := by
    rw [Matrix.mul_add, Matrix.add_mul, hψ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    simp only [conjTranspose_mul, hDH, Matrix.mul_assoc]
  rw [hself, conjTranspose_neg, smul_neg]
  abel

theorem val_primeSU (A : SU w k r) : (primeSU A).1.val =
    fromBlocks A.1.val.toBlocks₁₁ (-A.1.val.toBlocks₁₂) (-A.1.val.toBlocks₂₁)
      A.1.val.toBlocks₂₂ := by
  change (signGL w r).val * A.1.val * (signGL w r).val = _
  conv_lhs => rw [← fromBlocks_toBlocks A.1.val]
  rw [val_signGL, fromBlocks_multiply, fromBlocks_multiply]
  simp

def upperSU {n : ℕ} (D : Matrix (Fin n) (Fin n) (OrientedGroupRing w)) : SU w k n := by
  refine ⟨upperGL (D - sign k • Dᴴ), ?_, upperGL_mem_simpleGL _⟩
  refine HermitianForm.mem_unitaryGroup_ofMatrix_iff.2
    (HermitianForm.ofMatrix_eq_ofMatrix_iff.2 ⟨fromBlocks 0 0 0 Dᴴ, ?_⟩)
  change (fromBlocks 1 (D - sign k • Dᴴ) 0 1)ᴴ * fromBlocks 0 1 0 0 *
    fromBlocks 1 (D - sign k • Dᴴ) 0 1 = _
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg (fromBlocks _ _ _ _),
    fromBlocks_neg, fromBlocks_add, fromBlocks_add]
  simp only [conjTranspose_zero, conjTranspose_one, conjTranspose_add, conjTranspose_neg,
    conjTranspose_zsmul, conjTranspose_conjTranspose, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.mul_one, add_zero, zero_add, smul_zero, neg_zero, sub_eq_add_neg]

theorem upperSU_mem_TU {n : ℕ} (D : Matrix (Fin n) (Fin n) Λ) :
    upperSU (k := k) D ∈ TU w k n := by
  have h : blockMatrix (upperSU (k := k) D).1 = fromBlocks 1 (D - sign k • Dᴴ) 0 1 := rfl
  refine ⟨?_, 1, one_mem _, ?_⟩
  · rw [h, toBlocks_fromBlocks₂₁]
  · rw [h, toBlocks_fromBlocks₁₁, Units.val_one]

theorem exists_TU_of_blocks {r : ℕ} {X : GL (Fin r ⊕ Fin r) Λ}
    (hX : X ∈ simpleGL (Fin r ⊕ Fin r))
    {Y Z D : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ} (hZ : (X.val)ᴴ * Z = 1)
    (hY : Zᴴ * Y = D - sign k • Dᴴ) :
    ∃ T ∈ TU w k (r + r),
      T.1.val.submatrix (sumIndex r r) (sumIndex r r) = fromBlocks X.val Y 0 Z := by
  set e : Fin r ⊕ Fin r ≃ Fin (r + r) := finSumFinEquiv
  set X' := reindexGL e X
  have hX' : X' ∈ simpleGL (Fin (r + r)) := reindexGL_mem_simpleGL e hX
  refine ⟨hyperbolicSU hX' * upperSU (D.submatrix e.symm e.symm),
    mul_mem (hyperbolicSU_mem_TU hX') (upperSU_mem_TU _), ?_⟩
  have hZX : Zᴴ * X.val = 1 := by
    have := congrArg conjTranspose hZ
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  have hXZ : X.val * Zᴴ = 1 := by
    calc X.val * Zᴴ = X.val * (Zᴴ * X.val * (X⁻¹).val) := by
          rw [Matrix.mul_assoc Zᴴ, X.mul_inv, Matrix.mul_one]
      _ = 1 := by rw [hZX, Matrix.one_mul, X.mul_inv]
  have hZ' : Z * (X.val)ᴴ = 1 := by
    have := congrArg conjTranspose hXZ
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  have hXC : X.val * (D - sign k • Dᴴ) = Y := by
    rw [← hY, ← Matrix.mul_assoc, hXZ, Matrix.one_mul]
  have hstar : (((star X')⁻¹ : GL (Fin (r + r)) Λ) : Matrix (Fin (r + r)) (Fin (r + r)) Λ) =
      Z.submatrix e.symm e.symm := by
    have h : (((star X' : GL (Fin (r + r)) Λ)) : Matrix (Fin (r + r)) (Fin (r + r)) Λ) =
        (X.val)ᴴ.submatrix e.symm e.symm := by
      rw [Units.coe_star, val_reindexGL, star_eq_conjTranspose, conjTranspose_submatrix]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, submatrix_mul_equiv, hZ, submatrix_one_equiv]
  have hC : D.submatrix e.symm e.symm - sign k • (D.submatrix e.symm e.symm)ᴴ =
      (D - sign k • Dᴴ).submatrix e.symm e.symm := by
    rw [conjTranspose_submatrix]
    rfl
  have h : (hyperbolicSU (k := k) hX' * upperSU (D.submatrix e.symm e.symm)).1.val =
      fromBlocks X'.val (Y.submatrix e.symm e.symm) 0 (Z.submatrix e.symm e.symm) := by
    change (hyperbolicGL X').val * fromBlocks 1 (D.submatrix e.symm e.symm -
      sign k • (D.submatrix e.symm e.symm)ᴴ) 0 1 = _
    rw [hyperbolicGL, val_blockGL, hstar, hC, fromBlocks_multiply, val_reindexGL,
      submatrix_mul_equiv, hXC]
    simp
  rw [h, val_reindexGL]
  refine Matrix.ext fun a b => ?_
  rcases a with a | a <;> rcases b with b | b <;>
    simp [sumIndex, e, Equiv.sumCongr_apply]

theorem exists_TU_mul_sumSU_eq (A : SU w k r) :
    ∃ T ∈ TU w k (r + r), ∃ T' ∈ TU w k (r + r),
      T * sumSU (sigmaSU w k r) A⁻¹ = sumSU (primeSU A) (sigmaSU w k r) * T' := by
  set α := A.1.val.toBlocks₁₁ with hα
  set β := A.1.val.toBlocks₁₂ with hβ
  set γ := A.1.val.toBlocks₂₁ with hγ
  set δ := A.1.val.toBlocks₂₂ with hδ
  set ε := sign k with hε
  have εε : ε * ε = 1 := QuadraticQuotient.sign_mul_sign
  have hAm : A.1.val = fromBlocks α β γ δ := (fromBlocks_toBlocks _).symm
  have hAi : (A⁻¹).1.val = fromBlocks δᴴ (ε • βᴴ) (ε • γᴴ) αᴴ := val_inv_eq A
  have right : fromBlocks α β γ δ * fromBlocks δᴴ (ε • βᴴ) (ε • γᴴ) αᴴ = 1 := by
    rw [← hAm, ← hAi]
    exact Units.mul_inv A.1
  have left : fromBlocks δᴴ (ε • βᴴ) (ε • γᴴ) αᴴ * fromBlocks α β γ δ = 1 := by
    rw [← hAm, ← hAi]
    exact Units.inv_mul A.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at right left
  obtain ⟨r11, r12, r21, r22⟩ := right
  obtain ⟨s11, s12, s21, s22⟩ := left
  simp only [Matrix.mul_smul, Matrix.smul_mul] at r11 r12 r21 r22 s11 s12 s21 s22
  obtain ⟨⟨χ₁, h1⟩, χ₂, h2⟩ := exists_toBlocks_eq_sub A
  obtain ⟨⟨χ₃, h3⟩, χ₄, h4⟩ := exists_toBlocks_eq_sub A⁻¹
  rw [← hα, ← hγ, ← hε] at h1
  rw [← hβ, ← hδ, ← hε] at h2
  rw [hAi, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, conjTranspose_conjTranspose,
    Matrix.mul_smul, ← hε] at h3
  rw [hAi, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂, conjTranspose_zsmul,
    conjTranspose_conjTranspose, Matrix.smul_mul, ← hε] at h4
  have αδ : α * δᴴ = 1 - ε • (β * γᴴ) := eq_sub_of_add_eq r11
  have γδ : γ * δᴴ = -(ε • (δ * γᴴ)) := eq_neg_of_add_eq_zero_left r21
  have βα : β * αᴴ = -(ε • (α * βᴴ)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact r12
  have δβ : δᴴ * β = -(ε • (βᴴ * δ)) := eq_neg_of_add_eq_zero_left s12
  have δγ : δ * γᴴ = -(ε • (γ * δᴴ)) := by
    rw [γδ, smul_neg, neg_neg, smul_smul, εε, one_smul]
  have X_simple : (A.1 * blockGL 1 1 * (upperGL 1 * lowerGL (-1) * upperGL 1) :
      GL (Fin r ⊕ Fin r) Λ) ∈ simpleGL (Fin r ⊕ Fin r) :=
    mul_mem (mul_mem A.2.2 (blockGL_mem_simpleGL (one_mem _) (one_mem _)))
      (mul_mem (mul_mem (upperGL_mem_simpleGL _) (lowerGL_mem_simpleGL _))
        (upperGL_mem_simpleGL _))
  set X : GL (Fin r ⊕ Fin r) Λ := A.1 * blockGL 1 1 * (upperGL 1 * lowerGL (-1) * upperGL 1)
    with hX
  have hXv : X.val = fromBlocks (-β) α (-δ) γ := by
    have h1' : (blockGL (1 : GL (Fin r) Λ) (1 : GL (Fin r) Λ)).val = 1 := by
      rw [val_blockGL, Units.val_one, fromBlocks_one]
    change A.1.val * (blockGL 1 1 : GL (Fin r ⊕ Fin r) Λ).val *
      (fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 * fromBlocks 1 1 0 1) = _
    rw [h1', Matrix.mul_one, hAm, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    simp
  have X'_simple : (lowerGL (-α) * upperGL δᴴ : GL (Fin r ⊕ Fin r) Λ) ∈
      simpleGL (Fin r ⊕ Fin r) :=
    mul_mem (lowerGL_mem_simpleGL _) (upperGL_mem_simpleGL _)
  set X' : GL (Fin r ⊕ Fin r) Λ := lowerGL (-α) * upperGL δᴴ with hX'
  have hX'v : X'.val = fromBlocks 1 δᴴ (-α) (ε • (β * γᴴ)) := by
    change fromBlocks 1 0 (-α) 1 * fromBlocks 1 δᴴ 0 1 = _
    rw [fromBlocks_multiply]
    simp [αδ]
  obtain ⟨T, hT, hTv⟩ := exists_TU_of_blocks (k := k) (r := r) X_simple
    (Y := fromBlocks (ε • α) 0 0 δ) (Z := fromBlocks (-(ε • γ)) δ (-α) (ε • β))
    (D := fromBlocks (ε • χ₁) (-(αᴴ * δ)) 0 (ε • χ₂)) (by
      rw [hXv, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one,
        fromBlocks_inj]
      simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_smul,
        smul_neg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [add_comm]
        exact s11
      · have h := congrArg (ε • ·) s12
        simp only [smul_add, smul_smul, εε, one_smul, smul_zero] at h
        rw [← neg_add, add_comm, h, neg_zero]
      · have h := congrArg (ε • ·) s21
        simp only [smul_add, smul_smul, εε, one_smul, smul_zero] at h
        rw [← neg_add, add_comm, h, neg_zero]
      · rw [add_comm]
        exact s22) (by
      have h1H : γᴴ * α = χ₁ᴴ - ε • χ₁ := by
        have := congrArg conjTranspose h1
        rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub,
          conjTranspose_zsmul, conjTranspose_conjTranspose] at this
      rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_conjTranspose,
        fromBlocks_smul, sub_eq_add_neg (fromBlocks _ _ _ _), fromBlocks_neg, fromBlocks_add,
        fromBlocks_inj]
      simp only [conjTranspose_neg, conjTranspose_zsmul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_zero, Matrix.neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, add_zero, zero_add, smul_neg,
        neg_neg, smul_smul, εε, one_smul, neg_zero, smul_zero, ← hε]
      refine ⟨?_, trivial, trivial, ?_⟩
      · rw [h1H]
        abel
      · rw [h2, smul_sub, smul_smul, εε, one_smul]
        abel)
  obtain ⟨T', hT', hT'v⟩ := exists_TU_of_blocks (k := k) (r := r) X'_simple
    (Y := fromBlocks (-(δᴴ * β)) 0 0 (β * αᴴ)) (Z := fromBlocks (ε • (γᴴ * β)) αᴴ (-δ) 1)
    (D := fromBlocks (ε • (βᴴ * χ₃ * β)) (-(δᴴ * β * αᴴ)) 0 (ε • χ₄)) (by
      rw [hX'v, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one,
        fromBlocks_inj]
      simp only [conjTranspose_neg, conjTranspose_one, conjTranspose_conjTranspose,
        conjTranspose_zsmul, conjTranspose_mul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, neg_neg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact s22
      · rw [add_neg_cancel]
      · have key : δ * (γᴴ * β) = γ * (βᴴ * δ) := by
          rw [← Matrix.mul_assoc, δγ, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, δβ,
            Matrix.mul_neg, Matrix.mul_smul, smul_neg, neg_neg, smul_smul, εε, one_smul]
        rw [Matrix.mul_assoc γ, key, add_neg_cancel]
      · rw [add_comm]
        exact r22) (by
      have h3' : γ * δᴴ = ε • χ₃ᴴ - χ₃ := by
        have h := congrArg conjTranspose h3
        rw [conjTranspose_zsmul, conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_sub, conjTranspose_zsmul, conjTranspose_conjTranspose] at h
        have h := congrArg (ε • ·) h
        simpa only [smul_smul, εε, one_smul, smul_sub] using h
      have h4' : β * αᴴ = ε • χ₄ - χ₄ᴴ := by
        have h := congrArg (ε • ·) h4
        simpa only [smul_smul, εε, one_smul, smul_sub] using h
      have off : α * (δᴴ * β) = -(ε • (α * (βᴴ * δ))) := by
        rw [δβ, Matrix.mul_neg, Matrix.mul_smul]
      rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_conjTranspose,
        fromBlocks_smul, sub_eq_add_neg (fromBlocks _ _ _ _), fromBlocks_neg, fromBlocks_add,
        fromBlocks_inj]
      simp only [conjTranspose_neg, conjTranspose_zsmul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_zero, conjTranspose_one, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_zero, add_zero, zero_add,
        smul_neg, neg_neg, smul_smul, εε, one_smul, neg_zero, smul_zero, Matrix.one_mul, ← hε]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h : βᴴ * γ * (δᴴ * β) = βᴴ * (γ * δᴴ) * β := by
          simp only [Matrix.mul_assoc]
        rw [h, h3']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
          smul_smul, εε, one_smul, Matrix.mul_assoc]
        abel
      · simp only [Matrix.mul_assoc]
      · simp only [off, neg_neg]
      · exact h4'.trans (by abel))
  refine ⟨T, hT, T', hT', Subtype.ext (Units.ext ?_)⟩
  have key : (T * sumSU (sigmaSU w k r) A⁻¹).1.val.submatrix (sumIndex r r) (sumIndex r r) =
      (sumSU (primeSU A) (sigmaSU w k r) * T').1.val.submatrix (sumIndex r r)
        (sumIndex r r) := by
    change (T.1.val * (sumSU (sigmaSU w k r) A⁻¹).1.val).submatrix (sumIndex r r)
        (sumIndex r r) =
      ((sumSU (primeSU A) (sigmaSU w k r)).1.val * T'.1.val).submatrix (sumIndex r r)
        (sumIndex r r)
    rw [← submatrix_mul_equiv (e₂ := sumIndex r r), ← submatrix_mul_equiv (e₂ := sumIndex r r),
      hTv, hT'v, val_sumSU, val_sumSU, hXv, hX'v, val_primeSU, hAi, ← hα, ← hβ,
      ← hγ, ← hδ]
    have hS : (sigmaSU w k r).1.val = fromBlocks 0 1 (ε • 1) 0 := rfl
    simp only [blockSum, hS, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.smul_mul, smul_neg, neg_neg, smul_smul, εε, one_smul, neg_zero, smul_zero,
      fromBlocks_inj]
    have e1 : γ * δᴴ + ε • (δ * γᴴ) = 0 := r21
    have e2 : ε • (α * βᴴ) = -(β * αᴴ) := by rw [βα, neg_neg]
    have e3 : ε • (γ * βᴴ) + δ * αᴴ = 1 := r22
    have e4 : -(α * (δᴴ * β)) + -(ε • (β * (γᴴ * β))) = -β := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc β, αδ, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul]
      abel
    have e5 : ε • (δ * γᴴ) = -(γ * δᴴ) := eq_neg_of_add_eq_zero_right e1
    have e6 : γ * (δᴴ * β) + ε • (δ * (γᴴ * β)) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc δ, ← Matrix.smul_mul, ← Matrix.add_mul, e1,
        Matrix.zero_mul]
    refine ⟨⟨trivial, trivial, trivial, e1⟩, ⟨e4.symm, e2, trivial, e3⟩,
      ⟨trivial, e5, trivial, trivial⟩, ⟨?_, trivial, trivial, trivial⟩⟩
    exact e6.symm
  have := congrArg (fun M => M.submatrix (sumIndex r r).symm (sumIndex r r).symm) key
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using this

theorem of_sumSU_primeSU_mem_RU (A : SU w k r) :
    StableSU.of w k (r + r) (sumSU A (primeSU A)) ∈ RU w k := by
  set e : Fin r ⊕ Fin r ≃ Fin (r + r) := finSumFinEquiv
  set P : GL (Fin r ⊕ Fin r) Λ := blockGL 1 (diagonalSignGL fun _ => -1) * lowerGL (-1) with hP
  have hPm : P ∈ simpleGL (Fin r ⊕ Fin r) :=
    mul_mem (blockGL_mem_simpleGL (one_mem _) (diagonalSignGL_mem_simpleGL _))
      (lowerGL_mem_simpleGL _)
  have neg_one : ((diagonalSignGL fun _ => -1 : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) =
      -1 := by
    change diagonal _ = _
    rw [← diagonal_one, diagonal_neg]
    simp
  have hPv : P.val = fromBlocks 1 0 1 (-1) := by
    change (blockGL 1 (diagonalSignGL fun _ => -1) : GL (Fin r ⊕ Fin r) Λ).val *
      fromBlocks 1 0 (-1) 1 = _
    rw [val_blockGL, neg_one, Units.val_one, fromBlocks_multiply]
    simp
  set P' := reindexGL e P
  have hP' : P' ∈ simpleGL (Fin (r + r)) := reindexGL_mem_simpleGL e hPm
  set S : SU w k (r + r) := sumSU 1 (sigmaSU w k r) with hS
  set M : SU w k (r + r) := (hyperbolicSU hP')⁻¹ * S⁻¹ with hM
  have hMRU : StableSU.of w k (r + r) M ∈ RU w k := by
    have h1 : StableSU.of w k (r + r) (hyperbolicSU hP') ∈ RU w k :=
      StableSU.of_TU_mem_RU (hyperbolicSU_mem_TU hP')
    have h2 : StableSU.of w k (r + r) S ∈ RU w k := by
      rw [hS, sumSU, map_one, one_mul]
      exact (StableSU.of_embSU_mem_RU_iff_of _ _).2 (of_sigmaSU_mem_RU r)
    rw [hM, map_mul, map_inv, map_inv]
    exact mul_mem (inv_mem h1) (inv_mem h2)
  set U : SU w k (r + r) := M⁻¹ * sumSU A (primeSU A) * M with hU
  have hUTU : U ∈ TU w k (r + r) := by
    set α := A.1.val.toBlocks₁₁ with hα
    set β := A.1.val.toBlocks₁₂ with hβ
    set γ := A.1.val.toBlocks₂₁ with hγ
    set δ := A.1.val.toBlocks₂₂ with hδ
    have hAm : A.1.val = fromBlocks α β γ δ := (fromBlocks_toBlocks _).symm
    set E : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ := fromBlocks 1 0 0 0
    set F : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ := fromBlocks 0 0 0 1
    have hSinv : (S⁻¹).1.val.submatrix (sumIndex r r) (sumIndex r r) =
        fromBlocks E (sign k • F) F E := by
      have h : (S⁻¹).1 = (sumSU 1 (sigmaSU w k r)⁻¹).1 := by
        have : S⁻¹ = sumSU 1 (sigmaSU w k r)⁻¹ := by
          rw [hS, sumSU, sumSU, map_one, one_mul, one_mul, map_inv]
        rw [this]
      rw [h, val_sumSU]
      have hi : ((sigmaSU w k r)⁻¹).1.val = fromBlocks 0 (sign k • 1) 1 0 := rfl
      have one11 : ((1 : SU w k r).1.val) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      simp only [blockSum, hi, one11, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, E, F, fromBlocks_smul, smul_zero]
    have hMv : M.1.val.submatrix (sumIndex r r) (sumIndex r r) =
        fromBlocks (P.val * E) (P.val * (sign k • F)) ((P.val)ᴴ * F) ((P.val)ᴴ * E) := by
      have hPP : P.val * P.val = 1 := by
        rw [hPv, fromBlocks_multiply, ← fromBlocks_one]
        simp
      have hH : ((hyperbolicSU (k := k) hP')⁻¹).1.val.submatrix (sumIndex r r)
          (sumIndex r r) = fromBlocks P.val 0 0 (P.val)ᴴ := by
        have hinv : ((hyperbolicSU (k := k) hP')⁻¹).1.val =
            fromBlocks (P.val.submatrix e.symm e.symm) 0 0
              ((P.val)ᴴ.submatrix e.symm e.symm) := by
          change ((hyperbolicSU (k := k) hP').1)⁻¹.val = _
          refine Units.inv_eq_of_mul_eq_one_right ?_
          change (hyperbolicGL P').val * _ = 1
          have h1 : P'.val = P.val.submatrix e.symm e.symm := val_reindexGL e P
          have h2 : (((star P')⁻¹ : GL (Fin (r + r)) Λ) :
              Matrix (Fin (r + r)) (Fin (r + r)) Λ) = (P.val)ᴴ.submatrix e.symm e.symm := by
            refine Units.inv_eq_of_mul_eq_one_right ?_
            rw [Units.coe_star, h1, star_eq_conjTranspose, conjTranspose_submatrix,
              submatrix_mul_equiv, ← conjTranspose_mul, hPP, conjTranspose_one,
              submatrix_one_equiv]
          rw [hyperbolicGL, val_blockGL, h1, h2, fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, submatrix_mul_equiv]
          rw [hPP, ← conjTranspose_mul, hPP, conjTranspose_one, submatrix_one_equiv,
            fromBlocks_one]
        rw [hinv]
        refine Matrix.ext fun a b => ?_
        rcases a with a | a <;> rcases b with b | b <;>
          simp [sumIndex, e, Equiv.sumCongr_apply]
      change (((hyperbolicSU (k := k) hP')⁻¹).1.val * (S⁻¹).1.val).submatrix (sumIndex r r)
        (sumIndex r r) = _
      rw [← submatrix_mul_equiv (e₂ := sumIndex r r), hH, hSinv, fromBlocks_multiply]
      simp
    set Am : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ := A.1.val with hAmdef
    set J : Matrix ((Fin r ⊕ Fin r) ⊕ (Fin r ⊕ Fin r)) (Fin r ⊕ Fin r) Λ :=
      Matrix.fromRows 1 0 with hJ
    have hcol : blockSum A.1.val (primeSU A).1.val *
        (fromBlocks (P.val * E) (P.val * (sign k • F)) ((P.val)ᴴ * F) ((P.val)ᴴ * E)) *
          J =
        (fromBlocks (P.val * E) (P.val * (sign k • F)) ((P.val)ᴴ * F) ((P.val)ᴴ * E)) *
          Matrix.fromRows Am 0 := by
      have hPE : P.val * E = fromBlocks 1 0 1 0 := by
        rw [hPv, fromBlocks_multiply]
        simp
      have hPF : (P.val)ᴴ * F = fromBlocks 0 1 0 (-1) := by
        rw [hPv, fromBlocks_conjTranspose, fromBlocks_multiply]
        simp
      have col (a b c d : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ)
          (x : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) :
          fromBlocks a b c d * Matrix.fromRows x 0 = Matrix.fromRows (a * x) (c * x) := by
        rw [fromBlocks_mul_fromRows]
        simp
      rw [Matrix.mul_assoc, col, col, Matrix.mul_one, Matrix.mul_one, hPE, hPF, blockSum,
        val_primeSU, ← hα, ← hβ, ← hγ, ← hδ, hAm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      rw [fromBlocks_mul_fromRows]
      simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        neg_zero]
    have hMU : M.1.val * U.1.val = (sumSU A (primeSU A)).1.val * M.1.val := by
      have h : M * U = sumSU A (primeSU A) * M := by
        rw [hU]
        group
      exact congrArg (fun V : SU w k (r + r) => V.1.val) h
    have hUcol : U.1.val.submatrix (sumIndex r r) (sumIndex r r) * J =
        Matrix.fromRows Am 0 := by
      have h := congrArg (fun X => X.submatrix (sumIndex r r) (sumIndex r r)) hMU
      simp only [← submatrix_mul_equiv (e₂ := sumIndex r r)] at h
      rw [val_sumSU, hMv] at h
      have h' := congrArg (· * J) h
      rw [hcol, Matrix.mul_assoc] at h'
      have inj (X Y : Matrix ((Fin r ⊕ Fin r) ⊕ (Fin r ⊕ Fin r)) (Fin r ⊕ Fin r) Λ)
          (h : fromBlocks (P.val * E) (P.val * (sign k • F)) ((P.val)ᴴ * F) ((P.val)ᴴ * E) * X =
            fromBlocks (P.val * E) (P.val * (sign k • F)) ((P.val)ᴴ * F) ((P.val)ᴴ * E) * Y) :
          X = Y := by
        have hinv : M⁻¹.1.val.submatrix (sumIndex r r) (sumIndex r r) *
            fromBlocks (P.val * E) (P.val * (sign k • F)) ((P.val)ᴴ * F) ((P.val)ᴴ * E) = 1 := by
          rw [← hMv, submatrix_mul_equiv]
          have h : M⁻¹.1.val * M.1.val = 1 := Units.inv_mul M.1
          rw [h, submatrix_one_equiv]
        have := congrArg (M⁻¹.1.val.submatrix (sumIndex r r) (sumIndex r r) * ·) h
        simp only [← Matrix.mul_assoc, hinv, Matrix.one_mul] at this
        exact this
      exact inj _ _ h'
    have hblocks : (U.1.val.submatrix (sumIndex r r) (sumIndex r r)).toBlocks₁₁ = Am ∧
        (U.1.val.submatrix (sumIndex r r) (sumIndex r r)).toBlocks₂₁ = 0 := by
      set V := U.1.val.submatrix (sumIndex r r) (sumIndex r r)
      have h : V * J = Matrix.fromRows V.toBlocks₁₁ V.toBlocks₂₁ := by
        conv_lhs => rw [← fromBlocks_toBlocks V, fromBlocks_mul_fromRows]
        simp
      rw [h] at hUcol
      exact Matrix.fromRows_inj.eq_iff.1 hUcol |> fun h => ⟨h.1, h.2⟩
    have h11 : (blockMatrix U.1).toBlocks₁₁ = Am.submatrix e.symm e.symm := by
      rw [← hblocks.1]
      refine Matrix.ext fun a b => ?_
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      simp [toBlocks₁₁, sumIndex, e]
    have h21 : (blockMatrix U.1).toBlocks₂₁ = 0 := by
      refine Matrix.ext fun a b => ?_
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      have := congrFun (congrFun hblocks.2 a) b
      simpa [toBlocks₂₁, sumIndex, e] using this
    refine ⟨h21, reindexGL e A.1, reindexGL_mem_simpleGL e A.2.2, ?_⟩
    rw [h11, val_reindexGL]
  have h : sumSU A (primeSU A) = M * U * M⁻¹ := by
    rw [hU]
    group
  rw [h, map_mul, map_mul, map_inv]
  exact mul_mem (mul_mem hMRU (StableSU.of_TU_mem_RU hUTU)) (inv_mem hMRU)

theorem sumSU_mul_sumSU {s : ℕ} (U U' : SU w k r) (V V' : SU w k s) :
    sumSU (U * U') (V * V') = sumSU U V * sumSU U' V' := by
  have h := embSU_commute _ _ (disjoint_leftPlanes_rightPlanes r s) U' V
  simp only [sumSU, map_mul, mul_assoc]
  rw [← mul_assoc (embSU w k (leftPlanes r s) U'), h.eq, mul_assoc]

theorem of_sumSU_inv_mem_RU (A : SU w k r) :
    StableSU.of w k (r + r) (sumSU A A⁻¹) ∈ RU w k := by
  set q : Fin (r + r) ↪ Fin (r + (r + r)) := rightPlanes r (r + r)
  set p₀ : Fin r ↪ Fin (r + (r + r)) := leftPlanes r (r + r)
  set p₁ := (leftPlanes r r).trans q with hp₁
  set p₂ := (rightPlanes r r).trans q with hp₂
  set O := StableSU.of w k (r + (r + r))
  set a₀ := O (embSU w k p₀ A)
  set φ : SU w k (r + r) →* StableSU w k := O.comp (embSU w k q)
  have φsum (U V : SU w k r) :
      φ (sumSU U V) = O (embSU w k p₁ U) * O (embSU w k p₂ V) := by
    change O (embSU w k q (sumSU U V)) = _
    rw [sumSU, map_mul, map_mul, embSU_trans, embSU_trans]
  have d₀q : Disjoint (Set.range p₀) (Set.range q) :=
    disjoint_leftPlanes_rightPlanes r (r + r)
  have d₁₂ : Disjoint (Set.range p₁) (Set.range p₂) := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    exact Set.disjoint_left.1 (disjoint_leftPlanes_rightPlanes r r) ⟨a, rfl⟩
      ⟨b, q.injective hb⟩
  have comm₀ (X : SU w k (r + r)) : Commute a₀ (φ X) :=
    (embSU_commute p₀ q d₀q A X).map O
  have comm₁₂ (U V : SU w k r) : Commute (O (embSU w k p₁ U)) (O (embSU w k p₂ V)) :=
    (embSU_commute p₁ p₂ d₁₂ U V).map O
  have mem (p : Fin r ↪ Fin (r + (r + r))) (U : SU w k r) :
      O (embSU w k p U) ∈ RU w k ↔ StableSU.of w k r U ∈ RU w k :=
    StableSU.of_embSU_mem_RU_iff_of p U
  have φmem {X : SU w k (r + r)} (hX : X ∈ TU w k (r + r)) : φ X ∈ RU w k :=
    (StableSU.of_embSU_mem_RU_iff_of q X).2 (StableSU.of_TU_mem_RU hX)
  obtain ⟨T, hT, T', hT', h⟩ := exists_TU_mul_sumSU_eq A
  have h := congrArg φ h
  rw [map_mul, map_mul, φsum, φsum] at h
  have hx : a₀ * O (embSU w k p₁ (primeSU A)) ∈ RU w k := by
    set g : Fin (r + r) ↪ Fin (r + (r + r)) :=
      finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim p₀ p₁, p₀.injective.sumElim p₁.injective
        fun a b hab => Set.disjoint_left.1 d₀q ⟨a, rfl⟩ ⟨leftPlanes r r b, hab.symm⟩⟩ with hg
    have e₀ : (leftPlanes r r).trans g = p₀ := by
      refine Function.Embedding.ext fun a => ?_
      change Sum.elim p₀ p₁ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a))) = p₀ a
      rw [Equiv.symm_apply_apply, Sum.elim_inl]
    have e₁ : (rightPlanes r r).trans g = p₁ := by
      refine Function.Embedding.ext fun a => ?_
      change Sum.elim p₀ p₁ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr a))) = p₁ a
      rw [Equiv.symm_apply_apply, Sum.elim_inr]
    have : a₀ * O (embSU w k p₁ (primeSU A)) = O (embSU w k g (sumSU A (primeSU A))) := by
      rw [sumSU, map_mul, map_mul, embSU_trans, embSU_trans, e₀, e₁]
    rw [this]
    exact (StableSU.of_embSU_mem_RU_iff_of g _).2 (of_sumSU_primeSU_mem_RU A)
  have hSig (p : Fin r ↪ Fin (r + (r + r))) : O (embSU w k p (sigmaSU w k r)) ∈ RU w k :=
    (mem p _).2 (of_sigmaSU_mem_RU r)
  have hy : a₀ * O (embSU w k p₂ A⁻¹) ∈ RU w k := by
    have h1 : a₀ * O (embSU w k p₁ (primeSU A)) * O (embSU w k p₂ (sigmaSU w k r)) * φ T' =
        φ T * (a₀ * O (embSU w k p₂ A⁻¹)) * O (embSU w k p₁ (sigmaSU w k r)) := by
      calc a₀ * O (embSU w k p₁ (primeSU A)) * O (embSU w k p₂ (sigmaSU w k r)) * φ T'
          = a₀ * (O (embSU w k p₁ (primeSU A)) * O (embSU w k p₂ (sigmaSU w k r)) * φ T') := by
            simp only [mul_assoc]
        _ = a₀ * φ T * (O (embSU w k p₁ (sigmaSU w k r)) * O (embSU w k p₂ A⁻¹)) := by
            rw [← h, mul_assoc]
        _ = φ T * (a₀ * O (embSU w k p₂ A⁻¹)) * O (embSU w k p₁ (sigmaSU w k r)) := by
            rw [(comm₀ T).eq, (comm₁₂ _ _).eq]
            simp only [mul_assoc]
    have h2 : φ T * (a₀ * O (embSU w k p₂ A⁻¹)) * O (embSU w k p₁ (sigmaSU w k r)) ∈
        RU w k :=
      h1 ▸ mul_mem (mul_mem hx (hSig p₂)) (φmem hT')
    rwa [(RU w k).mul_mem_cancel_right (hSig p₁), (RU w k).mul_mem_cancel_left (φmem hT)] at h2
  set g : Fin (r + r) ↪ Fin (r + (r + r)) :=
    finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim p₀ p₂, p₀.injective.sumElim p₂.injective
      fun a b hab => Set.disjoint_left.1 d₀q ⟨a, rfl⟩ ⟨rightPlanes r r b, hab.symm⟩⟩ with hg
  have e₀ : (leftPlanes r r).trans g = p₀ := by
    refine Function.Embedding.ext fun a => ?_
    change Sum.elim p₀ p₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a))) = p₀ a
    rw [Equiv.symm_apply_apply, Sum.elim_inl]
  have e₂ : (rightPlanes r r).trans g = p₂ := by
    refine Function.Embedding.ext fun a => ?_
    change Sum.elim p₀ p₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr a))) = p₂ a
    rw [Equiv.symm_apply_apply, Sum.elim_inr]
  have : a₀ * O (embSU w k p₂ A⁻¹) = O (embSU w k g (sumSU A A⁻¹)) := by
    rw [sumSU, map_mul, map_mul, embSU_trans, embSU_trans, e₀, e₂]
  rw [this] at hy
  exact (StableSU.of_embSU_mem_RU_iff_of g _).1 hy

theorem of_commutator_mem_RU (A B : SU w k r) :
    StableSU.of w k r (A⁻¹ * B⁻¹ * A * B) ∈ RU w k := by
  have h : sumSU (A⁻¹ * B⁻¹ * A * B) (1 : SU w k r) =
      sumSU (B * A)⁻¹ ((B * A)⁻¹)⁻¹ * sumSU A A⁻¹ * sumSU B B⁻¹ := by
    rw [← sumSU_mul_sumSU, ← sumSU_mul_sumSU]
    congr 1; group
  have hm : StableSU.of w k (r + r) (sumSU (A⁻¹ * B⁻¹ * A * B) 1) ∈ RU w k := by
    rw [h, map_mul, map_mul]
    exact mul_mem (mul_mem (of_sumSU_inv_mem_RU _) (of_sumSU_inv_mem_RU _))
      (of_sumSU_inv_mem_RU _)
  rw [sumSU, map_one, mul_one] at hm
  exact (StableSU.of_embSU_mem_RU_iff_of _ _).1 hm

theorem commutator_le_RU (w : π →* ℤˣ) (k : ℕ) : commutator (StableSU w k) ≤ RU w k := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  obtain ⟨r, X, Y, rfl, rfl⟩ := StableSU.exists_of₂ x y
  have h := of_commutator_mem_RU X⁻¹ Y⁻¹
  rw [inv_inv, inv_inv, map_mul, map_mul, map_mul, map_inv, map_inv] at h
  rw [commutatorElement_def]
  exact h

instance RU_normal (w : π →* ℤˣ) (k : ℕ) : (RU w k).Normal where
  conj_mem x hx g := by
    have h : ⁅g, x⁆ ∈ RU w k :=
      commutator_le_RU w k (Subgroup.commutator_mem_commutator trivial trivial)
    have e : g * x * g⁻¹ = ⁅g, x⁆ * x := by
      rw [commutatorElement_def]
      group
    exact e ▸ mul_mem h hx

instance (w : π →* ℤˣ) (k : ℕ) : CommGroup (StableSU w k ⧸ RU w k) where
  mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2
    (commutator_le_RU w k)).is_comm.comm

instance (w : π →* ℤˣ) (k : ℕ) : AddCommGroup (OddLGroup w k) :=
  inferInstanceAs (AddCommGroup (Additive (StableSU w k ⧸ RU w k)))

def OddLGroup.mk {r : ℕ} (A : SU w k r) : OddLGroup w k :=
  Additive.ofMul (QuotientGroup.mk (StableSU.of w k r A))

end Novikov.Wall
