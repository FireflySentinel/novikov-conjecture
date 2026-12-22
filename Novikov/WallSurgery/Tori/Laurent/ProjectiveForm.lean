module

public import Novikov.WallSurgery.Tori.Laurent.Coefficients
public import Novikov.WallSurgery.Odd.Algebra

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k : ℕ}

section Quadratic

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "A" => LaurentCoeff n

def QEquiv (k : ℕ) (a b : Matrix I I A) : Prop :=
  ∃ χ : Matrix I I A, a = b + (χ - sign k • χᴴ)

def symm (k : ℕ) (a : Matrix I I A) : Matrix I I A := a + sign k • aᴴ

omit [Fintype I] [DecidableEq I] in
theorem QEquiv.refl (a : Matrix I I A) : QEquiv k a a :=
  ⟨0, by rw [conjTranspose_zero, smul_zero, sub_zero, add_zero]⟩

omit [Fintype I] [DecidableEq I] in
theorem QEquiv.of_eq {a b : Matrix I I A} (h : a = b) : QEquiv k a b := h ▸ QEquiv.refl a

omit [Fintype I] [DecidableEq I] in
theorem QEquiv.symm' {a b : Matrix I I A} (h : QEquiv k a b) : QEquiv k b a := by
  obtain ⟨χ, rfl⟩ := h
  refine ⟨-χ, ?_⟩
  rw [conjTranspose_neg, smul_neg]
  abel

omit [Fintype I] [DecidableEq I] in
theorem QEquiv.trans {a b c : Matrix I I A} (h : QEquiv k a b) (h' : QEquiv k b c) :
    QEquiv k a c := by
  obtain ⟨χ, rfl⟩ := h
  obtain ⟨χ', rfl⟩ := h'
  refine ⟨χ + χ', ?_⟩
  rw [conjTranspose_add, smul_add]
  abel

omit [Fintype I] [DecidableEq I] in
theorem QEquiv.add {a b c d : Matrix I I A} (h : QEquiv k a b) (h' : QEquiv k c d) :
    QEquiv k (a + c) (b + d) := by
  obtain ⟨χ, rfl⟩ := h
  obtain ⟨χ', rfl⟩ := h'
  refine ⟨χ + χ', ?_⟩
  rw [conjTranspose_add, smul_add]
  abel

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem QEquiv.conj {a b : Matrix I I A} (h : QEquiv k a b) (X : Matrix I J A) :
    QEquiv k (Xᴴ * a * X) (Xᴴ * b * X) := by
  obtain ⟨χ, rfl⟩ := h
  refine ⟨Xᴴ * χ * X, ?_⟩
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem QEquiv.fromBlocks {a b : Matrix I I A} {c d : Matrix J J A} (h : QEquiv k a b)
    (h' : QEquiv k c d) :
    QEquiv k (Matrix.fromBlocks a 0 0 c) (Matrix.fromBlocks b 0 0 d) := by
  obtain ⟨χ, rfl⟩ := h
  obtain ⟨χ', rfl⟩ := h'
  refine ⟨Matrix.fromBlocks χ 0 0 χ', ?_⟩
  rw [fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg (Matrix.fromBlocks _ _ _ _),
    fromBlocks_neg, fromBlocks_add, fromBlocks_add]
  simp only [conjTranspose_zero, smul_zero, neg_zero, add_zero, ← sub_eq_add_neg]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem qEquiv_fromBlocks_offDiagonal (a : Matrix I I A) (b : Matrix I J A) (c : Matrix J I A)
    (d : Matrix J J A) :
    QEquiv k (Matrix.fromBlocks a b c d) (Matrix.fromBlocks a (b + sign k • cᴴ) 0 d) := by
  refine ⟨Matrix.fromBlocks 0 0 c 0, ?_⟩
  rw [fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg (Matrix.fromBlocks _ _ _ _),
    fromBlocks_neg, fromBlocks_add, fromBlocks_add]
  simp only [conjTranspose_zero, smul_zero, neg_zero, add_zero, zero_add]
  rw [add_neg_cancel_right]

omit [Fintype I] [DecidableEq I] in
theorem qEquiv_conjTranspose (a : Matrix I I A) : QEquiv k a (sign k • aᴴ) := by
  refine ⟨a, ?_⟩
  abel

omit [Fintype I] [DecidableEq I] in
theorem QEquiv.symm_eq {a b : Matrix I I A} (h : QEquiv k a b) : symm k a = symm k b := by
  obtain ⟨χ, rfl⟩ := h
  rw [symm, symm, conjTranspose_add, conjTranspose_sub, conjTranspose_zsmul,
    conjTranspose_conjTranspose, smul_add, smul_sub, smul_smul, QuadraticQuotient.sign_mul_sign,
    one_smul]
  abel

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem symm_conj (a : Matrix I I A) (X : Matrix I J A) :
    symm k (Xᴴ * a * X) = Xᴴ * symm k a * X := by
  simp only [symm, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem symm_fromBlocks (a : Matrix I I A) (b : Matrix J J A) :
    symm k (Matrix.fromBlocks a 0 0 b) = Matrix.fromBlocks (symm k a) 0 0 (symm k b) := by
  simp only [symm, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_smul, smul_zero,
    fromBlocks_add, add_zero]

omit [Fintype I] [DecidableEq I] in
theorem conjTranspose_symm (a : Matrix I I A) : (symm k a)ᴴ = sign k • symm k a := by
  simp only [symm, conjTranspose_add, conjTranspose_zsmul, conjTranspose_conjTranspose, smul_add,
    smul_smul, QuadraticQuotient.sign_mul_sign, one_smul]
  abel

omit [DecidableEq I] in
theorem ofMatrix_eq_of_qEquiv {a b : Matrix I I A} (h : QEquiv k a b) :
    HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k a = HermitianForm.ofMatrix k b := by
  classical
  obtain ⟨χ, rfl⟩ := h
  exact HermitianForm.ofMatrix_add_sub_conjTranspose b χ

theorem isIsometric_of_matrix {a : Matrix I I A} {b : Matrix J J A} (X : Matrix J I A)
    (Y : Matrix I J A) (hXY : X * Y = 1) (hYX : Y * X = 1) (h : QEquiv k (Xᴴ * b * X) a) :
    (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k a).IsIsometric
      (HermitianForm.ofMatrix k b) := by
  have hcard : Fintype.card I = Fintype.card J := by
    have e : (I → A) ≃ₗ[A] (J → A) :=
      LinearEquiv.ofLinearMap (toLin' X) (toLin' Y)
        (by rw [← toLin'_mul, hXY, toLin'_one]) (by rw [← toLin'_mul, hYX, toLin'_one])
    have := e.finrank_eq
    rwa [Module.finrank_pi, Module.finrank_pi] at this
  set e : I ≃ J := Fintype.equivOfCardEq hcard
  set P : GL J A := ⟨X.submatrix id e.symm, Y.submatrix e.symm id,
    by rw [submatrix_mul_equiv, hXY, submatrix_id_id],
    mul_eq_one_comm.1 (by rw [submatrix_mul_equiv, hXY, submatrix_id_id])⟩ with hP
  have hPx (x : I → A) : (P : Matrix J J A) *ᵥ (x ∘ e.symm) = X *ᵥ x := by
    change X.submatrix id e.symm *ᵥ (x ∘ e.symm) = _
    rw [submatrix_mulVec_equiv, Equiv.symm_symm]
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have hf := ofMatrix_eq_of_qEquiv h
  refine ⟨e, P, ?_, fun x y => ?_, fun x => ?_⟩
  · rw [Odd.simpleGL_eq_top]
    exact Subgroup.mem_top _
  · rw [hPx, hPx, HermitianForm.ofMatrix_pairing_mulVec, hf]
  · rw [hPx, HermitianForm.ofMatrix_selfInt_mulVec, hf]

theorem exists_matrix_of_isIsometric {a : Matrix I I A} {b : Matrix J J A}
    (h : (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k a).IsIsometric
      (HermitianForm.ofMatrix k b)) :
    ∃ (X : Matrix J I A) (Y : Matrix I J A), X * Y = 1 ∧ Y * X = 1 ∧
      QEquiv k (Xᴴ * b * X) a := by
  obtain ⟨e, P, -, hp, hs⟩ := h
  have hPx (x : I → A) : (P : Matrix J J A) *ᵥ (x ∘ e.symm) =
      (P : Matrix J J A).submatrix id e *ᵥ x := by
    rw [submatrix_mulVec_equiv]
    rfl
  refine ⟨(P : Matrix J J A).submatrix id e, (↑P⁻¹ : Matrix J J A).submatrix e id, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, Units.mul_inv, submatrix_id_id]
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Units.inv_mul, submatrix_one_equiv]
  have key : HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
      (((P : Matrix J J A).submatrix id e)ᴴ * b * (P : Matrix J J A).submatrix id e) =
        HermitianForm.ofMatrix k a := by
    refine HermitianForm.ext' (fun x y => ?_) fun x => ?_
    · rw [← HermitianForm.ofMatrix_pairing_mulVec, ← hPx, ← hPx]
      exact hp x y
    · rw [← HermitianForm.ofMatrix_selfInt_mulVec, ← hPx]
      exact hs x
  exact HermitianForm.ofMatrix_eq_ofMatrix_iff.1 key

end Quadratic

section Frames

variable {I J S T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
  [DecidableEq S] [Fintype T] [DecidableEq T]

local notation "A" => LaurentCoeff n

structure IdempotentFrame (e : Matrix I I A) (S : Type) [Fintype S] [DecidableEq S] where
  t : ℕ
  U : Matrix (I ⊕ S) (Fin t) A
  V : Matrix (Fin t) (I ⊕ S) A
  VU : V * U = 1
  UV : U * V = Matrix.fromBlocks e 0 0 1

theorem stablyFreeProjectives_laurentCoeff (n : ℕ) : StablyFreeProjectives (LaurentCoeff n) :=
  StablyFreeProjectives.of_ringEquiv
    (RingEquiv.refl (MonoidAlgebra ℤ (FreeAbelian n)) :
      MonoidAlgebra ℤ (FreeAbelian n) ≃+* LaurentCoeff n)
    (WhiteheadGroup.stablyFreeProjectives_freeAbelian n)

theorem exists_idempotentFrame {e : Matrix I I A} (he : e * e = e) :
    ∃ s₀ : ℕ, ∀ (S : Type) [Fintype S] [DecidableEq S], s₀ ≤ Fintype.card S →
      Nonempty (IdempotentFrame e S) := by
  set P := LinearMap.range (toLin' e) with hP
  have hfix (x : P) : e *ᵥ (x : I → A) = x := by
    obtain ⟨y, hy⟩ := x.2
    rw [← hy, toLin'_apply, mulVec_mulVec, he]
  let r : (I → A) →ₗ[A] P := (toLin' e).rangeRestrict
  have hr : r ∘ₗ P.subtype = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (hfix x)
  have : Module.Projective A P := Module.Projective.of_split P.subtype r hr
  have : Module.Finite A P := Module.Finite.range _
  have := stablyFreeProjectives_laurentCoeff n P
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod A P
  set a := Module.finrank A N
  refine ⟨a, fun S _ _ hS => ?_⟩
  obtain ⟨b⟩ : Nonempty (N ≃ₗ[A] (Fin a → A)) :=
    ⟨(Module.finBasis A N).equivFun⟩
  have eS : (S → A) ≃ₗ[A] (Fin a → A) × (Fin (Fintype.card S - a) → A) :=
    (LinearEquiv.funCongrLeft A A
      ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hS))).trans
        (Fintype.equivFin S).symm)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ A A)
  have E : (P × (S → A)) ≃ₗ[A] (P × N) × (Fin (Fintype.card S - a) → A) :=
    ((LinearEquiv.refl A P).prodCongr
      (eS.trans (b.symm.prodCongr (LinearEquiv.refl A _)))).trans
      (LinearEquiv.prodAssoc A P N _).symm
  have : Module.Free A (P × (S → A)) := Module.Free.of_equiv E.symm
  have : Module.Finite A (P × (S → A)) := inferInstance
  set t := Module.finrank A (P × (S → A))
  let f : (Fin t → A) ≃ₗ[A] P × (S → A) :=
    (Module.finBasis A (P × (S → A))).equivFun.symm
  let out : P × (S → A) →ₗ[A] (I ⊕ S → A) :=
    (LinearEquiv.sumArrowLequivProdArrow I S A A).symm.toLinearMap ∘ₗ
      P.subtype.prodMap LinearMap.id
  let into : (I ⊕ S → A) →ₗ[A] P × (S → A) :=
    r.prodMap LinearMap.id ∘ₗ (LinearEquiv.sumArrowLequivProdArrow I S A A).toLinearMap
  have h1 : (f.symm.toLinearMap ∘ₗ into) ∘ₗ (out ∘ₗ f.toLinearMap) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have h : into (out (f v)) = f v :=
      Prod.ext (Subtype.ext (hfix (f v).1)) rfl
    change f.symm (into (out (f v))) = v
    rw [h, f.symm_apply_apply]
  have h2 : (out ∘ₗ f.toLinearMap) ∘ₗ (f.symm.toLinearMap ∘ₗ into) =
      toLin' (Matrix.fromBlocks e 0 0 (1 : Matrix S S A)) := by
    refine LinearMap.ext fun v => ?_
    change out (f (f.symm (into v))) = _
    rw [f.apply_symm_apply, toLin'_apply, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero,
      zero_add, one_mulVec]
    rfl
  refine ⟨⟨t, LinearMap.toMatrix' (out ∘ₗ f.toLinearMap),
    LinearMap.toMatrix' (f.symm.toLinearMap ∘ₗ into), ?_, ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, h1, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, h2, LinearMap.toMatrix'_toLin']

omit [DecidableEq I] in
theorem IdempotentFrame.fix {e : Matrix I I A} (F : IdempotentFrame e S) :
    Matrix.fromBlocks e 0 0 (1 : Matrix S S A) * F.U = F.U := by
  rw [← F.UV, Matrix.mul_assoc, F.VU, Matrix.mul_one]

def hyp (n s : ℕ) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) (LaurentCoeff n) :=
  Matrix.fromBlocks 0 1 0 0

theorem symm_hyp (s : ℕ) : symm k (hyp n s) = Matrix.fromBlocks 0 1 (sign k • 1) 0 := by
  rw [symm, hyp, fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
  simp

theorem symm_hyp_mul_inverse (s : ℕ) :
    symm k (hyp n s) * Matrix.fromBlocks 0 (sign k • 1) 1 0 = 1 := by
  rw [symm_hyp, fromBlocks_multiply, ← fromBlocks_one]
  simp [← Int.cast_mul, QuadraticQuotient.sign_mul_sign]

def frameMatrix {s : ℕ} {e : Matrix I I A} (ψ : Matrix I I A) (F : IdempotentFrame e (Fin s ⊕ Fin s)) :
    Matrix (Fin F.t) (Fin F.t) A :=
  F.Uᴴ * Matrix.fromBlocks ψ 0 0 (hyp n s) * F.U

def IsNonsingularProjective (k : ℕ) (ψ e : Matrix I I A) : Prop :=
  ∃ θ : Matrix I I A, e * θ = θ ∧ θ * eᴴ = θ ∧ θ * (eᴴ * symm k ψ * e) = e ∧
    eᴴ * symm k ψ * e * θ = eᴴ

omit [DecidableEq I] in
theorem frameMatrix_isNonsingular {s : ℕ} {ψ e : Matrix I I A} (h : IsNonsingularProjective k ψ e)
    (F : IdempotentFrame e (Fin s ⊕ Fin s)) :
    (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
      (frameMatrix ψ F)).IsNonsingular := by
  obtain ⟨θ, h1, -, -, h4⟩ := h
  set M := symm k ψ with hM
  set H : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) A := symm k (hyp n s) with hH
  set H' : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) A := Matrix.fromBlocks 0 (sign k • 1) 1 0
  have hfix := F.fix
  have hfix' : F.Uᴴ * Matrix.fromBlocks eᴴ 0 0 1 = F.Uᴴ := by
    have := congrArg conjTranspose hfix
    rwa [conjTranspose_mul, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      conjTranspose_one] at this
  have hgram : symm k (frameMatrix ψ F) =
      F.Uᴴ * Matrix.fromBlocks (eᴴ * M * e) 0 0 H * F.U := by
    have e1 : Matrix.fromBlocks (eᴴ * M * e) 0 0 H =
        Matrix.fromBlocks eᴴ 0 0 1 * Matrix.fromBlocks M 0 0 H * Matrix.fromBlocks e 0 0 1 := by
      simp [fromBlocks_multiply]
    rw [frameMatrix, symm_conj, symm_fromBlocks, ← hM, ← hH, e1]
    conv_rhs => rw [← Matrix.mul_assoc F.Uᴴ, ← Matrix.mul_assoc F.Uᴴ, hfix',
      Matrix.mul_assoc, Matrix.mul_assoc, hfix, ← Matrix.mul_assoc]
  have hinv : symm k (frameMatrix ψ F) * (F.V * Matrix.fromBlocks θ 0 0 H' * F.Vᴴ) = 1 := by
    have e1 : Matrix.fromBlocks (eᴴ * M * e) 0 0 H * Matrix.fromBlocks e 0 0 1 *
        Matrix.fromBlocks θ 0 0 H' = Matrix.fromBlocks eᴴ 0 0 1 := by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one]
      rw [Matrix.mul_assoc _ e θ, h1, h4, hH, symm_hyp_mul_inverse]
    calc symm k (frameMatrix ψ F) * (F.V * Matrix.fromBlocks θ 0 0 H' * F.Vᴴ)
        = F.Uᴴ * (Matrix.fromBlocks (eᴴ * M * e) 0 0 H * (F.U * F.V) *
            Matrix.fromBlocks θ 0 0 H') * F.Vᴴ := by
          rw [hgram]
          simp only [Matrix.mul_assoc]
      _ = (F.V * F.U * (F.V * F.U))ᴴ := by
          have e2 : Matrix.fromBlocks eᴴ 0 0 (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) A) =
              (F.U * F.V)ᴴ := by
            rw [F.UV, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
              conjTranspose_one]
          rw [F.UV, e1, e2]
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [F.VU, Matrix.one_mul, conjTranspose_one]
  refine ⟨⟨_, _, hinv, mul_eq_one_comm.1 hinv⟩, ?_, ?_⟩
  · rw [Odd.simpleGL_eq_top]
    exact Subgroup.mem_top _
  · rw [HermitianForm.gram_ofMatrix]
    rfl

def projClass (k : ℕ) (ψ e : Matrix I I A) :
    EvenLGroup (1 : FreeAbelian n →* ℤˣ) k := by
  classical
  exact if h : ∃ x : (s : ℕ) × IdempotentFrame e (Fin s ⊕ Fin s),
      (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
        (frameMatrix ψ x.2)).IsNonsingular then
    EvenLGroup.mk ⟨_, _, h.choose_spec⟩
  else 0

theorem isNonsingular_ofMatrix_of_mul_eq_one {Φ Ψ : Matrix I I A} (h : symm k Φ * Ψ = 1) :
    (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k Φ).IsNonsingular := by
  refine ⟨⟨_, _, h, mul_eq_one_comm.1 h⟩, ?_, ?_⟩
  · rw [Odd.simpleGL_eq_top]
    exact Subgroup.mem_top _
  · rw [HermitianForm.gram_ofMatrix]
    rfl

theorem exists_inverse_of_isNonsingular {Φ : Matrix I I A}
    (h : (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k Φ).IsNonsingular) :
    ∃ Ψ, symm k Φ * Ψ = 1 ∧ Ψ * symm k Φ = 1 := by
  obtain ⟨P, -, hP⟩ := h
  rw [HermitianForm.gram_ofMatrix] at hP
  have hP' : (P : Matrix I I A) = symm k Φ := hP
  exact ⟨(↑P⁻¹ : Matrix I I A), by rw [← hP', Units.mul_inv], by rw [← hP', Units.inv_mul]⟩

theorem isStablyIsometric_of_matrix
    (a b : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k)
    {Φ : Matrix (Fin a.rank) (Fin a.rank) A} {Ψ : Matrix (Fin b.rank) (Fin b.rank) A}
    (ha : a.form = HermitianForm.ofMatrix k Φ) (hb : b.form = HermitianForm.ofMatrix k Ψ)
    (r s : ℕ) (X : Matrix (Fin b.rank ⊕ (Fin s ⊕ Fin s)) (Fin a.rank ⊕ (Fin r ⊕ Fin r)) A)
    (Y : Matrix (Fin a.rank ⊕ (Fin r ⊕ Fin r)) (Fin b.rank ⊕ (Fin s ⊕ Fin s)) A)
    (hXY : X * Y = 1) (hYX : Y * X = 1)
    (h : QEquiv k (Xᴴ * Matrix.fromBlocks Ψ 0 0 (hyp n s) * X)
      (Matrix.fromBlocks Φ 0 0 (hyp n r))) :
    IsStablyIsometric a b := by
  refine ⟨r, s, ?_⟩
  rw [ha, hb, HermitianForm.hyperbolic, HermitianForm.hyperbolic, HermitianForm.ofMatrix_sum,
    HermitianForm.ofMatrix_sum]
  exact isIsometric_of_matrix X Y hXY hYX h

omit [DecidableEq I] [DecidableEq J] in
theorem isStablyIsometric_frames {ψ e : Matrix I I A} {ψ' e' : Matrix J J A}
    (F : Matrix J I A) (G : Matrix I J A) (hGF : G * F = e) (hFG : F * G = e') (hF : F * e = F)
    (hG : G * e' = G) (h : QEquiv k (Fᴴ * ψ' * F) (eᴴ * ψ * e)) {s s' : ℕ} (X : IdempotentFrame e (Fin s ⊕ Fin s))
    (Y : IdempotentFrame e' (Fin s' ⊕ Fin s'))
    (an : (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
      (frameMatrix ψ X)).IsNonsingular)
    (bn : (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
      (frameMatrix ψ' Y)).IsNonsingular) :
    IsStablyIsometric ⟨X.t, _, an⟩ ⟨Y.t, _, bn⟩ := by
  set U1 := X.U.toRows₁ with hU1
  set U2 := X.U.toRows₂ with hU2
  set V1 := X.V.toCols₁ with hV1
  set V2 := X.V.toCols₂ with hV2
  set U1' := Y.U.toRows₁ with hU1'
  set U2' := Y.U.toRows₂ with hU2'
  set V1' := Y.V.toCols₁ with hV1'
  set V2' := Y.V.toCols₂ with hV2'
  have eU : X.U = fromRows U1 U2 := (fromRows_toRows _).symm
  have eV : X.V = fromCols V1 V2 := (fromCols_toCols _).symm
  have eU' : Y.U = fromRows U1' U2' := (fromRows_toRows _).symm
  have eV' : Y.V = fromCols V1' V2' := (fromCols_toCols _).symm
  have VU : V1 * U1 + V2 * U2 = 1 := by
    rw [← fromCols_mul_fromRows, ← eU, ← eV, X.VU]
  have VU' : V1' * U1' + V2' * U2' = 1 := by
    rw [← fromCols_mul_fromRows, ← eU', ← eV', Y.VU]
  have UV := X.UV
  have UV' := Y.UV
  rw [eU, eV, fromRows_mul_fromCols, fromBlocks_inj] at UV
  rw [eU', eV', fromRows_mul_fromCols, fromBlocks_inj] at UV'
  obtain ⟨u11, u12, u21, u22⟩ := UV
  obtain ⟨v11, v12, v21, v22⟩ := UV'
  have hF' : e' * F = F := by
    rw [← hFG, Matrix.mul_assoc, hGF, hF]
  have eU1 : e * U1 = U1 := by
    have := congrArg toRows₁ X.fix
    rw [eU, fromBlocks_mul_fromRows, toRows₁_fromRows, toRows₁_fromRows, Matrix.zero_mul,
      add_zero] at this
    exact this
  set Z : Matrix (Fin Y.t ⊕ (Fin s ⊕ Fin s)) (Fin X.t ⊕ (Fin s' ⊕ Fin s')) A :=
    fromBlocks (V1' * F * U1) V2' U2 0 with hZ
  set W : Matrix (Fin X.t ⊕ (Fin s' ⊕ Fin s')) (Fin Y.t ⊕ (Fin s ⊕ Fin s)) A :=
    fromBlocks (V1 * G * U1') V2 U2' 0 with hW
  have hWZ : W * Z = 1 := by
    rw [hW, hZ, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : V1 * G * U1' * (V1' * F * U1) = V1 * U1 := by
        calc V1 * G * U1' * (V1' * F * U1) = V1 * (G * (U1' * V1') * F) * U1 := by
              simp only [Matrix.mul_assoc]
          _ = V1 * U1 := by
              rw [v11, hG, hGF, Matrix.mul_assoc, eU1]
      rw [h1, VU]
    · rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc (V1 * G), v12, Matrix.mul_zero]
    · rw [Matrix.zero_mul, add_zero, Matrix.mul_assoc V1', ← Matrix.mul_assoc U2', v21, Matrix.zero_mul]
    · rw [Matrix.mul_zero, add_zero, v22]
  have hZW : Z * W = 1 := by
    rw [hW, hZ, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : V1' * F * U1 * (V1 * G * U1') = V1' * U1' := by
        have e'U : e' * U1' = U1' := by
          have := congrArg toRows₁ Y.fix
          rw [eU', fromBlocks_mul_fromRows, toRows₁_fromRows, toRows₁_fromRows, Matrix.zero_mul,
            add_zero] at this
          exact this
        calc V1' * F * U1 * (V1 * G * U1') = V1' * (F * (U1 * V1) * G) * U1' := by
              simp only [Matrix.mul_assoc]
          _ = V1' * U1' := by
              rw [u11, hF, hFG, Matrix.mul_assoc, e'U]
      rw [h1, VU']
    · rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc (V1' * F), u12, Matrix.mul_zero]
    · rw [Matrix.zero_mul, add_zero, Matrix.mul_assoc V1, ← Matrix.mul_assoc U2, u21, Matrix.zero_mul]
    · rw [Matrix.mul_zero, add_zero, u22]
  refine isStablyIsometric_of_matrix (k := k) ⟨X.t, _, an⟩ ⟨Y.t, _, bn⟩ rfl rfl s' s Z W
    hZW hWZ ?_
  set Ψ' := Matrix.fromBlocks ψ' 0 0 (hyp n s') with hΨ'
  have hUW : Y.U * (V1' * F * U1) = fromRows (F * U1) 0 := by
    rw [eU', fromRows_mul, show U1' * (V1' * F * U1) = F * U1 by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, v11, hF'],
      show U2' * (V1' * F * U1) = 0 by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, v21, Matrix.zero_mul, Matrix.zero_mul]]
  have hUV : Y.U * V2' = fromRows (0 : Matrix J (Fin s' ⊕ Fin s') A) 1 := by
    rw [eU', fromRows_mul, v12, v22]
  set Wm := V1' * F * U1 with hWm
  have c11 : Wmᴴ * frameMatrix ψ' Y * Wm = U1ᴴ * (Fᴴ * ψ' * F) * U1 := by
    have : Wmᴴ * frameMatrix ψ' Y * Wm = (Y.U * Wm)ᴴ * Ψ' * (Y.U * Wm) := by
      simp only [frameMatrix, ← hΨ', conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hUW, hΨ', conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, conjTranspose_mul, Matrix.mul_assoc]
  have c22 : V2'ᴴ * frameMatrix ψ' Y * V2' = hyp n s' := by
    have : V2'ᴴ * frameMatrix ψ' Y * V2' = (Y.U * V2')ᴴ * Ψ' * (Y.U * V2') := by
      simp only [frameMatrix, ← hΨ', conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hUV, hΨ', conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero,
      conjTranspose_one, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one]
  have c12 : Wmᴴ * frameMatrix ψ' Y * V2' = 0 := by
    have : Wmᴴ * frameMatrix ψ' Y * V2' = (Y.U * Wm)ᴴ * Ψ' * (Y.U * V2') := by
      simp only [frameMatrix, ← hΨ', conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hUW, hUV, hΨ', conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_zero, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have c21 : V2'ᴴ * frameMatrix ψ' Y * Wm = 0 := by
    have : V2'ᴴ * frameMatrix ψ' Y * Wm = (Y.U * V2')ᴴ * Ψ' * (Y.U * Wm) := by
      simp only [frameMatrix, ← hΨ', conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hUW, hUV, hΨ', conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_zero, conjTranspose_one, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have expand : Zᴴ * Matrix.fromBlocks (frameMatrix ψ' Y) 0 0 (hyp n s) * Z =
      Matrix.fromBlocks (U1ᴴ * (Fᴴ * ψ' * F) * U1 + U2ᴴ * hyp n s * U2) 0 0 (hyp n s') := by
    rw [hZ, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero]
    exact ⟨by rw [c11], c12, c21, c22⟩
  rw [expand]
  refine QEquiv.fromBlocks ?_ (QEquiv.refl _)
  have hfm : frameMatrix ψ X = U1ᴴ * ψ * U1 + U2ᴴ * hyp n s * U2 := by
    rw [frameMatrix, eU, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add]
  rw [hfm]
  refine QEquiv.add ?_ (QEquiv.refl _)
  refine (h.conj U1).trans (QEquiv.of_eq ?_)
  calc U1ᴴ * (eᴴ * ψ * e) * U1 = (e * U1)ᴴ * ψ * (e * U1) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = U1ᴴ * ψ * U1 := by rw [eU1]

end Frames

section Lagrangian

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "A" => LaurentCoeff n

theorem exists_hyperbolic_of_lagrangian {Φ Ψ : Matrix I I A} (hΨ : symm k Φ * Ψ = 1)
    (L : Matrix I J A) (K : Matrix J I A) (hKL : K * L = 1) (hL : QEquiv k (Lᴴ * Φ * L) 0)
    (hperp : ∀ x : I → A, (Lᴴ * symm k Φ) *ᵥ x = 0 → ∃ c, L *ᵥ c = x) :
    ∃ (X : Matrix I (J ⊕ J) A) (Y : Matrix (J ⊕ J) I A), X * Y = 1 ∧ Y * X = 1 ∧
      QEquiv k (Xᴴ * Φ * X) (Matrix.fromBlocks 0 1 0 0) := by
  have hΨ' : Ψ * symm k Φ = 1 := mul_eq_one_comm.1 hΨ
  set M := symm k Φ with hM
  set ε : A := (sign k : A) with hε
  have εε : ε * ε = 1 := by
    rw [hε, ← Int.cast_mul, QuadraticQuotient.sign_mul_sign, Int.cast_one]
  have hsmul {α β : Type} (X : Matrix α β A) : sign k • X = ε • X := by
    rw [hε, Int.cast_smul_eq_zsmul]
  have hMH : Mᴴ = ε • M := by rw [hM, conjTranspose_symm, hsmul]
  set W₀ := Ψ * Kᴴ with hW₀
  clear_value M
  have hMW₀ : M * W₀ = Kᴴ := by rw [hW₀, ← Matrix.mul_assoc, hΨ, Matrix.one_mul]
  have hLMW₀ : Lᴴ * M * W₀ = 1 := by
    rw [Matrix.mul_assoc, hMW₀, ← conjTranspose_mul, hKL, conjTranspose_one]
  clear_value W₀
  have hLML : Lᴴ * M * L = 0 := by
    rw [hM, ← symm_conj, hL.symm_eq]
    simp [symm]
  set C := ε • (W₀ᴴ * Φ * W₀) with hC
  set W := W₀ - L * C with hW
  clear_value C
  have hLMW : Lᴴ * M * W = 1 := by
    rw [hW, Matrix.mul_sub, hLMW₀, ← Matrix.mul_assoc, hLML, Matrix.zero_mul, sub_zero]
  have hW₀ML : W₀ᴴ * M * L = ε • 1 := by
    have h : (Lᴴ * M * W₀)ᴴ = 1 := by rw [hLMW₀, conjTranspose_one]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hMH, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc] at h
    have h' := congrArg (ε • ·) h
    simpa [smul_smul, εε] using h'
  have hWW : QEquiv k (Wᴴ * Φ * W) 0 := by
    have expand : Wᴴ * Φ * W = W₀ᴴ * Φ * W₀ - W₀ᴴ * Φ * L * C - Cᴴ * (Lᴴ * Φ * W₀) +
        Cᴴ * (Lᴴ * Φ * L) * C := by
      rw [hW, conjTranspose_sub, conjTranspose_mul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have h1 : QEquiv k (Cᴴ * (Lᴴ * Φ * L) * C) 0 := by
      have := hL.conj C
      rwa [Matrix.mul_zero, Matrix.zero_mul] at this
    have h2 : QEquiv k (Cᴴ * (Lᴴ * Φ * W₀)) (W₀ᴴ * (sign k • Φᴴ) * L * C) := by
      refine (qEquiv_conjTranspose _).trans (QEquiv.of_eq ?_)
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
    have h3 : QEquiv k (-(Cᴴ * (Lᴴ * Φ * W₀))) (-(W₀ᴴ * (sign k • Φᴴ) * L * C)) := by
      obtain ⟨χ, hχ⟩ := h2
      refine ⟨-χ, ?_⟩
      rw [hχ, conjTranspose_neg, smul_neg]
      abel
    have h4 : QEquiv k (Wᴴ * Φ * W)
        (W₀ᴴ * Φ * W₀ - W₀ᴴ * Φ * L * C + -(W₀ᴴ * (sign k • Φᴴ) * L * C) + 0) := by
      rw [expand, sub_eq_add_neg _ (Cᴴ * _)]
      exact ((QEquiv.refl _).add h3).add h1
    refine h4.trans (QEquiv.of_eq ?_)
    have e : W₀ᴴ * Φ * W₀ - W₀ᴴ * Φ * L * C + -(W₀ᴴ * (sign k • Φᴴ) * L * C) + 0 =
        W₀ᴴ * Φ * W₀ - W₀ᴴ * M * L * C := by
      rw [hM, symm]
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    rw [e, hW₀ML, Matrix.smul_mul, Matrix.one_mul, hC, smul_smul, εε, one_smul, sub_self]
  clear_value W
  set X := fromCols L W with hX
  have hXX : QEquiv k (Xᴴ * Φ * X) (Matrix.fromBlocks 0 1 0 0) := by
    have e : Xᴴ * Φ * X = Matrix.fromBlocks (Lᴴ * Φ * L) (Lᴴ * Φ * W) (Wᴴ * Φ * L)
        (Wᴴ * Φ * W) := by
      rw [hX, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
        fromRows_mul_fromCols]
    have off : Lᴴ * Φ * W + sign k • (Wᴴ * Φ * L)ᴴ = 1 := by
      rw [← hLMW, hM, symm]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e]
    refine (qEquiv_fromBlocks_offDiagonal _ _ _ _).trans ?_
    rw [off]
    obtain ⟨a, ha⟩ := hL
    obtain ⟨d, hd⟩ := hWW
    refine ⟨Matrix.fromBlocks a 0 0 d, ?_⟩
    rw [ha, hd, fromBlocks_conjTranspose, fromBlocks_smul,
      sub_eq_add_neg (Matrix.fromBlocks a 0 0 d), fromBlocks_neg, fromBlocks_add,
      fromBlocks_add]
    simp only [conjTranspose_zero, smul_zero, neg_zero, add_zero, zero_add, ← sub_eq_add_neg]
  set H : Matrix (J ⊕ J) (J ⊕ J) A := Matrix.fromBlocks 0 1 (ε • 1) 0 with hH
  set H' : Matrix (J ⊕ J) (J ⊕ J) A := Matrix.fromBlocks 0 (ε • 1) 1 0 with hH'
  have hH'H : H' * H = 1 := by
    rw [hH, hH', fromBlocks_multiply, ← fromBlocks_one]
    simp [smul_smul, εε]
  have hXMX : Xᴴ * M * X = H := by
    rw [hM, ← symm_conj, hXX.symm_eq, symm, fromBlocks_conjTranspose, fromBlocks_smul,
      fromBlocks_add, hH]
    simp [hsmul]
  set Y := H' * (Xᴴ * M) with hY
  have hYX : Y * X = 1 := by rw [hY, Matrix.mul_assoc, hXMX, hH'H]
  refine ⟨X, Y, ?_, hYX, hXX⟩
  have key (x : I → A) : X *ᵥ (Y *ᵥ x) = x := by
    set y := x - X *ᵥ (Y *ᵥ x) with hy
    have h0 : (Xᴴ * M) *ᵥ y = 0 := by
      have hHH' : H * H' = 1 := mul_eq_one_comm.1 hH'H
      have h1 : (Xᴴ * M) *ᵥ (X *ᵥ (Y *ᵥ x)) = (Xᴴ * M) *ᵥ x := by
        rw [mulVec_mulVec, hXMX, mulVec_mulVec, hY, ← Matrix.mul_assoc, hHH', Matrix.one_mul]
      rw [hy, mulVec_sub, h1, sub_self]
    rw [hX, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
      fromRows_mulVec] at h0
    have hL0 : (Lᴴ * M) *ᵥ y = 0 := funext fun i => congrFun h0 (Sum.inl i)
    have hW0 : (Wᴴ * M) *ᵥ y = 0 := funext fun i => congrFun h0 (Sum.inr i)
    obtain ⟨c, hc⟩ := hperp y hL0
    have hWML : Wᴴ * M * L = ε • 1 := by
      have h : (Lᴴ * M * W)ᴴ = 1 := by rw [hLMW, conjTranspose_one]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hMH,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc] at h
      have h' := congrArg (ε • ·) h
      simpa [smul_smul, εε] using h'
    have hc0 : c = 0 := by
      rw [← hc, mulVec_mulVec, hWML, smul_mulVec, one_mulVec] at hW0
      have := congrArg (ε • ·) hW0
      simpa [smul_smul, εε] using this
    have : y = 0 := by rw [← hc, hc0, mulVec_zero]
    exact (sub_eq_zero.1 this).symm
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [toLin'_apply, toLin'_apply, one_mulVec, ← mulVec_mulVec, key]

end Lagrangian

section Class

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "A" => LaurentCoeff n

omit [DecidableEq I] in
theorem frameIso {ψ e : Matrix I I A} {s s' : ℕ} (X : IdempotentFrame e (Fin s ⊕ Fin s))
    (Y : IdempotentFrame e (Fin s' ⊕ Fin s')) (he : e * e = e)
    (an : (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
      (frameMatrix ψ X)).IsNonsingular)
    (bn : (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
      (frameMatrix ψ Y)).IsNonsingular) :
    EvenLGroup.mk (⟨X.t, _, an⟩ : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) =
      EvenLGroup.mk ⟨Y.t, _, bn⟩ :=
  EvenLGroup.mk_eq_mk (isStablyIsometric_frames e e he he he he (QEquiv.refl _) X Y an bn)

omit [DecidableEq I] in
theorem projClass_eq {ψ e : Matrix I I A} (he : e * e = e)
    (h : IsNonsingularProjective k ψ e) {s : ℕ} (F : IdempotentFrame e (Fin s ⊕ Fin s)) :
    projClass k ψ e =
      EvenLGroup.mk ⟨F.t, _, frameMatrix_isNonsingular h F⟩ := by
  have ex : ∃ x : (s : ℕ) × IdempotentFrame e (Fin s ⊕ Fin s),
      (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
        (frameMatrix ψ x.2)).IsNonsingular :=
    ⟨⟨s, F⟩, frameMatrix_isNonsingular h F⟩
  unfold projClass
  rw [dite_eq_left ex]
  exact frameIso _ F he _ _

theorem exists_frame_double {e : Matrix I I A} (he : e * e = e) :
    ∃ s₀, ∀ s, s₀ ≤ s → Nonempty (IdempotentFrame e (Fin s ⊕ Fin s)) := by
  obtain ⟨s₀, h⟩ := exists_idempotentFrame (n := n) he
  refine ⟨s₀, fun s hs => h _ ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

omit [DecidableEq I] [DecidableEq J] in
theorem IsNonsingularProjective.of_iso {ψ e : Matrix I I A} {ψ' e' : Matrix J J A}
    (h : IsNonsingularProjective k ψ e) (F : Matrix J I A) (G : Matrix I J A) (hGF : G * F = e)
    (hFG : F * G = e') (hF : F * e = F) (hq : QEquiv k (Fᴴ * ψ' * F) (eᴴ * ψ * e)) :
    IsNonsingularProjective k ψ' e' := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := h
  have hF' : e' * F = F := by rw [← hFG, Matrix.mul_assoc, hGF, hF]
  have hFH : Fᴴ * e'ᴴ = Fᴴ := by rw [← conjTranspose_mul, hF']
  have hM : Fᴴ * symm k ψ' * F = eᴴ * symm k ψ * e := by
    rw [← symm_conj, hq.symm_eq, symm_conj]
  have he' : e' * e' = e' := by
    rw [← hFG, Matrix.mul_assoc, ← Matrix.mul_assoc G, hGF, ← Matrix.mul_assoc, hF]
  refine ⟨F * θ * Fᴴ, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hF']
  · rw [Matrix.mul_assoc, hFH]
  · calc F * θ * Fᴴ * (e'ᴴ * symm k ψ' * e')
        = F * θ * (Fᴴ * e'ᴴ) * symm k ψ' * (F * G) := by
          rw [← hFG]
          simp only [Matrix.mul_assoc]
      _ = F * (θ * (Fᴴ * symm k ψ' * F)) * G := by
          rw [hFH]
          simp only [Matrix.mul_assoc]
      _ = e' := by rw [hM, h3, hF, hFG]
  · calc e'ᴴ * symm k ψ' * e' * (F * θ * Fᴴ)
        = e'ᴴ * symm k ψ' * (e' * F) * θ * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = Gᴴ * (Fᴴ * symm k ψ' * F) * θ * Fᴴ := by
          rw [hF', ← hFG, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Gᴴ * (eᴴ * symm k ψ * e * θ) * Fᴴ := by
          rw [hM]
          simp only [Matrix.mul_assoc]
      _ = e'ᴴ := by
          rw [h4, ← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, hF, hFG]

theorem projClass_iso {ψ e : Matrix I I A} {ψ' e' : Matrix J J A} (he : e * e = e)
    (h : IsNonsingularProjective k ψ e) (F : Matrix J I A) (G : Matrix I J A) (hGF : G * F = e)
    (hFG : F * G = e') (hF : F * e = F) (hG : G * e' = G)
    (hq : QEquiv k (Fᴴ * ψ' * F) (eᴴ * ψ * e)) :
    projClass k ψ e = projClass k ψ' e' := by
  have he' : e' * e' = e' := by
    rw [← hFG, Matrix.mul_assoc, ← Matrix.mul_assoc G, hGF, ← Matrix.mul_assoc, hF]
  have h' := h.of_iso F G hGF hFG hF hq
  obtain ⟨s, hs⟩ := exists_frame_double (n := n) he
  obtain ⟨s', hs'⟩ := exists_frame_double (n := n) he'
  obtain ⟨X⟩ := hs s le_rfl
  obtain ⟨Y⟩ := hs' s' le_rfl
  rw [projClass_eq he h X, projClass_eq he' h' Y]
  exact EvenLGroup.mk_eq_mk (isStablyIsometric_frames F G hGF hFG hF hG hq X Y _ _)

theorem isNonsingularProjective_one {ψ Ψ : Matrix I I A} (h : symm k ψ * Ψ = 1) :
    IsNonsingularProjective k ψ 1 := by
  refine ⟨Ψ, Matrix.one_mul _, by rw [conjTranspose_one, Matrix.mul_one], ?_, ?_⟩
  · rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, mul_eq_one_comm.1 h]
  · rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, h]

theorem simpleHermitianForm_eq (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k)
    (f : HermitianForm (1 : FreeAbelian n →* ℤˣ) k (Fin a.rank)) (hf : f.IsNonsingular)
    (h : f = a.form) : (⟨a.rank, f, hf⟩ : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) = a := by
  subst h
  rfl

theorem projClass_one_eq_mk (b : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k)
    {ψ Ψ : Matrix I I A} (hΨ : symm k ψ * Ψ = 1) {Φ : Matrix (Fin b.rank) (Fin b.rank) A}
    (hb : b.form = HermitianForm.ofMatrix k Φ) (F : Matrix (Fin b.rank) I A)
    (G : Matrix I (Fin b.rank) A) (hGF : G * F = 1) (hFG : F * G = 1)
    (hq : QEquiv k (Fᴴ * Φ * F) ψ) : projClass k ψ 1 = EvenLGroup.mk b := by
  have hns := isNonsingularProjective_one hΨ
  have hq' : QEquiv k (Fᴴ * Φ * F) ((1 : Matrix I I A)ᴴ * ψ * 1) := by
    rwa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [projClass_iso (Matrix.one_mul _) hns F G hGF hFG (Matrix.mul_one _) (Matrix.mul_one _) hq']
  obtain ⟨Ψ', hΨ', -⟩ := exists_inverse_of_isNonsingular (Φ := Φ) (hb ▸ b.isNonsingular)
  set U₀ : Matrix (Fin b.rank ⊕ (Fin 0 ⊕ Fin 0)) (Fin b.rank) A := fromRows 1 0 with hU₀
  set V₀ : Matrix (Fin b.rank) (Fin b.rank ⊕ (Fin 0 ⊕ Fin 0)) A := fromCols 1 0 with hV₀
  have VU : V₀ * U₀ = 1 := by
    rw [hU₀, hV₀, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have UV : U₀ * V₀ = Matrix.fromBlocks 1 0 0 1 := by
    rw [hU₀, hV₀, fromRows_mul_fromCols]
    refine Matrix.ext fun i j => ?_
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      first
        | exact Fin.elim0 i
        | exact Fin.elim0 j
        | simp
  let X : IdempotentFrame (1 : Matrix (Fin b.rank) (Fin b.rank) A) (Fin 0 ⊕ Fin 0) :=
    ⟨b.rank, U₀, V₀, VU, UV⟩
  rw [projClass_eq (Matrix.one_mul _) (isNonsingularProjective_one hΨ') X]
  have e : frameMatrix Φ X = Φ := by
    change U₀ᴴ * Matrix.fromBlocks Φ 0 0 (hyp n 0) * U₀ = Φ
    rw [hU₀, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
    simp
  exact congrArg EvenLGroup.mk (simpleHermitianForm_eq b _ _ (by rw [e]; exact hb.symm))

theorem projClass_free (b : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k)
    {Φ : Matrix (Fin b.rank) (Fin b.rank) A} (hb : b.form = HermitianForm.ofMatrix k Φ) :
    projClass k Φ 1 = EvenLGroup.mk b := by
  obtain ⟨Ψ, hΨ, -⟩ := exists_inverse_of_isNonsingular (Φ := Φ) (hb ▸ b.isNonsingular)
  exact projClass_one_eq_mk b hΨ hb 1 1 (Matrix.one_mul _) (Matrix.one_mul _)
    (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; exact QEquiv.refl _)

def hypSumEquiv (s t : ℕ) :
    (Fin s ⊕ Fin s) ⊕ (Fin t ⊕ Fin t) ≃ Fin (s + t) ⊕ Fin (s + t) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)

theorem hyp_submatrix_hypSumEquiv (s t : ℕ) :
    (hyp n (s + t)).submatrix (hypSumEquiv s t) (hypSumEquiv s t) =
      Matrix.fromBlocks (hyp n s) 0 0 (hyp n t) := by
  refine Matrix.ext fun a b => ?_
  rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
    simp [hypSumEquiv, hyp, one_apply, Fin.ext_iff] <;> omega

omit [DecidableEq I] [DecidableEq J] in
theorem IsNonsingularProjective.sum {ψ e : Matrix I I A} {ψ' e' : Matrix J J A}
    (h : IsNonsingularProjective k ψ e) (h' : IsNonsingularProjective k ψ' e') :
    IsNonsingularProjective k (Matrix.fromBlocks ψ 0 0 ψ') (Matrix.fromBlocks e 0 0 e') := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := h
  obtain ⟨θ', h1', h2', h3', h4'⟩ := h'
  refine ⟨Matrix.fromBlocks θ 0 0 θ', ?_, ?_, ?_, ?_⟩ <;>
    simp only [symm_fromBlocks, fromBlocks_conjTranspose, conjTranspose_zero,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h1, h1', h2,
      h2', h3, h3', h4, h4']

theorem projClass_sum {ψ e : Matrix I I A} {ψ' e' : Matrix J J A} (he : e * e = e)
    (he' : e' * e' = e') (h : IsNonsingularProjective k ψ e)
    (h' : IsNonsingularProjective k ψ' e') :
    projClass k (Matrix.fromBlocks ψ 0 0 ψ') (Matrix.fromBlocks e 0 0 e') =
      projClass k ψ e + projClass k ψ' e' := by
  obtain ⟨s, hs⟩ := exists_frame_double (n := n) he
  obtain ⟨t, ht⟩ := exists_frame_double (n := n) he'
  obtain ⟨F⟩ := hs s le_rfl
  obtain ⟨F'⟩ := ht t le_rfl
  have hee : Matrix.fromBlocks e 0 0 e' * Matrix.fromBlocks e 0 0 e' =
      Matrix.fromBlocks e 0 0 e' := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, he, he']
  set E : (I ⊕ (Fin s ⊕ Fin s)) ⊕ (J ⊕ (Fin t ⊕ Fin t)) ≃
      (I ⊕ J) ⊕ (Fin (s + t) ⊕ Fin (s + t)) :=
    (Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.refl _).sumCongr (hypSumEquiv s t))
  set U := (Matrix.fromBlocks F.U 0 0 F'.U).submatrix E.symm finSumFinEquiv.symm with hU
  set V := (Matrix.fromBlocks F.V 0 0 F'.V).submatrix finSumFinEquiv.symm E.symm with hV
  have VU : V * U = 1 := by
    rw [hU, hV, submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, F.VU, F'.VU,
      fromBlocks_one, submatrix_one_equiv]
  have UV : U * V = Matrix.fromBlocks (Matrix.fromBlocks e 0 0 e') 0 0 1 := by
    rw [hU, hV, submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, F.UV, F'.UV]
    have e1 : Matrix.fromBlocks (Matrix.fromBlocks e 0 0 (1 : Matrix (Fin s ⊕ Fin s) _ A)) 0 0
        (Matrix.fromBlocks e' 0 0 (1 : Matrix (Fin t ⊕ Fin t) _ A)) =
        (Matrix.fromBlocks (Matrix.fromBlocks e 0 0 e') 0 0
          (1 : Matrix (Fin (s + t) ⊕ Fin (s + t)) _ A)).submatrix E E := by
      refine Matrix.ext fun a b => ?_
      rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
        simp [E, one_apply, (hypSumEquiv s t).injective.eq_iff]
    rw [e1, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  set G : IdempotentFrame (Matrix.fromBlocks e 0 0 e') (Fin (s + t) ⊕ Fin (s + t)) :=
    ⟨F.t + F'.t, U, V, VU, UV⟩
  have hM : frameMatrix (Matrix.fromBlocks ψ 0 0 ψ') G =
      (Matrix.fromBlocks (frameMatrix ψ F) 0 0 (frameMatrix ψ' F')).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    have e1 : (Matrix.fromBlocks (Matrix.fromBlocks ψ 0 0 ψ') 0 0 (hyp n (s + t))).submatrix
        E E = Matrix.fromBlocks (Matrix.fromBlocks ψ 0 0 (hyp n s)) 0 0
          (Matrix.fromBlocks ψ' 0 0 (hyp n t)) := by
      refine Matrix.ext fun a b => ?_
      have hh := hyp_submatrix_hypSumEquiv (n := n) s t
      rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
        first
          | rfl
          | exact congrFun (congrFun hh (Sum.inl a)) (Sum.inl b)
          | exact congrFun (congrFun hh (Sum.inl a)) (Sum.inr b)
          | exact congrFun (congrFun hh (Sum.inr a)) (Sum.inl b)
          | exact congrFun (congrFun hh (Sum.inr a)) (Sum.inr b)
    have e2 : Matrix.fromBlocks (Matrix.fromBlocks ψ 0 0 ψ') 0 0 (hyp n (s + t)) =
        (Matrix.fromBlocks (Matrix.fromBlocks ψ 0 0 (hyp n s)) 0 0
          (Matrix.fromBlocks ψ' 0 0 (hyp n t))).submatrix E.symm E.symm := by
      rw [← e1, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    change Uᴴ * Matrix.fromBlocks (Matrix.fromBlocks ψ 0 0 ψ') 0 0 (hyp n (s + t)) * U = _
    rw [e2, hU, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      frameMatrix]
  rw [projClass_eq hee (h.sum h') G, projClass_eq he h F, projClass_eq he' h' F',
    EvenLGroup.mk_add_mk]
  refine congrArg EvenLGroup.mk ?_
  refine (simpleHermitianForm_eq (SimpleHermitianForm.add
    ⟨F.t, _, frameMatrix_isNonsingular h F⟩ ⟨F'.t, _, frameMatrix_isNonsingular h' F'⟩)
    _ _ ?_)
  change _ = ((HermitianForm.ofMatrix k (frameMatrix ψ F)).sum
    (HermitianForm.ofMatrix k (frameMatrix ψ' F'))).reindex finSumFinEquiv
  rw [HermitianForm.ofMatrix_sum, HermitianForm.ofMatrix_reindex]
  exact congrArg _ hM

theorem projClass_eq_zero_of_lagrangian {ψ e ℓ : Matrix I I A} (he : e * e = e)
    (h : IsNonsingularProjective k ψ e) (hℓ : ℓ * ℓ = ℓ) (heℓ : e * ℓ = ℓ)
    (hiso : QEquiv k (ℓᴴ * ψ * ℓ) 0)
    (hperp : ∀ x : I → A, e *ᵥ x = x → (ℓᴴ * symm k ψ) *ᵥ x = 0 → ℓ *ᵥ x = x) :
    projClass k ψ e = 0 := by
  obtain ⟨s₀, hs₀⟩ := exists_frame_double (n := n) he
  obtain ⟨s₁, hs₁⟩ := exists_idempotentFrame (n := n) hℓ
  set s := max s₀ s₁
  obtain ⟨F⟩ := hs₀ s (le_max_left _ _)
  obtain ⟨G⟩ := hs₁ (Fin s) (by rw [Fintype.card_fin]; exact le_max_right _ _)
  rw [projClass_eq he h F]
  set half : Matrix (Fin s ⊕ Fin s) (Fin s) A := fromRows 1 0 with hhalf
  set E : Matrix (I ⊕ (Fin s ⊕ Fin s)) (I ⊕ Fin s) A := Matrix.fromBlocks 1 0 0 half with hE
  set Ee : Matrix (I ⊕ (Fin s ⊕ Fin s)) (I ⊕ (Fin s ⊕ Fin s)) A :=
    Matrix.fromBlocks e 0 0 1
  set J := F.V * E * G.U with hJ
  set K := G.V * Eᴴ * F.U with hK
  have hGU : Matrix.fromBlocks ℓ 0 0 (1 : Matrix (Fin s) (Fin s) A) * G.U = G.U := G.fix
  have hGV : G.V * Matrix.fromBlocks ℓ 0 0 (1 : Matrix (Fin s) (Fin s) A) = G.V := by
    rw [← G.UV, ← Matrix.mul_assoc, G.VU, Matrix.one_mul]
  have hEeE : Ee * E * G.U = E * G.U := by
    have e1 : Ee * E * Matrix.fromBlocks ℓ 0 0 (1 : Matrix (Fin s) (Fin s) A) =
        E * Matrix.fromBlocks ℓ 0 0 (1 : Matrix (Fin s) (Fin s) A) := by
      simp only [Ee, hE, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.one_mul, Matrix.mul_one, heℓ]
    calc Ee * E * G.U
        = Ee * E * (Matrix.fromBlocks ℓ 0 0 (1 : Matrix (Fin s) (Fin s) A) * G.U) := by rw [hGU]
      _ = E * G.U := by rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, hGU]
  have hUJ : F.U * J = E * G.U := by
    calc F.U * J = F.U * F.V * (E * G.U) := by simp only [hJ, Matrix.mul_assoc]
      _ = E * G.U := by rw [F.UV, ← Matrix.mul_assoc]; exact hEeE
  have hEE : Eᴴ * E = 1 := by
    have h1 : halfᴴ * half = 1 := by
      rw [hhalf, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
      simp
    rw [hE, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_one, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_one, h1, fromBlocks_one]
  have hKJ : K * J = 1 := by
    calc K * J = G.V * (Eᴴ * (F.U * J)) := by simp only [hK, Matrix.mul_assoc]
      _ = G.V * G.U := by rw [hUJ, ← Matrix.mul_assoc Eᴴ, hEE, Matrix.one_mul]
      _ = 1 := G.VU
  have hUJ' : Jᴴ * F.Uᴴ = G.Uᴴ * Eᴴ := by
    rw [← conjTranspose_mul, hUJ, conjTranspose_mul]
  have hisoJ : QEquiv k (Jᴴ * frameMatrix ψ F * J) 0 := by
    have e1 : Jᴴ * frameMatrix ψ F * J =
        G.Uᴴ * (Eᴴ * Matrix.fromBlocks ψ 0 0 (hyp n s) * E) * G.U := by
      calc Jᴴ * frameMatrix ψ F * J
          = (Jᴴ * F.Uᴴ) * Matrix.fromBlocks ψ 0 0 (hyp n s) * (F.U * J) := by
            simp only [frameMatrix, Matrix.mul_assoc]
        _ = _ := by
            rw [hUJ', hUJ]
            simp only [Matrix.mul_assoc]
    have e2 : Eᴴ * Matrix.fromBlocks ψ 0 0 (hyp n s) * E = Matrix.fromBlocks ψ 0 0 0 := by
      have h0 : halfᴴ * hyp n s * half = 0 := by
        rw [hhalf, hyp, conjTranspose_fromRows_eq_fromCols_conjTranspose,
          fromCols_mul_fromBlocks, fromCols_mul_fromRows]
        simp
      rw [hE, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
      simp only [conjTranspose_one, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, h0]
    have e3 : G.Uᴴ * Matrix.fromBlocks ψ 0 0 0 * G.U =
        G.U.toRows₁ᴴ * ψ * G.U.toRows₁ := by
      conv_lhs => rw [← fromRows_toRows G.U]
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      simp
    have e4 : ℓ * G.U.toRows₁ = G.U.toRows₁ := by
      have := congrArg toRows₁ hGU
      conv_lhs at this => rw [← fromRows_toRows G.U]
      rw [fromBlocks_mul_fromRows, toRows₁_fromRows, Matrix.zero_mul, add_zero] at this
      exact this
    rw [e1, e2, e3]
    have := hiso.conj G.U.toRows₁
    rw [Matrix.mul_zero, Matrix.zero_mul] at this
    refine (QEquiv.of_eq ?_).trans this
    calc G.U.toRows₁ᴴ * ψ * G.U.toRows₁
        = (ℓ * G.U.toRows₁)ᴴ * ψ * (ℓ * G.U.toRows₁) := by rw [e4]
      _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hperpJ : ∀ x : Fin F.t → A, (Jᴴ * symm k (frameMatrix ψ F)) *ᵥ x = 0 →
      ∃ c, J *ᵥ c = x := by
    intro x hx
    set y := F.U *ᵥ x with hy
    have hEy : Ee *ᵥ y = y := by rw [hy, mulVec_mulVec, F.fix]
    set p : I → A := y ∘ Sum.inl with hp
    set c : Fin s → A := fun i => y (Sum.inr (Sum.inl i)) with hc
    set d : Fin s → A := fun i => y (Sum.inr (Sum.inr i)) with hd
    have hep : e *ᵥ p = p := by
      refine funext fun i => ?_
      have := congrFun hEy (Sum.inl i)
      rw [fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, add_zero] at this
      exact this
    have h0 : Eᴴ *ᵥ (symm k (Matrix.fromBlocks ψ 0 0 (hyp n s)) *ᵥ y) =
        Sum.elim (symm k ψ *ᵥ p) d := by
      have hy' : y = Sum.elim p (Sum.elim c d) := by
        refine funext fun a => ?_
        rcases a with a | (a | a) <;> rfl
      have h1 : halfᴴ *ᵥ (symm k (hyp n s) *ᵥ Sum.elim c d) = d := by
        rw [symm_hyp, fromBlocks_mulVec, hhalf,
          conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mulVec]
        simp
      rw [hy', symm_fromBlocks, hE, fromBlocks_conjTranspose, fromBlocks_mulVec,
        fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
        conjTranspose_one, conjTranspose_zero, one_mulVec, h1]
    have h1 : G.Uᴴ *ᵥ Sum.elim (symm k ψ *ᵥ p) d = 0 := by
      rw [← h0, mulVec_mulVec, ← hUJ']
      have e1 : Jᴴ * F.Uᴴ * symm k (Matrix.fromBlocks ψ 0 0 (hyp n s)) * F.U =
          Jᴴ * symm k (frameMatrix ψ F) := by
        rw [frameMatrix, symm_conj]
        simp only [Matrix.mul_assoc]
      rw [hy, mulVec_mulVec, mulVec_mulVec, e1]
      exact hx
    have h2 : (Matrix.fromBlocks ℓ 0 0 (1 : Matrix (Fin s) (Fin s) A))ᴴ *ᵥ
        Sum.elim (symm k ψ *ᵥ p) d = 0 := by
      have : (Matrix.fromBlocks ℓ 0 0 (1 : Matrix (Fin s) (Fin s) A))ᴴ = G.Vᴴ * G.Uᴴ := by
        rw [← G.UV, conjTranspose_mul]
      rw [this, ← mulVec_mulVec, h1, mulVec_zero]
    rw [fromBlocks_conjTranspose, fromBlocks_mulVec] at h2
    simp only [conjTranspose_zero, conjTranspose_one, zero_mulVec, add_zero, zero_add,
      one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] at h2
    have hd0 : d = 0 := funext fun i => congrFun h2 (Sum.inr i)
    have hℓp : (ℓᴴ * symm k ψ) *ᵥ p = 0 := by
      rw [← mulVec_mulVec]
      exact funext fun i => congrFun h2 (Sum.inl i)
    have hlp := hperp p hep hℓp
    have hyE : E *ᵥ Sum.elim p c = y := by
      rw [hE, fromBlocks_mulVec]
      refine funext fun a => ?_
      rcases a with a | (a | a)
      · simp [hp]
      · simp [hhalf, fromRows_mulVec, hc]
      · have : y (Sum.inr (Sum.inr a)) = 0 := congrFun hd0 a
        simp [hhalf, fromRows_mulVec, this]
    have hfix : (G.U * G.V) *ᵥ Sum.elim p c = Sum.elim p c := by
      rw [G.UV, fromBlocks_mulVec]
      simp [hlp]
    refine ⟨G.V *ᵥ Sum.elim p c, ?_⟩
    rw [hJ, mulVec_mulVec]
    calc (F.V * E * G.U * G.V) *ᵥ Sum.elim p c
        = (F.V * E) *ᵥ ((G.U * G.V) *ᵥ Sum.elim p c) := by
          rw [mulVec_mulVec]
          simp only [Matrix.mul_assoc]
      _ = F.V *ᵥ y := by rw [hfix, ← mulVec_mulVec, hyE]
      _ = x := by rw [hy, mulVec_mulVec, F.VU, one_mulVec]
  obtain ⟨Ψ, hΨ, -⟩ := exists_inverse_of_isNonsingular (frameMatrix_isNonsingular h F)
  obtain ⟨X, Y, hXY, hYX, hq⟩ := exists_hyperbolic_of_lagrangian hΨ J K hKJ hisoJ hperpJ
  have hyp_ns : (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
      ((Matrix.fromBlocks 0 1 0 0 : Matrix (Fin G.t ⊕ Fin G.t) (Fin G.t ⊕ Fin G.t) A))
      ).IsNonsingular :=
    isNonsingular_ofMatrix_of_mul_eq_one (symm_hyp_mul_inverse (n := n) (k := k) G.t)
  change _ = EvenLGroup.mk SimpleHermitianForm.zero
  refine EvenLGroup.mk_eq_mk ⟨0, G.t, ?_⟩
  have h1 : (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
      (frameMatrix ψ F)).IsIsometric (HermitianForm.hyperbolic 1 k G.t) :=
    (isIsometric_of_matrix X Y hXY hYX hq).symm
  have z0 : IsEmpty (Fin (SimpleHermitianForm.zero (w := (1 : FreeAbelian n →* ℤˣ))
      (k := k)).rank) := inferInstanceAs (IsEmpty (Fin 0))
  have h00 : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
  exact (HermitianForm.isIsometric_sum_of_isEmpty _ (HermitianForm.hyperbolic 1 k 0)).symm.trans
    (h1.trans ((HermitianForm.isIsometric_sum_of_isEmpty (HermitianForm.hyperbolic 1 k G.t)
      SimpleHermitianForm.zero.form).trans (HermitianForm.isIsometric_sum_comm _ _)))

theorem isStablyIsometric_of_mk_eq {a b : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k}
    (h : EvenLGroup.mk a = EvenLGroup.mk b) : IsStablyIsometric a b :=
  SimpleHermitianForm.isStablyIsometric_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

theorem exists_hyperbolic_of_projClass_eq_zero {ψ e : Matrix I I A} (he : e * e = e)
    (h : IsNonsingularProjective k ψ e) (h0 : projClass k ψ e = 0) :
    ∃ (s m : ℕ) (X : Matrix (I ⊕ (Fin s ⊕ Fin s)) (Fin m ⊕ Fin m) A)
      (Y : Matrix (Fin m ⊕ Fin m) (I ⊕ (Fin s ⊕ Fin s)) A),
      X * Y = Matrix.fromBlocks e 0 0 1 ∧ Y * X = 1 ∧
        QEquiv k (Xᴴ * Matrix.fromBlocks ψ 0 0 (hyp n s) * X)
          (Matrix.fromBlocks 0 1 0 0) := by
  obtain ⟨s, hs⟩ := exists_frame_double (n := n) he
  obtain ⟨F⟩ := hs s le_rfl
  rw [projClass_eq he h F] at h0
  obtain ⟨r, m, hiso⟩ := isStablyIsometric_of_mk_eq (b := SimpleHermitianForm.zero) h0
  have z0 : IsEmpty (Fin (SimpleHermitianForm.zero (w := (1 : FreeAbelian n →* ℤˣ))
      (k := k)).rank) := inferInstanceAs (IsEmpty (Fin 0))
  have h1 : ((HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k (frameMatrix ψ F)).sum
      (HermitianForm.hyperbolic 1 k r)).IsIsometric (HermitianForm.hyperbolic 1 k m) :=
    hiso.trans ((HermitianForm.isIsometric_sum_comm _ _).trans
      (HermitianForm.isIsometric_sum_of_isEmpty (HermitianForm.hyperbolic 1 k m)
        SimpleHermitianForm.zero.form).symm)
  have h2 := h1.symm
  rw [HermitianForm.hyperbolic, HermitianForm.hyperbolic, HermitianForm.ofMatrix_sum] at h2
  obtain ⟨X, Y, hXY, hYX, hq⟩ := exists_matrix_of_isIsometric h2
  set U := Matrix.fromBlocks F.U 0 0 (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) A) with hU
  set V := Matrix.fromBlocks F.V 0 0 (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) A) with hV
  set E : (I ⊕ (Fin s ⊕ Fin s)) ⊕ (Fin r ⊕ Fin r) ≃ I ⊕ (Fin (s + r) ⊕ Fin (s + r)) :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr (hypSumEquiv s r))
  have VU : V * U = 1 := by
    rw [hU, hV, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, F.VU, Matrix.mul_one,
      fromBlocks_one]
  have UV : U * V = (Matrix.fromBlocks e 0 0
      (1 : Matrix (Fin (s + r) ⊕ Fin (s + r)) _ A)).submatrix E E := by
    rw [hU, hV, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, F.UV, Matrix.mul_one]
    refine Matrix.ext fun a b => ?_
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
      simp [E, one_apply, (hypSumEquiv s r).injective.eq_iff]
  have hψ : (Matrix.fromBlocks ψ 0 0 (hyp n (s + r))).submatrix E E =
      Matrix.fromBlocks (Matrix.fromBlocks ψ 0 0 (hyp n s)) 0 0 (hyp n r) := by
    have hh := hyp_submatrix_hypSumEquiv (n := n) s r
    refine Matrix.ext fun a b => ?_
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
      first
        | rfl
        | exact congrFun (congrFun hh (Sum.inl a)) (Sum.inl b)
        | exact congrFun (congrFun hh (Sum.inl a)) (Sum.inr b)
        | exact congrFun (congrFun hh (Sum.inr a)) (Sum.inl b)
        | exact congrFun (congrFun hh (Sum.inr a)) (Sum.inr b)
  refine ⟨s + r, m, (U * X).submatrix E.symm id, (Y * V).submatrix id E.symm, ?_, ?_, ?_⟩
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hXY, Matrix.one_mul, UV, submatrix_submatrix,
      Equiv.self_comp_symm, submatrix_id_id]
  · rw [submatrix_mul_equiv, submatrix_id_id, Matrix.mul_assoc, ← Matrix.mul_assoc V, VU,
      Matrix.one_mul, hYX]
  · have e1 : Matrix.fromBlocks ψ 0 0 (hyp n (s + r)) =
        (Matrix.fromBlocks (Matrix.fromBlocks ψ 0 0 (hyp n s)) 0 0 (hyp n r)).submatrix
          E.symm E.symm := by
      rw [← hψ, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    have e2 : Uᴴ * Matrix.fromBlocks (Matrix.fromBlocks ψ 0 0 (hyp n s)) 0 0 (hyp n r) * U =
        Matrix.fromBlocks (frameMatrix ψ F) 0 0 (hyp n r) := by
      rw [hU, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
      simp only [conjTranspose_zero, conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, frameMatrix]
    have e3 : ((U * X).submatrix E.symm id)ᴴ * Matrix.fromBlocks ψ 0 0 (hyp n (s + r)) *
        (U * X).submatrix E.symm id =
        Xᴴ * Matrix.fromBlocks (frameMatrix ψ F) 0 0 (hyp n r) * X := by
      rw [e1, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        submatrix_id_id, ← e2, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e3]
    exact hq

theorem map_projClass {m : ℕ} (f : FreeAbelian n →* FreeAbelian m) {ψ e : Matrix I I A}
    (he : e * e = e) (h : IsNonsingularProjective k ψ e) :
    EvenLGroup.map (untwisted f) (projClass k ψ e) =
      projClass k (ψ.map (untwisted f).ringHom) (e.map (untwisted f).ringHom) := by
  set g := (untwisted f).ringHom
  have hs (M : Matrix I I A) : (symm k M).map g = symm k (M.map g) := by
    rw [symm, symm, Matrix.map_add _ (_root_.map_add g), Matrix.map_smul _ _ (map_zsmul g _),
      (untwisted f).map_conjTranspose]
  have he' : e.map g * e.map g = e.map g := by rw [← Matrix.map_mul, he]
  have h' : IsNonsingularProjective k (ψ.map g) (e.map g) := by
    obtain ⟨θ, h1, h2, h3, h4⟩ := h
    refine ⟨θ.map g, ?_, ?_, ?_, ?_⟩
    · rw [← Matrix.map_mul, h1]
    · rw [← (untwisted f).map_conjTranspose, ← Matrix.map_mul, h2]
    · rw [← (untwisted f).map_conjTranspose, ← hs, ← Matrix.map_mul, ← Matrix.map_mul,
        ← Matrix.map_mul, h3]
    · rw [← (untwisted f).map_conjTranspose, ← hs, ← Matrix.map_mul, ← Matrix.map_mul,
        ← Matrix.map_mul, h4]
  obtain ⟨s, hs'⟩ := exists_frame_double (n := n) he
  obtain ⟨F⟩ := hs' s le_rfl
  have hone (α : Type) [DecidableEq α] : (1 : Matrix α α A).map g = 1 :=
    Matrix.map_one _ (map_zero g) (map_one g)
  set G : IdempotentFrame (e.map g) (Fin s ⊕ Fin s) :=
    ⟨F.t, F.U.map g, F.V.map g, by rw [← Matrix.map_mul, F.VU, hone], by
      rw [← Matrix.map_mul, F.UV, fromBlocks_map, hone, Matrix.map_zero _ (map_zero g),
        Matrix.map_zero _ (map_zero g)]⟩
  rw [projClass_eq he h F, projClass_eq he' h' G, EvenLGroup.map_mk]
  refine congrArg EvenLGroup.mk (simpleHermitianForm_eq (SimpleHermitianForm.map (untwisted f)
    ⟨F.t, _, frameMatrix_isNonsingular h F⟩) _ (frameMatrix_isNonsingular h' G) ?_).symm
  change _ = (HermitianForm.ofMatrix k (frameMatrix ψ F)).map (untwisted f)
  rw [HermitianForm.map_ofMatrix]
  refine congrArg _ ?_
  have hh : (hyp n s).map g = hyp m s := by
    rw [hyp, hyp, fromBlocks_map, hone, Matrix.map_zero _ (map_zero g)]
  change (F.U.map g)ᴴ * Matrix.fromBlocks (ψ.map g) 0 0 (hyp m s) * F.U.map g =
    (frameMatrix ψ F).map g
  rw [frameMatrix, Matrix.map_mul, Matrix.map_mul, (untwisted f).map_conjTranspose,
    fromBlocks_map, hh, Matrix.map_zero _ (map_zero g), Matrix.map_zero _ (map_zero g)]

end Class

end Novikov.WallSurgery.Tori
