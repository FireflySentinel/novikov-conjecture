module

public import Novikov.WallSurgery.LGroup.PlaneSum

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ} {k N : ℕ}

local notation "Λ" => OrientedGroupRing w

def HasComplement (U : SU w k N) : Prop :=
  ∃ D : Matrix (Fin N) (Fin N) (OrientedGroupRing w),
    ∃ M ∈ simpleGL (w := w) (Fin N), (M : Matrix (Fin N) (Fin N) (OrientedGroupRing w)) =
      (blockMatrix U.1).toBlocks₁₁ - (D - sign k • Dᴴ) * (blockMatrix U.1).toBlocks₂₁

theorem hasComplement_one : HasComplement (1 : SU w k N) := by
  have h : blockMatrix (1 : SU w k N).1 = fromBlocks 1 0 0 1 := fromBlocks_one.symm
  refine ⟨0, 1, one_mem _, ?_⟩
  rw [h, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, Matrix.mul_zero, sub_zero, Units.val_one]

theorem val_eq_fromBlocks_of_mem_TU {t : SU w k N} (ht : t ∈ TU w k N) :
    ∃ P ∈ simpleGL (w := w) (Fin N), ∃ Y Z D : Matrix (Fin N) (Fin N) Λ,
      t.1.val = fromBlocks P.val Y 0 Z ∧ (P.val)ᴴ * Z = 1 ∧
        Y * (P.val)ᴴ = D - sign k • Dᴴ := by
  obtain ⟨h0, P, hP, hPt⟩ := ht
  set Y := (blockMatrix t.1).toBlocks₁₂
  set Z := (blockMatrix t.1).toBlocks₂₂
  have hv : t.1.val = fromBlocks P.val Y 0 Z := by
    change blockMatrix t.1 = _
    conv_lhs => rw [← fromBlocks_toBlocks (blockMatrix t.1), h0, ← hPt]
  have hZP : Zᴴ * P.val = 1 := by
    have h : (t⁻¹).1.val * t.1.val = 1 := Units.inv_mul t.1
    have h' := congrArg toBlocks₁₁ h
    rw [val_inv_eq, hv] at h'
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁,
      conjTranspose_zero, smul_zero] at h'
    rw [fromBlocks_multiply, toBlocks_fromBlocks₁₁, Matrix.mul_zero, add_zero] at h'
    rw [h', ← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have hPZ : (P.val)ᴴ * Z = 1 := by
    have h := congrArg conjTranspose hZP
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at h
  obtain ⟨-, χ, hχ⟩ := exists_toBlocks_eq_sub t
  have h12 : t.1.val.toBlocks₁₂ = Y := rfl
  have h22 : t.1.val.toBlocks₂₂ = Z := rfl
  rw [h12, h22] at hχ
  have hZ : Z = (((P⁻¹ : GL (Fin N) Λ)) : Matrix (Fin N) (Fin N) Λ)ᴴ := by
    have h : (((P⁻¹ : GL (Fin N) Λ)) : Matrix (Fin N) (Fin N) Λ)ᴴ * (P.val)ᴴ = 1 := by
      rw [← conjTranspose_mul, P.mul_inv, conjTranspose_one]
    calc Z = (((P⁻¹ : GL (Fin N) Λ)) : Matrix (Fin N) (Fin N) Λ)ᴴ * (P.val)ᴴ * Z := by
          rw [h, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hPZ, Matrix.mul_one]
  have hY : Y = P.val * (χᴴ - sign k • χ) := by
    have h := congrArg conjTranspose hχ
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_zsmul,
      conjTranspose_conjTranspose, hZ, conjTranspose_conjTranspose] at h
    have h' := congrArg (P.val * ·) h
    simp only [← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul] at h'
    exact h'
  refine ⟨P, hP, Y, Z, P.val * χᴴ * (P.val)ᴴ, hv, hPZ, ?_⟩
  rw [hY]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem HasComplement.tu_mul {t U : SU w k N} (ht : t ∈ TU w k N) (h : HasComplement U) :
    HasComplement (t * U) := by
  obtain ⟨D, M, hM, hMU⟩ := h
  obtain ⟨P, hP, Y, Z, E, hv, hPZ, hYP⟩ := val_eq_fromBlocks_of_mem_TU ht
  set a := (blockMatrix U.1).toBlocks₁₁ with ha
  set c := (blockMatrix U.1).toBlocks₂₁ with hc
  set X := D - sign k • Dᴴ with hX
  have h₁₁ : (blockMatrix (t * U).1).toBlocks₁₁ = P.val * a + Y * c := by
    change (t.1.val * U.1.val).toBlocks₁₁ = _
    conv_lhs => rw [hv, ← fromBlocks_toBlocks U.1.val, fromBlocks_multiply, toBlocks_fromBlocks₁₁]
  have h₂₁ : (blockMatrix (t * U).1).toBlocks₂₁ = Z * c := by
    change (t.1.val * U.1.val).toBlocks₂₁ = _
    conv_lhs => rw [hv, ← fromBlocks_toBlocks U.1.val, fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    rw [Matrix.zero_mul, zero_add]
  set D' := E + P.val * D * (P.val)ᴴ with hD'
  have hX' : D' - sign k • D'ᴴ = (Y + P.val * X) * (P.val)ᴴ := by
    rw [Matrix.add_mul, hYP, hD', hX]
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, smul_add,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    abel
  refine ⟨D', P * M, mul_mem hP hM, ?_⟩
  have e : (Y + P.val * X) * (P.val)ᴴ * (Z * c) = (Y + P.val * X) * c := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((P.val)ᴴ), hPZ, Matrix.one_mul]
  rw [h₁₁, h₂₁, hX', e, Units.val_mul, hMU, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem mem_simpleGL_of_val_eq_transvection {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (c : Λ) {T : GL ι Λ} (hT : T.val = 1 + single i j c) : T ∈ simpleGL ι := by
  set e := Fintype.equivFin ι
  have hne : e i ≠ e j := e.injective.ne hij
  refine mem_simpleGL_of_elementary e ?_
  have h : toGroupRingGL e T = glTransvection (R := MonoidAlgebra ℤ π) hne
      (.ofAdd (OrientedGroupRing.toGroupRing c)) := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [toGroupRingGL_apply, hT]
    change _ = (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) (MonoidAlgebra ℤ π))
        (e a) (e b) +
      (single (e i) (e j) (OrientedGroupRing.toGroupRing c) :
        Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) (MonoidAlgebra ℤ π)) (e a) (e b)
    simp only [Matrix.add_apply, one_apply, single_apply, e.injective.eq_iff, map_add,
      apply_ite OrientedGroupRing.toGroupRing, map_one, map_zero]
  rw [h]
  exact WhiteheadGroup.glTransvection_mem _ _

theorem exists_columnGL {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) (v : ι → Λ)
    (hv : v p = 0) : ∃ Q ∈ simpleGL (w := w) ι, ∀ i j,
      Q.val i j = (1 : Matrix ι ι Λ) i j + if j = p then v i else 0 := by
  have nil (r : ι) (c : Λ) (hr : r ≠ p) (M : ι → Λ) (hM : M p = 0) :
      vecMulVec M (Pi.single p 1) * single r p c = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.zero_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = p
    · subst hx
      rw [single_apply_of_row_ne hr, mul_zero]
    · rw [vecMulVec_apply, Pi.single_eq_of_ne hx, mul_zero, zero_mul]
  have key (s : Finset ι) : ∃ Q ∈ simpleGL (w := w) ι,
      Q.val = 1 + vecMulVec (fun i => if i ∈ s then v i else 0) (Pi.single p 1) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, one_mem _, ?_⟩
      have h0 : (fun i : ι => if i ∈ (∅ : Finset ι) then v i else 0) = 0 :=
        funext fun i => by simp
      rw [h0, zero_vecMulVec, add_zero, Units.val_one]
    | insert r s hr ih =>
      obtain ⟨Q, hQ, hQv⟩ := ih
      by_cases hrp : r = p
      · refine ⟨Q, hQ, ?_⟩
        rw [hQv]
        refine congrArg (fun f => 1 + vecMulVec f (Pi.single p 1)) (funext fun i => ?_)
        by_cases hi : i = r
        · simp [hi, hrp, hv]
        · simp [hi]
      have hu (c : Λ) : single r p c * single r p c = 0 := by simp [Ne.symm hrp]
      let T : GL ι Λ :=
        ⟨1 + single r p (v r), 1 - single r p (v r), by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, hu]
          abel, by
          rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, hu]
          abel⟩
      have hT : T ∈ simpleGL ι := mem_simpleGL_of_val_eq_transvection hrp (v r) rfl
      refine ⟨Q * T, mul_mem hQ hT, ?_⟩
      rw [Units.val_mul, hQv]
      change (1 + vecMulVec (fun i => if i ∈ s then v i else 0) (Pi.single p 1)) *
        (1 + single r p (v r)) = _
      have h0 : (fun i => if i ∈ s then v i else 0) p = 0 := by simp [hv]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
        nil r (v r) hrp _ h0, add_zero, add_assoc]
      refine congrArg (1 + ·) (Matrix.ext fun i j => ?_)
      rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply, single_apply]
      by_cases hir : i = r
      · by_cases hj : j = p
        · simp [hir, hj, hr]
        · simp [hir, hj, hr, Ne.symm hj]
      · simp [hir, Ne.symm hir]
  obtain ⟨Q, hQ, hQv⟩ := key Finset.univ
  refine ⟨Q, hQ, fun i j => ?_⟩
  rw [hQv, Matrix.add_apply, vecMulVec_apply]
  by_cases hj : j = p
  · simp [hj]
  · simp [hj]

theorem HasComplement.surgery {M : ℕ} {β : SU w k M} (h : HasComplement β) (p : Fin M) :
    HasComplement (sigmaOn w k {Fin.castSucc p} * sumSU β (sigmaSU w k 1)) := by
  obtain ⟨D, M₀, hM₀, hMβ⟩ := h
  set a := (blockMatrix β.1).toBlocks₁₁ with ha
  set c := (blockMatrix β.1).toBlocks₂₁ with hc
  set X := D - sign k • Dᴴ with hX
  set ε := sign k with hε
  have εε : ε * ε = 1 := QuadraticQuotient.sign_mul_sign
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, (u : ℤ) = ε :=
    ⟨(-1) ^ k, by rw [hε, sign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]⟩
  have central (x : Λ) : (ε : Λ) * x = x * (ε : Λ) := (Int.cast_commute ε x).eq
  have εsq : (ε : Λ) * (ε : Λ) = 1 := by rw [← Int.cast_mul, εε, Int.cast_one]
  have starε : star (ε : Λ) = (ε : Λ) := star_intCast ε
  set E := planeIndicator w ({p} : Finset (Fin M))
  set F : Matrix (Fin M) (Fin M) Λ := 1 - E with hF
  have Fdiag : F = diagonal fun i => if i = p then 0 else 1 := by
    refine Matrix.ext fun i j => ?_
    rw [hF, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = p <;> simp [E, planeIndicator, hi]
    · simp [E, planeIndicator, hij]
  have FH : Fᴴ = F := by
    rw [Fdiag, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun i => ?_)
    by_cases hi : i = p <;> simp [hi]
  set col : Matrix (Fin M) (Fin 1) Λ := Matrix.of fun i _ => if i = p then -1 else -(X i p)
    with hcol
  set D₂ : Matrix (Fin M ⊕ Fin 1) (Fin M ⊕ Fin 1) Λ :=
    fromBlocks (F * D * F) col 0 (Matrix.of fun _ _ => D p p) with hD₂
  set e : Fin M ⊕ Fin 1 ≃ Fin (M + 1) := finSumFinEquiv
  set v : Fin M → Λ := fun i => if i = p then 0 else X i p with hv
  obtain ⟨Q, hQ, hQv⟩ := exists_columnGL p v (by simp [hv])
  set row : Matrix (Fin 1) (Fin M) Λ := Matrix.of fun _ j => if j = p then -(X p p) else 0
    with hrow
  set cp : Matrix (Fin 1) (Fin M) Λ := Matrix.of fun _ j => c p j with hcp
  set R : GL (Fin M ⊕ Fin 1) Λ := blockGL Q 1 * lowerGL row
  set S : GL (Fin M ⊕ Fin 1) Λ := diagonalSignGL (Pi.mulSingle (Sum.inr 0) (-1))
  set W : GL (Fin M ⊕ Fin 1) Λ := permGL (Equiv.swap (Sum.inl p) (Sum.inr 0))
  set L : GL (Fin M ⊕ Fin 1) Λ :=
    lowerGL (cp * ((M₀⁻¹ : GL (Fin M) Λ) : Matrix (Fin M) (Fin M) Λ))
  set B : GL (Fin M ⊕ Fin 1) Λ := blockGL M₀ (diagonalSignGL fun _ => u)
  have hR : R ∈ simpleGL (Fin M ⊕ Fin 1) :=
    mul_mem (blockGL_mem_simpleGL hQ (one_mem _)) (lowerGL_mem_simpleGL _)
  have hS : S ∈ simpleGL (Fin M ⊕ Fin 1) := diagonalSignGL_mem_simpleGL _
  have hW : W ∈ simpleGL (Fin M ⊕ Fin 1) := permGL_mem_simpleGL _
  have hL : L ∈ simpleGL (Fin M ⊕ Fin 1) := lowerGL_mem_simpleGL _
  have hB : B ∈ simpleGL (Fin M ⊕ Fin 1) :=
    blockGL_mem_simpleGL hM₀ (diagonalSignGL_mem_simpleGL _)
  set G : GL (Fin M ⊕ Fin 1) Λ := R * (S * (W * (L * B)))
  have hG : G ∈ simpleGL (Fin M ⊕ Fin 1) :=
    mul_mem hR (mul_mem hS (mul_mem hW (mul_mem hL hB)))
  set T₁₁ : Matrix (Fin M) (Fin M) Λ :=
    Matrix.of fun i j => if i = p then c p j else M₀.val i j with hT₁₁
  set T₁₂ : Matrix (Fin M) (Fin 1) Λ := Matrix.of fun i _ => if i = p then (ε : Λ) else 0 with hT₁₂
  set T₂₁ : Matrix (Fin 1) (Fin M) Λ := Matrix.of fun _ j => -(M₀.val p j) with hT₂₁
  set T : Matrix (Fin M ⊕ Fin 1) (Fin M ⊕ Fin 1) Λ := fromBlocks T₁₁ T₁₂ T₂₁ 0 with hT
  have hLB : (L * B).val = fromBlocks M₀.val 0 cp (Matrix.of fun _ _ => (ε : Λ)) := by
    have hd : (diagonalSignGL (fun _ => u) : GL (Fin 1) Λ).val =
        Matrix.of fun _ _ => (ε : Λ) := by
      refine Matrix.ext fun i j => ?_
      change diagonal (fun _ => ((u : ℤ) : Λ)) i j = _
      rw [Subsingleton.elim i j, diagonal_apply_eq, hu]
      rfl
    rw [Units.val_mul]
    change fromBlocks 1 0 (cp * ((M₀⁻¹ : GL (Fin M) Λ) : Matrix (Fin M) (Fin M) Λ)) 1 *
      (blockGL M₀ (diagonalSignGL fun _ => u)).val = _
    rw [val_blockGL, hd, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hSWLB : (S * (W * (L * B))).val = T := by
    refine Matrix.ext fun i j => ?_
    have hSv : S.val = diagonal fun x =>
        (((Pi.mulSingle (Sum.inr 0) (-1) : Fin M ⊕ Fin 1 → ℤˣ) x : ℤ) : Λ) := rfl
    have hWv : W.val = Equiv.Perm.permMatrix Λ (Equiv.swap (Sum.inl p) (Sum.inr 0)) := rfl
    rw [Units.val_mul, Units.val_mul, hSv, hWv, diagonal_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, hLB]
    rcases i with i | i
    · rw [Pi.mulSingle_eq_of_ne Sum.inl_ne_inr, Units.val_one, Int.cast_one, one_mul]
      by_cases hi : i = p
      · rw [hi, Equiv.swap_apply_left]
        rcases j with j | j <;> simp [hT, hT₁₁, hT₁₂, hcp]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi (Sum.inl_injective h)) Sum.inl_ne_inr]
        rcases j with j | j <;> simp [hT, hT₁₁, hT₁₂, hi]
    · rw [Subsingleton.elim i 0, Pi.mulSingle_eq_same, Equiv.swap_apply_right]
      rcases j with j | j <;> simp [hT, hT₂₁]
  have hG' : G.val = fromBlocks Q.val 0 row 1 * T := by
    have hR' : R.val = fromBlocks Q.val 0 row 1 := by
      change (blockGL Q 1).val * fromBlocks 1 0 row 1 = _
      rw [val_blockGL, Units.val_one, fromBlocks_multiply]
      simp
    change (R * (S * (W * (L * B)))).val = _
    rw [Units.val_mul, hR', hSWLB]
  set X₂ : Matrix (Fin M ⊕ Fin 1) (Fin M ⊕ Fin 1) Λ :=
    fromBlocks (F * X * F) col (-(ε • colᴴ)) (Matrix.of fun _ _ => X p p) with hX₂
  have Ddiag : D p p - ε • star (D p p) = X p p := by
    rw [hX]
    rfl
  have hD₂X : D₂ - ε • D₂ᴴ = X₂ := by
    rw [hD₂, hX₂, fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]
    congr 1
    · rw [← sub_eq_add_neg, hX]
      simp only [conjTranspose_mul, FH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
    · simp
    · simp
    · refine Matrix.ext fun i j => ?_
      rw [← sub_eq_add_neg]
      exact Ddiag
  set U := sigmaOn w k {Fin.castSucc p} * sumSU β (sigmaSU w k 1) with hU
  have hsum₁₁ : (blockMatrix (sumSU β (sigmaSU w k 1)).1).toBlocks₁₁.submatrix e e =
      fromBlocks a 0 0 0 := by
    have h := congrArg toBlocks₁₁ (val_sumSU β (sigmaSU w k 1))
    rw [blockSum, toBlocks_fromBlocks₁₁] at h
    exact h
  have hsum₂₁ : (blockMatrix (sumSU β (sigmaSU w k 1)).1).toBlocks₂₁.submatrix e e =
      fromBlocks c 0 0 (Matrix.of fun _ _ => (ε : Λ)) := by
    have h := congrArg toBlocks₂₁ (val_sumSU β (sigmaSU w k 1))
    rw [blockSum, toBlocks_fromBlocks₂₁] at h
    have hs : (sigmaSU w k 1).1.val.toBlocks₂₁ = Matrix.of fun _ _ => (ε : Λ) := by
      refine Matrix.ext fun i j => ?_
      change (ε • (1 : Matrix (Fin 1) (Fin 1) Λ)) i j = _
      rw [Matrix.smul_apply, Subsingleton.elim i j, one_apply_eq, zsmul_one]
      rfl
    rw [hs] at h
    exact h
  have hE : (planeIndicator w ({Fin.castSucc p} : Finset (Fin (M + 1)))).submatrix e e =
      fromBlocks E 0 0 0 := by
    have hl (x : Fin M) : e (Sum.inl x) = Fin.castSucc x := rfl
    have hr (x : Fin 1) : e (Sum.inr x) = Fin.last M := Fin.ext (by simp [e])
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [E, planeIndicator, diagonal_apply, hl, hr, Fin.castSucc_ne_last,
        (Fin.castSucc_ne_last _).symm, (Fin.castSucc_injective M).eq_iff]
  set E' := planeIndicator w ({Fin.castSucc p} : Finset (Fin (M + 1)))
  have h1 : (1 - E').submatrix e e = fromBlocks F 0 0 1 := by
    rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_one_equiv, hE, ← fromBlocks_one,
      sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [hF, sub_eq_add_neg]
  have hU₁₁ : (blockMatrix U.1).toBlocks₁₁.submatrix e e =
      fromBlocks (F * a + E * c) 0 0 0 := by
    have h : (blockMatrix U.1).toBlocks₁₁ =
        (1 - E') * (blockMatrix (sumSU β (sigmaSU w k 1)).1).toBlocks₁₁ +
          E' * (blockMatrix (sumSU β (sigmaSU w k 1)).1).toBlocks₂₁ := by
      change ((sigmaOn w k {Fin.castSucc p}).1.val *
        (sumSU β (sigmaSU w k 1)).1.val).toBlocks₁₁ = _
      conv_lhs => rw [val_sigmaOn, ← fromBlocks_toBlocks (sumSU β (sigmaSU w k 1)).1.val,
        fromBlocks_multiply, toBlocks_fromBlocks₁₁]
    rw [h, submatrix_add, Pi.add_apply, Pi.add_apply, ← submatrix_mul_equiv (e₂ := e),
      ← submatrix_mul_equiv (e₂ := e), h1, hE, hsum₁₁, hsum₂₁, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_add]
    simp
  have hU₂₁ : (blockMatrix U.1).toBlocks₂₁.submatrix e e =
      fromBlocks (ε • (E * a) + F * c) 0 0 (Matrix.of fun _ _ => (ε : Λ)) := by
    have h : (blockMatrix U.1).toBlocks₂₁ =
        (ε • E') * (blockMatrix (sumSU β (sigmaSU w k 1)).1).toBlocks₁₁ +
          (1 - E') * (blockMatrix (sumSU β (sigmaSU w k 1)).1).toBlocks₂₁ := by
      change ((sigmaOn w k {Fin.castSucc p}).1.val *
        (sumSU β (sigmaSU w k 1)).1.val).toBlocks₂₁ = _
      conv_lhs => rw [val_sigmaOn, ← fromBlocks_toBlocks (sumSU β (sigmaSU w k 1)).1.val,
        fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    have h2 : (ε • E').submatrix e e = fromBlocks (ε • E) 0 0 0 := by
      rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply, hE, fromBlocks_smul]
      simp only [smul_zero]
    rw [h, submatrix_add, Pi.add_apply, Pi.add_apply, ← submatrix_mul_equiv (e₂ := e),
      ← submatrix_mul_equiv (e₂ := e), h1, h2, hsum₁₁, hsum₂₁, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_add]
    simp [Matrix.mul_assoc]
  have Qmul {o : Type} (Y : Matrix (Fin M) o Λ) (i : Fin M) (j : o) :
      (Q.val * Y) i j = Y i j + v i * Y p j := by
    have h (x : Fin M) : Q.val i x * Y x j =
        (1 : Matrix (Fin M) (Fin M) Λ) i x * Y x j + if x = p then v i * Y x j else 0 := by
      rw [hQv, add_mul]
      split <;> simp
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp [one_apply]
  have rowmul {o : Type} (Y : Matrix (Fin M) o Λ) (i : Fin 1) (j : o) :
      (row * Y) i j = -(X p p) * Y p j := by
    have h (x : Fin M) : row i x * Y x j = if x = p then -(X p p) * Y x j else 0 := by
      change (if x = p then -(X p p) else 0) * Y x j = _
      split <;> simp
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite_eq']
    simp
  have Mentry (i j : Fin M) : M₀.val i j = a i j - ∑ x, X i x * c x j := by
    rw [hMβ]
    rfl
  have split (i j : Fin M) : ∑ x, X i x * c x j =
      X i p * c p j + ∑ x, X i x * (if x = p then 0 else c x j) := by
    have h (x : Fin M) : X i x * c x j =
        (if x = p then X i x * c x j else 0) + X i x * (if x = p then 0 else c x j) := by
      split <;> simp
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have skew (i j : Fin M) : X i j = -((ε : Λ) * star (X j i)) := by
    have h : X = -(ε • Xᴴ) := by
      rw [hX]
      simp only [conjTranspose_sub, conjTranspose_zsmul, conjTranspose_conjTranspose, smul_sub,
        smul_smul, εε, one_smul]
      abel
    have h' := congrFun (congrFun h i) j
    rwa [Matrix.neg_apply, Matrix.smul_apply, conjTranspose_apply, zsmul_eq_mul] at h'
  have Fmul {o : Type} (Y : Matrix (Fin M) o Λ) (i : Fin M) (j : o) :
      (F * Y) i j = if i = p then 0 else Y i j := by
    rw [Fdiag, diagonal_mul]
    split <;> simp
  have Emul {o : Type} (Y : Matrix (Fin M) o Λ) (i : Fin M) (j : o) :
      (E * Y) i j = if i = p then Y i j else 0 := by
    change (diagonal (fun x => if x ∈ ({p} : Finset (Fin M)) then (1 : Λ) else 0) * Y) i j = _
    rw [diagonal_mul]
    by_cases hi : i = p <;> simp [hi]
  have FXF (i x : Fin M) : (F * X * F) i x = if i = p ∨ x = p then 0 else X i x := by
    rw [Fdiag, mul_diagonal, diagonal_mul]
    by_cases hi : i = p <;> by_cases hx : x = p <;> simp [hi, hx]
  set Y : Matrix (Fin M) (Fin M) Λ := ε • (E * a) + F * c with hY
  have Yentry (x j : Fin M) : Y x j = if x = p then (ε : Λ) * a p j else c x j := by
    rw [hY, Matrix.add_apply, Matrix.smul_apply, Emul, Fmul, zsmul_eq_mul]
    by_cases hx : x = p <;> simp [hx]
  have b11 : Q.val * T₁₁ = F * a + E * c - F * X * F * Y := by
    refine Matrix.ext fun i j => ?_
    have hp : T₁₁ p j = c p j := by simp [hT₁₁]
    have hsum : (F * X * F * Y) i j =
        if i = p then 0 else ∑ x, X i x * (if x = p then 0 else c x j) := by
      rw [Matrix.mul_apply]
      split
      next hi => exact Finset.sum_eq_zero fun x _ => by rw [FXF]; simp [hi]
      next hi =>
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [FXF, Yentry]
        by_cases hx : x = p <;> simp [hi, hx]
    rw [Qmul, hp, Matrix.sub_apply, Matrix.add_apply, Fmul, Emul, hsum]
    by_cases hi : i = p
    · have hvp : v i = 0 := by simp [hv, hi]
      rw [hvp, zero_mul, add_zero, ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, zero_add,
        sub_zero, hi, hp]
    · have h1 : T₁₁ i j = M₀.val i j := by simp [hT₁₁, hi]
      have h2 : v i = X i p := by simp [hv, hi]
      rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, add_zero, h1, h2, Mentry, split i j]
      abel
  have b12 : Q.val * T₁₂ = -(col * Matrix.of fun _ _ : Fin 1 => (ε : Λ)) := by
    refine Matrix.ext fun i j => ?_
    have hp : T₁₂ p j = (ε : Λ) := by simp [hT₁₂]
    rw [Qmul, hp, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one]
    change (if i = p then (ε : Λ) else 0) + v i * (ε : Λ) =
      -((if i = p then -1 else -(X i p)) * (ε : Λ))
    by_cases hi : i = p <;> simp [hv, hi]
  have b21 : row * T₁₁ + T₂₁ = ε • colᴴ * Y := by
    refine Matrix.ext fun i j => ?_
    have hp : T₁₁ p j = c p j := by simp [hT₁₁]
    have h (x : Fin M) : (ε • colᴴ) i x * Y x j =
        (if x = p then -(a p j) else 0) + X p x * (if x = p then 0 else c x j) := by
      rw [Matrix.smul_apply, conjTranspose_apply, zsmul_eq_mul, Yentry]
      change (ε : Λ) * star (if x = p then -1 else -(X x p)) * _ = _
      by_cases hx : x = p
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, star_neg, star_one,
          mul_neg, mul_one, neg_mul, ← mul_assoc, εsq, one_mul, mul_zero, add_zero]
      · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, zero_add,
          star_neg, mul_neg, ← skew]
    rw [Matrix.add_apply, rowmul, hp, Matrix.mul_apply, Finset.sum_congr rfl fun x _ => h x,
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    change -(X p p) * c p j + -(M₀.val p j) = _
    rw [Mentry, split p j, ite_eq_left (Finset.mem_univ p), neg_mul]
    abel
  have b22 : row * T₁₂ = -((Matrix.of fun _ _ : Fin 1 => X p p) *
      Matrix.of fun _ _ : Fin 1 => (ε : Λ)) := by
    refine Matrix.ext fun i j => ?_
    have hp : T₁₂ p j = (ε : Λ) := by simp [hT₁₂]
    rw [rowmul, hp, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, neg_mul]
    rfl
  have key : G.val = fromBlocks (F * a + E * c) 0 0 0 -
      X₂ * fromBlocks Y 0 0 (Matrix.of fun _ _ => (ε : Λ)) := by
    rw [hG', hT, hX₂, fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, b11, b12,
      b21, b22, Matrix.neg_mul, neg_neg, ← sub_eq_add_neg, zero_sub]
  refine ⟨D₂.submatrix e.symm e.symm, reindexGL e G, reindexGL_mem_simpleGL e hG, ?_⟩
  have hD : D₂.submatrix e.symm e.symm - ε • (D₂.submatrix e.symm e.symm)ᴴ =
      X₂.submatrix e.symm e.symm := by
    rw [← hD₂X, conjTranspose_submatrix, submatrix_sub, submatrix_smul]
    rfl
  have back (A : Matrix (Fin (M + 1)) (Fin (M + 1)) Λ) :
      (A.submatrix e e).submatrix e.symm e.symm = A := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [← back (blockMatrix U.1).toBlocks₁₁, ← back (blockMatrix U.1).toBlocks₂₁, hU₁₁, hU₂₁, hD,
    val_reindexGL, key, submatrix_mul_equiv]
  rfl

theorem HasComplement.exists_normal_form {U : SU w k N} (h : HasComplement U) :
    ∃ t₁ ∈ TU w k N, ∃ t₂ ∈ TU w k N, ∃ t₃ ∈ TU w k N,
      U = t₁ * sigmaSU w k N * t₂ * (sigmaSU w k N)⁻¹ * t₃ := by
  obtain ⟨D, M, hM, hMU⟩ := h
  set ε := sign k with hε
  have εε : ε * ε = 1 := QuadraticQuotient.sign_mul_sign
  set t₁ : SU w k N := upperSU D with ht₁
  set V : SU w k N := t₁⁻¹ * U with hV
  have hinv : (t₁⁻¹).1.val = fromBlocks 1 (-(D - ε • Dᴴ)) 0 1 := by
    change (upperGL (D - sign k • Dᴴ))⁻¹.val = _
    rfl
  have hV₁₁ : (blockMatrix V.1).toBlocks₁₁ = M.val := by
    change ((t₁⁻¹).1.val * U.1.val).toBlocks₁₁ = _
    conv_lhs => rw [hinv, ← fromBlocks_toBlocks U.1.val, fromBlocks_multiply,
      toBlocks_fromBlocks₁₁]
    rw [Matrix.one_mul, Matrix.neg_mul, ← sub_eq_add_neg, hMU]
  have hV₂₁ : (blockMatrix V.1).toBlocks₂₁ = (blockMatrix U.1).toBlocks₂₁ := by
    change ((t₁⁻¹).1.val * U.1.val).toBlocks₂₁ = _
    conv_lhs => rw [hinv, ← fromBlocks_toBlocks U.1.val, fromBlocks_multiply,
      toBlocks_fromBlocks₂₁]
    rw [Matrix.zero_mul, zero_add, Matrix.one_mul]
  set c := (blockMatrix V.1).toBlocks₂₁ with hc
  set Mi : Matrix (Fin N) (Fin N) Λ := ((M⁻¹ : GL (Fin N) Λ) : Matrix (Fin N) (Fin N) Λ) with hMi
  obtain ⟨⟨χ, hχ⟩, -⟩ := exists_toBlocks_eq_sub V
  have hχ' : (M.val)ᴴ * c = χ - ε • χᴴ := by
    rw [← hV₁₁]
    exact hχ
  set F : Matrix (Fin N) (Fin N) Λ := Miᴴ * χ * Mi with hF
  have hZ : c * Mi = F - ε • Fᴴ := by
    have h1 : Miᴴ * (M.val)ᴴ = 1 := by
      rw [← conjTranspose_mul, hMi, M.mul_inv, conjTranspose_one]
    have h2 : c * Mi = Miᴴ * ((M.val)ᴴ * c) * Mi := by
      rw [← Matrix.mul_assoc Miᴴ, h1, Matrix.one_mul]
    rw [h2, hχ', hF]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  set t₂ : SU w k N := upperSU (ε • F) with ht₂
  set γ : SU w k N := sigmaSU w k N * t₂ * (sigmaSU w k N)⁻¹ with hγ
  have hγv : γ.1.val = fromBlocks 1 0 (c * Mi) 1 := by
    have h2 : ε • F - ε • (ε • F)ᴴ = ε • (c * Mi) := by
      rw [hZ, conjTranspose_zsmul, smul_sub]
    change fromBlocks 0 1 (ε • 1) 0 * fromBlocks 1 (ε • F - ε • (ε • F)ᴴ) 0 1 *
      fromBlocks 0 (ε • 1) 1 0 = _
    rw [h2, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
      zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, εε, one_smul, smul_zero]
  set t₃ : SU w k N := γ⁻¹ * V with ht₃
  have hγi : (γ⁻¹).1.val = fromBlocks 1 0 (-(c * Mi)) 1 := by
    have h : γ.1.val * fromBlocks 1 0 (-(c * Mi)) 1 = 1 := by
      rw [hγv, fromBlocks_multiply, ← fromBlocks_one]
      simp
    calc (γ⁻¹).1.val = (γ⁻¹).1.val * (γ.1.val * fromBlocks 1 0 (-(c * Mi)) 1) := by
          rw [h, Matrix.mul_one]
      _ = _ := by
          have h' : (γ⁻¹).1.val * γ.1.val = 1 := Units.inv_mul γ.1
          rw [← Matrix.mul_assoc, h', Matrix.one_mul]
  have ht₃TU : t₃ ∈ TU w k N := by
    have h11 : (blockMatrix t₃.1).toBlocks₁₁ = M.val := by
      change ((γ⁻¹).1.val * V.1.val).toBlocks₁₁ = _
      conv_lhs => rw [hγi, ← fromBlocks_toBlocks V.1.val, fromBlocks_multiply,
        toBlocks_fromBlocks₁₁]
      rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
      exact hV₁₁
    have h21 : (blockMatrix t₃.1).toBlocks₂₁ = 0 := by
      change ((γ⁻¹).1.val * V.1.val).toBlocks₂₁ = _
      conv_lhs => rw [hγi, ← fromBlocks_toBlocks V.1.val, fromBlocks_multiply,
        toBlocks_fromBlocks₂₁]
      have h : V.1.val.toBlocks₁₁ = M.val := hV₁₁
      have h' : V.1.val.toBlocks₂₁ = c := rfl
      rw [h, h', Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, hMi, M.inv_mul, Matrix.mul_one,
        neg_add_cancel]
    exact ⟨h21, M, hM, h11.symm⟩
  refine ⟨t₁, upperSU_mem_TU _, t₂, upperSU_mem_TU _, t₃, ht₃TU, ?_⟩
  have e : sigmaSU w k N * t₂ * (sigmaSU w k N)⁻¹ = γ := rfl
  calc U = t₁ * (γ * (γ⁻¹ * (t₁⁻¹ * U))) := by group
    _ = t₁ * sigmaSU w k N * t₂ * (sigmaSU w k N)⁻¹ * t₃ := by
        rw [← hV, ← ht₃, ← e]
        group

def HasStableComplement (U : SU w k N) : Prop :=
  ∃ (M : ℕ) (h : N ≤ M), HasComplement (padSU h U)

theorem hasStableComplement_one : HasStableComplement (1 : SU w k N) :=
  ⟨N, le_rfl, by
    rw [padSU_refl]
    exact hasComplement_one⟩

theorem embSU_mem_TU {M : ℕ} (h : N ≤ M) {t : SU w k N} (ht : t ∈ TU w k N) :
    embSU w k (Fin.castLEEmb h) t ∈ TU w k M := by
  have e : suInclusion w k h t = embSU w k (Fin.castLEEmb h) t := rfl
  rw [← e]
  obtain ⟨h0, A, hA, hAt⟩ := ht
  refine ⟨?_, extendGL (Fin.castLEEmb h) A, extendGL_mem_simpleGL _ hA, ?_⟩
  · refine Matrix.ext fun i j => ?_
    change extendMatrix ((Fin.castLEEmb h).sumMap (Fin.castLEEmb h)) t.1.val (Sum.inr i)
      (Sum.inl j) = 0
    by_cases hi : i ∈ Set.range (Fin.castLEEmb h)
    swap
    · rw [extendMatrix_apply_left, one_apply_ne Sum.inr_ne_inl]
      rintro ⟨a | a, ha⟩
      · exact Sum.inl_ne_inr ha
      · exact hi ⟨a, Sum.inr_injective ha⟩
    by_cases hj : j ∈ Set.range (Fin.castLEEmb h)
    swap
    · rw [extendMatrix_apply_right, one_apply_ne Sum.inr_ne_inl]
      rintro ⟨a | a, ha⟩
      · exact hj ⟨a, Sum.inl_injective ha⟩
      · exact Sum.inr_ne_inl ha
    obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl⟩ := hj
    change extendMatrix ((Fin.castLEEmb h).sumMap (Fin.castLEEmb h)) t.1.val
      (((Fin.castLEEmb h).sumMap (Fin.castLEEmb h)) (Sum.inr a))
      (((Fin.castLEEmb h).sumMap (Fin.castLEEmb h)) (Sum.inl b)) = 0
    rw [extendMatrix_apply]
    exact congrFun (congrFun h0 a) b
  · symm
    refine (Matrix.ext fun i j => ?_ :
      (blockMatrix (suInclusion w k h t).1).toBlocks₁₁ = extendMatrix (Fin.castLEEmb h) A.val)
    change extendMatrix ((Fin.castLEEmb h).sumMap (Fin.castLEEmb h)) t.1.val (Sum.inl i)
      (Sum.inl j) = extendMatrix (Fin.castLEEmb h) A.val i j
    by_cases hi : i ∈ Set.range (Fin.castLEEmb h)
    swap
    · rw [extendMatrix_apply_left _ _ hi, extendMatrix_apply_left]
      · simp [one_apply]
      · rintro ⟨a | a, ha⟩
        · exact hi ⟨a, Sum.inl_injective ha⟩
        · exact Sum.inr_ne_inl ha
    by_cases hj : j ∈ Set.range (Fin.castLEEmb h)
    swap
    · rw [extendMatrix_apply_right _ _ _ hj, extendMatrix_apply_right]
      · simp [one_apply]
      · rintro ⟨a | a, ha⟩
        · exact hj ⟨a, Sum.inl_injective ha⟩
        · exact Sum.inr_ne_inl ha
    obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl⟩ := hj
    change extendMatrix ((Fin.castLEEmb h).sumMap (Fin.castLEEmb h)) t.1.val
      (((Fin.castLEEmb h).sumMap (Fin.castLEEmb h)) (Sum.inl a))
      (((Fin.castLEEmb h).sumMap (Fin.castLEEmb h)) (Sum.inl b)) = _
    rw [extendMatrix_apply, extendMatrix_apply]
    exact (congrFun (congrFun hAt a) b).symm

theorem HasStableComplement.tu_mul {t U : SU w k N} (ht : t ∈ TU w k N)
    (h : HasStableComplement U) : HasStableComplement (t * U) := by
  obtain ⟨M, hNM, hc⟩ := h
  refine ⟨M, hNM, ?_⟩
  have e : padSU hNM (t * U) = embSU w k (Fin.castLEEmb hNM) t * padSU hNM U := by
    rw [padSU, padSU, map_mul, mul_assoc]
  rw [e]
  exact hc.tu_mul (embSU_mem_TU hNM ht)

theorem HasStableComplement.sigmaOn_mul {U : SU w k N} (h : HasStableComplement U) (p : Fin N) :
    HasStableComplement (sigmaOn w k {p} * U) := by
  obtain ⟨M, hNM, hc⟩ := h
  refine ⟨M + 1, hNM.trans (Nat.le_succ M), ?_⟩
  have e : padSU (hNM.trans (Nat.le_succ M)) (sigmaOn w k {p} * U) =
      sigmaOn w k {Fin.castSucc (Fin.castLE hNM p)} *
        sumSU (padSU hNM U) (sigmaSU w k 1) := by
    rw [sumSU_sigma_one, padSU_mul_sigmaOn]
    rfl
  rw [e]
  exact hc.surgery _

theorem sigmaOn_sq_mem_TU (p : Fin N) :
    sigmaOn w k {p} * sigmaOn w k {p} ∈ TU w k N := by
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, (u : ℤ) = sign k :=
    ⟨(-1) ^ k, by rw [sign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]⟩
  set E := planeIndicator w ({p} : Finset (Fin N))
  have EE : E * E = E := by rw [planeIndicator_mul, Finset.inter_self]
  have h : blockMatrix (sigmaOn w k {p} * sigmaOn w k {p}).1 =
      fromBlocks (1 - E + sign k • E) 0 0 (1 - E + sign k • E) := by
    change (sigmaOn w k {p}).1.val * (sigmaOn w k {p}).1.val = _
    rw [val_sigmaOn, fromBlocks_multiply]
    congr 1 <;>
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul, EE, E] <;>
      abel_nf
  have hd : 1 - E + sign k • E = (diagonalSignGL (Pi.mulSingle p u) :
      GL (Fin N) (OrientedGroupRing w)).val := by
    change _ = diagonal _
    refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      rw [one_apply_eq, diagonal_apply_eq]
      by_cases hi : i = p
      · rw [hi, Pi.mulSingle_eq_same, hu]
        simp [E, planeIndicator]
      · rw [Pi.mulSingle_eq_of_ne hi, Units.val_one, Int.cast_one]
        simp [E, planeIndicator, hi]
    · simp [E, planeIndicator, hij]
  refine ⟨?_, diagonalSignGL (Pi.mulSingle p u), diagonalSignGL_mem_simpleGL _, ?_⟩
  · rw [h, toBlocks_fromBlocks₂₁]
  · rw [h, toBlocks_fromBlocks₁₁, hd]

theorem hasStableComplement_of_mem_closure {x : SU w k N} (p : Fin N)
    (hx : x ∈ Subgroup.closure ((TU w k N : Set (SU w k N)) ∪ {sigmaOn w k {p}})) :
    HasStableComplement x := by
  induction hx using Subgroup.closure_induction_left with
  | one => exact hasStableComplement_one
  | mul_left g hg y _ ih =>
    rcases hg with hg | hg
    · exact ih.tu_mul hg
    · rw [Set.mem_singleton_iff.1 hg]
      exact ih.sigmaOn_mul p
  | inv_mul_cancel g hg y _ ih =>
    rcases hg with hg | hg
    · exact ih.tu_mul (inv_mem hg)
    · rw [Set.mem_singleton_iff.1 hg]
      set s := sigmaOn w k {p}
      have e : s⁻¹ * y = (s * s)⁻¹ * (s * y) := by group
      rw [e]
      exact (ih.sigmaOn_mul p).tu_mul (inv_mem (sigmaOn_sq_mem_TU p))

theorem exists_level_of_mem_RU (w : π →* ℤˣ) (k : ℕ) {x : StableSU w k} (hx : x ∈ RU w k) :
    ∃ K, 0 < K ∧ ∀ L (_ : K ≤ L) (p : Fin L), p.val = 0 → ∃ β : SU w k L,
      β ∈ Subgroup.closure ((TU w k L : Set (SU w k L)) ∪ {sigmaOn w k {p}}) ∧
        StableSU.of w k L β = x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨r, t, ht, rfl⟩ := Set.mem_iUnion.1 hx
      refine ⟨max r 1, by omega, fun L hL p _ => ?_⟩
      have hrL : r ≤ L := le_trans (le_max_left _ _) hL
      exact ⟨embSU w k (Fin.castLEEmb hrL) t,
        Subgroup.subset_closure (Or.inl (embSU_mem_TU hrL ht)),
        StableSU.of_embSU_castLE hrL t⟩
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨1, one_pos, fun L hL p hp => ?_⟩
      have e : embSU w k (Fin.castLEEmb hL) (sigma w k) = sigmaOn w k {p} := by
        have h : sigma w k = sigmaOn w k (Finset.univ : Finset (Fin 1)) := by
          rw [sigmaOn_univ]
          rfl
        have hs : (Finset.univ : Finset (Fin 1)).map (Fin.castLEEmb hL) = {p} := by
          rw [Finset.univ_unique, Finset.map_singleton]
          refine congrArg _ (Fin.ext ?_)
          simp [hp]
        rw [h, embSU_sigmaOn, hs]
      refine ⟨sigmaOn w k {p}, Subgroup.subset_closure (Or.inr rfl), ?_⟩
      rw [← e]
      exact StableSU.of_embSU_castLE hL _
  | one =>
    exact ⟨1, one_pos, fun L _ _ _ => ⟨1, one_mem _, map_one _⟩⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨K, hK, hx⟩ := ihx
    obtain ⟨K', -, hy⟩ := ihy
    refine ⟨max K K', by omega, fun L hL p hp => ?_⟩
    obtain ⟨β, hβ, hβx⟩ := hx L (le_trans (le_max_left _ _) hL) p hp
    obtain ⟨γ, hγ, hγy⟩ := hy L (le_trans (le_max_right _ _) hL) p hp
    exact ⟨β * γ, mul_mem hβ hγ, by rw [map_mul, hβx, hγy]⟩
  | inv x _ ih =>
    obtain ⟨K, hK, hx⟩ := ih
    refine ⟨K, hK, fun L hL p hp => ?_⟩
    obtain ⟨β, hβ, hβx⟩ := hx L hL p hp
    exact ⟨β⁻¹, inv_mem hβ, by rw [map_inv, hβx]⟩

theorem HasStableComplement.of_padSU {M : ℕ} (h : N ≤ M) {U : SU w k N}
    (hU : HasStableComplement (padSU h U)) : HasStableComplement U := by
  obtain ⟨K, hK, hc⟩ := hU
  rw [padSU_padSU] at hc
  exact ⟨K, h.trans hK, hc⟩

theorem HasStableComplement.sigmaOn_mul_finset {U : SU w k N} (h : HasStableComplement U)
    (S : Finset (Fin N)) : HasStableComplement (sigmaOn w k S * U) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sigmaOn_empty, one_mul]
    exact h
  | insert p S hp ih =>
    have e : sigmaOn w k (insert p S) = sigmaOn w k {p} * sigmaOn w k S := by
      rw [sigmaOn_mul_sigmaOn (Finset.disjoint_singleton_left.2 hp), Finset.insert_eq]
    rw [e, mul_assoc]
    exact ih.sigmaOn_mul p

theorem hasStableComplement_of_of_mem_RU {m : ℕ} (α : SU w k m)
    (h : StableSU.of w k m α ∈ RU w k) : HasStableComplement α := by
  obtain ⟨K, hK, hx⟩ := exists_level_of_mem_RU w k h
  set L := max K m
  have hKL : K ≤ L := le_max_left _ _
  have hmL : m ≤ L := le_max_right _ _
  have h0 : 0 < L := lt_of_lt_of_le hK hKL
  obtain ⟨β, hβ, hβα⟩ := hx L hKL ⟨0, h0⟩ rfl
  have heq : StableSU.of w k L β = StableSU.of w k L (embSU w k (Fin.castLEEmb hmL) α) := by
    rw [hβα, StableSU.of_embSU_castLE]
  obtain ⟨L', h₁, h₂, he⟩ := Quotient.exact heq
  change suInclusion w k h₁ β = suInclusion w k h₂ (embSU w k (Fin.castLEEmb hmL) α) at he
  obtain ⟨β', hβ', hβ'α⟩ := hx L' (hKL.trans h₁) ⟨0, lt_of_lt_of_le h0 h₁⟩ rfl
  have hgood : HasStableComplement β' := hasStableComplement_of_mem_closure _ hβ'
  have mono : suInclusion w k h₁ β ∈ Subgroup.closure
      ((TU w k L' : Set (SU w k L')) ∪ {sigmaOn w k {⟨0, lt_of_lt_of_le h0 h₁⟩}}) := by
    have hle : Subgroup.closure ((TU w k L : Set (SU w k L)) ∪ {sigmaOn w k {⟨0, h0⟩}}) ≤
        (Subgroup.closure ((TU w k L' : Set (SU w k L')) ∪
          {sigmaOn w k {⟨0, lt_of_lt_of_le h0 h₁⟩}})).comap (suInclusion w k h₁) := by
      refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ?_
      rcases hg with hg | hg
      · exact Or.inl (embSU_mem_TU h₁ hg)
      · refine Or.inr ?_
        rw [Set.mem_singleton_iff.1 hg]
        change embSU w k (Fin.castLEEmb h₁) (sigmaOn w k {⟨0, h0⟩}) =
          sigmaOn w k {⟨0, lt_of_lt_of_le h0 h₁⟩}
        rw [embSU_sigmaOn, Finset.map_singleton]
        rfl
    exact hle hβ
  have good := hasStableComplement_of_mem_closure _ mono
  rw [he] at good
  have e : suInclusion w k h₂ (embSU w k (Fin.castLEEmb hmL) α) =
      embSU w k (Fin.castLEEmb (hmL.trans h₂)) α := by
    change embSU w k (Fin.castLEEmb h₂) (embSU w k (Fin.castLEEmb hmL) α) = _
    rw [embSU_trans]
    rfl
  rw [e] at good
  have pad := good.sigmaOn_mul_finset (upperPlanes L' m)
  have e' : sigmaOn w k (upperPlanes L' m) * embSU w k (Fin.castLEEmb (hmL.trans h₂)) α =
      padSU (hmL.trans h₂) α := by
    refine (sigmaOn_commute_embSU _ (fun i hi => ?_) α).eq
    rw [mem_upperPlanes] at hi
    exact absurd i.isLt (not_lt.2 hi)
  rw [e'] at pad
  exact pad.of_padSU _

theorem exists_sumSU_sigmaSU_eq_of_mem_RU {m : ℕ} (α : SU w k m)
    (h : StableSU.of w k m α ∈ RU w k) :
    ∃ n, ∃ t₁ ∈ TU w k (m + n), ∃ t₂ ∈ TU w k (m + n), ∃ t₃ ∈ TU w k (m + n),
      sumSU α (sigmaSU w k n) =
        t₁ * sigmaSU w k (m + n) * t₂ * (sigmaSU w k (m + n))⁻¹ * t₃ := by
  obtain ⟨M, hmM, hc⟩ := hasStableComplement_of_of_mem_RU α h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmM
  rw [← sumSU_sigmaSU_eq_padSU] at hc
  exact ⟨n, hc.exists_normal_form⟩

end Novikov.Wall
