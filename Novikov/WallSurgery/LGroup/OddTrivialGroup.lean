module

public import Novikov.WallSurgery.LGroup.OddGroup
public import Novikov.WallSurgery.LGroup.TrivialGroup

@[expose] public section

noncomputable section

namespace Novikov.Wall

namespace OddTrivial

open Matrix
open scoped Matrix

variable {π : Type*} [Group π] [Subsingleton π] {w : π →* ℤˣ} {k r : ℕ}
  {S : Finset (Fin r)} {j p : Fin r}

def intMatrix (U : SU w k r) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ :=
  U.1.val.map (trivialRingEquiv w)

def intSigma (k r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ :=
  fromBlocks 0 1 (sign k • 1) 0

theorem intMatrix_mul (U V : SU w k r) : intMatrix (U * V) = intMatrix U * intMatrix V :=
  Matrix.map_mul (f := (trivialRingEquiv w : OrientedGroupRing w →+* ℤ))

theorem intMatrix_one : intMatrix (1 : SU w k r) = 1 :=
  Matrix.map_one _ (map_zero (trivialRingEquiv w)) (map_one (trivialRingEquiv w))

theorem map_map_symm (M : Matrix (Fin r) (Fin r) ℤ) :
    (M.map (trivialRingEquiv w).symm).map (trivialRingEquiv w) = M :=
  Matrix.ext fun _ _ => (trivialRingEquiv w).apply_symm_apply _

theorem map_smul_one (m : ℤ) :
    (m • (1 : Matrix (Fin r) (Fin r) (OrientedGroupRing w))).map (trivialRingEquiv w) =
      m • (1 : Matrix (Fin r) (Fin r) ℤ) := by
  refine Matrix.ext fun x y => ?_
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, map_zsmul, one_apply, one_apply,
    apply_ite (trivialRingEquiv w), map_one, map_zero]

theorem map_sigma :
    (fromBlocks 0 1 (sign k • 1) 0 :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (OrientedGroupRing w)).map (trivialRingEquiv w) =
      intSigma k r := by
  rw [fromBlocks_map, map_smul_one, Matrix.map_zero _ (map_zero (trivialRingEquiv w)),
    Matrix.map_one _ (map_zero (trivialRingEquiv w)) (map_one (trivialRingEquiv w))]
  rfl

theorem transpose_intMatrix_mul (U : SU w k r) :
    (intMatrix U)ᵀ * intSigma k r * intMatrix U = intSigma k r := by
  have h := congrArg (fun M => M.map (trivialRingEquiv w : OrientedGroupRing w →+* ℤ))
    (conjTranspose_mul_sigma_mul U)
  have hstar : (U.1.valᴴ).map (trivialRingEquiv w : OrientedGroupRing w →+* ℤ) =
      (intMatrix U)ᵀ :=
    Matrix.ext fun _ _ => congrArg (trivialRingEquiv w) (star_eq_self_of_subsingleton _)
  have hsigma : (sigmaGL w k r).val.map (trivialRingEquiv w : OrientedGroupRing w →+* ℤ) =
      intSigma k r := map_sigma
  simp only [Matrix.map_mul] at h
  rw [hstar, hsigma] at h
  exact h

theorem dotProduct_eq_of_intMatrix (U : SU w k r) (x : Fin r ⊕ Fin r) :
    ∃ s : ℤ, ((intMatrix U *ᵥ Pi.single x 1) ∘ Sum.inl) ⬝ᵥ
      ((intMatrix U *ᵥ Pi.single x 1) ∘ Sum.inr) = (1 - sign k) * s := by
  obtain ⟨⟨χ, h₁⟩, χ', h₂⟩ := exists_toBlocks_eq_sub U
  rw [mulVec_single_one]
  rcases x with j | j
  · refine ⟨trivialRingEquiv w (χ j j), ?_⟩
    have h := congrArg (fun M => trivialRingEquiv w (M j j)) h₁
    simp only [Matrix.mul_apply, conjTranspose_apply, star_eq_self_of_subsingleton,
      Matrix.sub_apply, Matrix.smul_apply, map_sum, map_mul, map_sub, map_zsmul] at h
    rw [sub_mul, one_mul, ← smul_eq_mul (sign k)]
    exact h
  · refine ⟨trivialRingEquiv w (χ' j j), ?_⟩
    have h := congrArg (fun M => trivialRingEquiv w (M j j)) h₂
    simp only [Matrix.mul_apply, conjTranspose_apply, star_eq_self_of_subsingleton,
      Matrix.sub_apply, Matrix.smul_apply, map_sum, map_mul, map_sub, map_zsmul] at h
    rw [sub_mul, one_mul, ← smul_eq_mul (sign k)]
    exact h

theorem dotProduct_intMatrix (U : SU w k r) (x y : Fin r ⊕ Fin r) :
    (intMatrix U *ᵥ Pi.single x 1) ⬝ᵥ (intSigma k r *ᵥ (intMatrix U *ᵥ Pi.single y 1)) =
      intSigma k r x y := by
  conv_rhs => rw [← transpose_intMatrix_mul U]
  rw [mulVec_single_one, mulVec_single_one, Matrix.mul_assoc, Matrix.mul_apply']
  rfl

theorem intSigma_mulVec (v : Fin r ⊕ Fin r → ℤ) :
    intSigma k r *ᵥ v = Sum.elim (v ∘ Sum.inr) (sign k • (v ∘ Sum.inl)) := by
  rw [intSigma, fromBlocks_mulVec, zero_mulVec, zero_mulVec, one_mulVec, smul_mulVec,
    one_mulVec, zero_add, add_zero]

theorem intSigma_mulVec_apply (U : SU w k r) {x : Fin r ⊕ Fin r}
    (hx : intMatrix U *ᵥ Pi.single x 1 = Pi.single x 1) (y : Fin r ⊕ Fin r) :
    (intSigma k r *ᵥ (intMatrix U *ᵥ Pi.single y 1)) x = intSigma k r x y := by
  have h := dotProduct_intMatrix U x y
  rwa [hx, single_one_dotProduct] at h

theorem exists_dotProduct_eq_one (U : SU w k r) (j : Fin r) :
    ∃ z : Fin r ⊕ Fin r → ℤ, z ⬝ᵥ (intMatrix U *ᵥ Pi.single (Sum.inl j) 1) = 1 := by
  refine ⟨intSigma k r *ᵥ (intMatrix U *ᵥ Pi.single (Sum.inr j) 1), ?_⟩
  rw [dotProduct_comm, dotProduct_intMatrix]
  simp [intSigma]

theorem single_inl_eq (i : Fin r) :
    (Pi.single (Sum.inl i) 1 : Fin r ⊕ Fin r → ℤ) =
      Sum.elim (Pi.single i 1 : Fin r → ℤ) (0 : Fin r → ℤ) := by
  refine funext fun x => ?_
  rcases x with x | x <;> simp [Pi.single_apply]

theorem single_inr_eq (i : Fin r) :
    (Pi.single (Sum.inr i) 1 : Fin r ⊕ Fin r → ℤ) =
      Sum.elim (0 : Fin r → ℤ) (Pi.single i 1 : Fin r → ℤ) := by
  refine funext fun x => ?_
  rcases x with x | x <;> simp [Pi.single_apply]

def IsSupported (S : Finset (Fin r)) (M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ) : Prop :=
  ∀ i ∉ S, M *ᵥ Sum.elim (Pi.single i 1 : Fin r → ℤ) (0 : Fin r → ℤ) =
      Sum.elim (Pi.single i 1 : Fin r → ℤ) (0 : Fin r → ℤ) ∧
    M *ᵥ Sum.elim (0 : Fin r → ℤ) (Pi.single i 1 : Fin r → ℤ) =
      Sum.elim (0 : Fin r → ℤ) (Pi.single i 1 : Fin r → ℤ)

theorem IsSupported.mul {M N : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ}
    (hM : IsSupported S M) (hN : IsSupported S N) : IsSupported S (M * N) := fun i hi =>
  ⟨by rw [← mulVec_mulVec, (hN i hi).1, (hM i hi).1],
    by rw [← mulVec_mulVec, (hN i hi).2, (hM i hi).2]⟩

theorem apply_eq_zero_of_isSupported {U : SU w k r} (hU : IsSupported S (intMatrix U))
    {y : Fin r ⊕ Fin r} (hy : Sum.elim id id y ∈ S) {i : Fin r} (hi : i ∉ S) :
    (intMatrix U *ᵥ Pi.single y 1) (Sum.inl i) = 0 ∧
      (intMatrix U *ᵥ Pi.single y 1) (Sum.inr i) = 0 := by
  have hne : i ≠ Sum.elim id id y := fun h => hi (h ▸ hy)
  have h₁ := intSigma_mulVec_apply U (x := Sum.inl i) (by rw [single_inl_eq]; exact (hU i hi).1) y
  have h₂ := intSigma_mulVec_apply U (x := Sum.inr i) (by rw [single_inr_eq]; exact (hU i hi).2) y
  have e₁ : intSigma k r (Sum.inl i) y = 0 := by
    rcases y with y | y
    · rfl
    · exact one_apply_ne hne
  have e₂ : intSigma k r (Sum.inr i) y = 0 := by
    rcases y with y | y
    · replace hne : i ≠ y := hne
      change (sign k • (1 : Matrix (Fin r) (Fin r) ℤ)) i y = 0
      rw [Matrix.smul_apply, one_apply_ne hne, smul_zero]
    · rfl
  rw [intSigma_mulVec, e₁] at h₁
  rw [intSigma_mulVec, e₂] at h₂
  have h₃ : sign k * (intMatrix U *ᵥ Pi.single y 1) (Sum.inl i) = 0 := h₂
  exact ⟨(mul_eq_zero.1 h₃).resolve_left (pow_ne_zero k (by decide)), h₁⟩

def IsMove (S : Finset (Fin r)) (T : SU w k r) : Prop :=
  StableSU.of w k r T ∈ RU w k ∧ IsSupported S (intMatrix T)

theorem isMove_one : IsMove S (1 : SU w k r) := by
  refine ⟨by rw [map_one]; exact one_mem _, fun i _ => ?_⟩
  rw [intMatrix_one, one_mulVec, one_mulVec]
  exact ⟨rfl, rfl⟩

theorem IsMove.mul {T T' : SU w k r} (h : IsMove S T) (h' : IsMove S T') : IsMove S (T * T') := by
  refine ⟨by rw [map_mul]; exact mul_mem h.1 h'.1, ?_⟩
  rw [intMatrix_mul]
  exact h.2.mul h'.2

theorem exists_move_hyperbolic (C D : Matrix (Fin r) (Fin r) ℤ) (h₁ : C * D = 1) (h₂ : D * C = 1)
    (hC : ∀ i ∉ S, C *ᵥ Pi.single i 1 = Pi.single i 1)
    (hD : ∀ i ∉ S, Dᵀ *ᵥ Pi.single i 1 = Pi.single i 1) :
    ∃ T : SU w k r, IsMove S T ∧ ∀ v : Fin r ⊕ Fin r → ℤ,
      intMatrix T *ᵥ v = Sum.elim (C *ᵥ (v ∘ Sum.inl)) (Dᵀ *ᵥ (v ∘ Sum.inr)) := by
  set g : ℤ →+* OrientedGroupRing w := ((trivialRingEquiv w).symm : ℤ →+* OrientedGroupRing w)
  have one : (1 : Matrix (Fin r) (Fin r) ℤ).map g = 1 := Matrix.map_one _ (map_zero g) (map_one g)
  let C' : GL (Fin r) (OrientedGroupRing w) :=
    ⟨C.map g, D.map g, by rw [← Matrix.map_mul, h₁, one], by rw [← Matrix.map_mul, h₂, one]⟩
  have hstar : (((star C')⁻¹ : GL (Fin r) (OrientedGroupRing w)) :
      Matrix (Fin r) (Fin r) (OrientedGroupRing w)) = Dᵀ.map g := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    have h : ((star C' : GL (Fin r) (OrientedGroupRing w)) :
        Matrix (Fin r) (Fin r) (OrientedGroupRing w)) = Cᵀ.map g := by
      rw [Units.coe_star]
      exact Matrix.ext fun _ _ => star_eq_self_of_subsingleton _
    rw [h, ← Matrix.map_mul, ← transpose_mul, h₂, transpose_one, one]
  have hC' : C' ∈ simpleGL (Fin r) := mem_simpleGL_of_subsingleton C'
  have hM : intMatrix (hyperbolicSU (k := k) hC') = fromBlocks C 0 0 Dᵀ := by
    change (hyperbolicGL C').val.map (trivialRingEquiv w) = _
    rw [hyperbolicGL, val_blockGL, hstar, fromBlocks_map,
      Matrix.map_zero _ (map_zero (trivialRingEquiv w))]
    change fromBlocks ((C.map (trivialRingEquiv w).symm).map (trivialRingEquiv w)) 0 0
      ((Dᵀ.map (trivialRingEquiv w).symm).map (trivialRingEquiv w)) = _
    rw [map_map_symm, map_map_symm]
  have act (v : Fin r ⊕ Fin r → ℤ) : intMatrix (hyperbolicSU (k := k) hC') *ᵥ v =
      Sum.elim (C *ᵥ (v ∘ Sum.inl)) (Dᵀ *ᵥ (v ∘ Sum.inr)) := by
    rw [hM, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  refine ⟨_, ⟨StableSU.of_TU_mem_RU (hyperbolicSU_mem_TU hC'), fun i hi => ⟨?_, ?_⟩⟩, act⟩
  · rw [act, Sum.elim_comp_inl, Sum.elim_comp_inr, hC i hi, mulVec_zero]
  · rw [act, Sum.elim_comp_inl, Sum.elim_comp_inr, hD i hi, mulVec_zero]

theorem exists_move_transvection (u t : Fin r → ℤ) (h : t ⬝ᵥ u = 0) (hu : ∀ i ∉ S, u i = 0)
    (ht : ∀ i ∉ S, t i = 0) :
    ∃ T : SU w k r, IsMove S T ∧ ∀ v : Fin r ⊕ Fin r → ℤ, intMatrix T *ᵥ v =
      Sum.elim (v ∘ Sum.inl + (t ⬝ᵥ (v ∘ Sum.inl)) • u)
        (v ∘ Sum.inr - (u ⬝ᵥ (v ∘ Sum.inr)) • t) := by
  have sq : vecMulVec u t * vecMulVec u t = 0 := by
    rw [vecMulVec_mul_vecMulVec, h]
    simp
  have left (x : Fin r → ℤ) : (1 + vecMulVec u t) *ᵥ x = x + (t ⬝ᵥ x) • u := by
    rw [add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have right (x : Fin r → ℤ) : (1 - vecMulVec u t)ᵀ *ᵥ x = x - (u ⬝ᵥ x) • t := by
    rw [transpose_sub, transpose_one, transpose_vecMulVec, sub_mulVec, one_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul]
  obtain ⟨T, hT, act⟩ := exists_move_hyperbolic (w := w) (k := k) (S := S) (1 + vecMulVec u t)
    (1 - vecMulVec u t)
    (by rw [add_mul, one_mul, mul_sub, mul_one, sq, sub_zero, sub_add_cancel])
    (by rw [sub_mul, one_mul, mul_add, mul_one, sq, add_zero, add_sub_cancel_right])
    (fun i hi => by rw [left, dotProduct_single_one, ht i hi, zero_smul, add_zero])
    (fun i hi => by rw [right, dotProduct_single_one, hu i hi, zero_smul, sub_zero])
  exact ⟨T, hT, fun v => by rw [act, left, right]⟩

theorem exists_move_upper (hj : j ∈ S) (b : Fin r → ℤ) (hb : ∀ i ∉ S, b i = 0) :
    ∃ T : SU w k r, IsMove S T ∧ ∀ v : Fin r ⊕ Fin r → ℤ, intMatrix T *ᵥ v =
      Sum.elim (v ∘ Sum.inl +
        (v (Sum.inr j) • b - (sign k * (b ⬝ᵥ (v ∘ Sum.inr))) • Pi.single j 1))
        (v ∘ Sum.inr) := by
  set E : Matrix (Fin r) (Fin r) ℤ := vecMulVec b (Pi.single j 1)
  set D : Matrix (Fin r) (Fin r) (OrientedGroupRing w) := E.map (trivialRingEquiv w).symm
  have hH : Dᴴ = Eᵀ.map (trivialRingEquiv w).symm :=
    Matrix.ext fun _ _ => star_eq_self_of_subsingleton _
  have hY : (D - sign k • Dᴴ).map (trivialRingEquiv w) = E - sign k • Eᵀ := by
    rw [hH]
    refine Matrix.ext fun x y => ?_
    change trivialRingEquiv w ((trivialRingEquiv w).symm (E x y) -
      sign k • (trivialRingEquiv w).symm (E y x)) = E x y - sign k • E y x
    rw [map_sub, map_zsmul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hM : intMatrix (upperSU (k := k) D) = fromBlocks 1 (E - sign k • Eᵀ) 0 1 := by
    change (fromBlocks 1 (D - sign k • Dᴴ) 0 1).map (trivialRingEquiv w) = _
    rw [fromBlocks_map, hY, Matrix.map_zero _ (map_zero (trivialRingEquiv w)),
      Matrix.map_one _ (map_zero (trivialRingEquiv w)) (map_one (trivialRingEquiv w))]
  have act (v : Fin r ⊕ Fin r → ℤ) : intMatrix (upperSU (k := k) D) *ᵥ v =
      Sum.elim (v ∘ Sum.inl +
        (v (Sum.inr j) • b - (sign k * (b ⬝ᵥ (v ∘ Sum.inr))) • Pi.single j 1))
        (v ∘ Sum.inr) := by
    rw [hM, fromBlocks_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_add, sub_mulVec,
      smul_mulVec, transpose_vecMulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      op_smul_eq_smul, single_one_dotProduct, smul_smul]
    rfl
  refine ⟨_, ⟨StableSU.of_TU_mem_RU (upperSU_mem_TU D), fun i hi => ⟨?_, ?_⟩⟩, act⟩
  · rw [act, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Pi.zero_apply, zero_smul,
      dotProduct_zero, mul_zero, zero_smul, sub_zero, add_zero]
  · have hij : j ≠ i := fun h => hi (h ▸ hj)
    rw [act, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Pi.single_eq_of_ne hij,
      zero_smul, dotProduct_single_one, hb i hi, mul_zero, zero_smul, sub_zero, add_zero]

theorem exists_move_lower (hj : j ∈ S) (b : Fin r → ℤ) (hb : ∀ i ∉ S, b i = 0) :
    ∃ T : SU w k r, IsMove S T ∧ ∀ v : Fin r ⊕ Fin r → ℤ, intMatrix T *ᵥ v =
      Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr +
        (v (Sum.inl j) • b - (sign k * (b ⬝ᵥ (v ∘ Sum.inl))) • Pi.single j 1)) := by
  obtain ⟨T, hT, hact⟩ := exists_move_upper (w := w) (k := k) hj (sign k • b)
    (fun i hi => by rw [Pi.smul_apply, hb i hi, smul_zero])
  have εε : sign k * sign k = 1 := QuadraticQuotient.sign_mul_sign
  have hσ : intMatrix (sigmaSU w k r) = intSigma k r := map_sigma
  have hσ' : intMatrix (sigmaSU w k r)⁻¹ = fromBlocks 0 (sign k • 1) 1 0 := by
    change (fromBlocks 0 (sign k • 1) 1 0 :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (OrientedGroupRing w)).map (trivialRingEquiv w) = _
    rw [fromBlocks_map, map_smul_one, Matrix.map_zero _ (map_zero (trivialRingEquiv w)),
      Matrix.map_one _ (map_zero (trivialRingEquiv w)) (map_one (trivialRingEquiv w))]
  have act (v : Fin r ⊕ Fin r → ℤ) :
      intMatrix (sigmaSU w k r * T * (sigmaSU w k r)⁻¹) *ᵥ v =
        Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr +
          (v (Sum.inl j) • b - (sign k * (b ⬝ᵥ (v ∘ Sum.inl))) • Pi.single j 1)) := by
    have inv : (fromBlocks 0 (sign k • 1) 1 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ) *ᵥ v =
        Sum.elim (sign k • (v ∘ Sum.inr)) (v ∘ Sum.inl) := by
      rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, one_mulVec, smul_mulVec, one_mulVec,
        zero_add, add_zero]
    have mid : intMatrix T *ᵥ Sum.elim (sign k • (v ∘ Sum.inr)) (v ∘ Sum.inl) =
        Sum.elim (sign k • (v ∘ Sum.inr) + (v (Sum.inl j) • sign k • b -
          (sign k * ((sign k • b) ⬝ᵥ (v ∘ Sum.inl))) • Pi.single j 1)) (v ∘ Sum.inl) := by
      rw [hact]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Function.comp_apply]
    rw [intMatrix_mul, intMatrix_mul, ← mulVec_mulVec, ← mulVec_mulVec, hσ', inv, mid, hσ,
      intSigma_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    refine funext fun i => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_dotProduct,
      Function.comp_apply]
    linear_combination (v (Sum.inr i) + v (Sum.inl j) * b i -
      sign k * (b ⬝ᵥ (v ∘ Sum.inl)) * (Pi.single j 1 : Fin r → ℤ) i) * εε
  refine ⟨_, ⟨?_, fun i hi => ⟨?_, ?_⟩⟩, act⟩
  · rw [map_mul, map_mul, map_inv]
    exact (RU_normal w k).conj_mem _ hT.1 _
  · have hij : j ≠ i := fun h => hi (h ▸ hj)
    rw [act, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Pi.single_eq_of_ne hij,
      zero_smul, dotProduct_single_one, hb i hi, mul_zero, zero_smul, sub_zero, add_zero]
  · rw [act, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Pi.zero_apply, zero_smul,
      dotProduct_zero, mul_zero, zero_smul, sub_zero, add_zero]

theorem exists_move_sigma (hp : p ∈ S) :
    ∃ T : SU w k r, IsMove S T ∧ ∀ v : Fin r ⊕ Fin r → ℤ, intMatrix T *ᵥ v =
      Sum.elim (Function.update (v ∘ Sum.inl) p (v (Sum.inr p)))
        (Function.update (v ∘ Sum.inr) p (sign k * v (Sum.inl p))) := by
  let f : Fin 1 ↪ Fin r := ⟨fun _ => p, fun _ _ _ => Subsingleton.elim _ _⟩
  set d : Fin r → OrientedGroupRing w := Function.update 1 p 0 with hd
  set e : Fin r → OrientedGroupRing w := Pi.single p 1 with he
  have hf (q : Fin r) (hq : q ≠ p) : q ∉ Set.range f := fun ⟨_, h⟩ => hq h.symm
  have out (x : Fin r ⊕ Fin r) (hx : x ∉ Set.range (f.sumMap f)) : Sum.elim id id x ≠ p := by
    rintro h
    rcases x with x | x
    · exact hx ⟨Sum.inl 0, congrArg Sum.inl (show p = x from h.symm)⟩
    · exact hx ⟨Sum.inr 0, congrArg Sum.inr (show p = x from h.symm)⟩
  have d1 (q : Fin r) (hq : q ≠ p) : d q = 1 := by rw [hd, Function.update_of_ne hq, Pi.one_apply]
  have e0 (q : Fin r) (hq : q ≠ p) : e q = 0 := by rw [he, Pi.single_eq_of_ne hq]
  have dl (x y : Fin r) (h : x ≠ p) :
      diagonal d x y = (1 : Matrix (Fin r) (Fin r) (OrientedGroupRing w)) x y := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [diagonal_apply_eq, one_apply_eq, d1 x h]
    · rw [diagonal_apply_ne _ hxy, one_apply_ne hxy]
  have dr (x y : Fin r) (h : y ≠ p) :
      diagonal d x y = (1 : Matrix (Fin r) (Fin r) (OrientedGroupRing w)) x y := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [diagonal_apply_eq, one_apply_eq, d1 x h]
    · rw [diagonal_apply_ne _ hxy, one_apply_ne hxy]
  have el (x y : Fin r) (h : x ≠ p) : diagonal e x y = 0 := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [diagonal_apply_eq, e0 x h]
    · rw [diagonal_apply_ne _ hxy]
  have er (x y : Fin r) (h : y ≠ p) : diagonal e x y = 0 := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [diagonal_apply_eq, e0 x h]
    · rw [diagonal_apply_ne _ hxy]
  have hB : extendMatrix (f.sumMap f) (sigmaSU w k 1).1.val =
      fromBlocks (diagonal d) (diagonal e) (sign k • diagonal e) (diagonal d) := by
    refine extendMatrix_eq_of _ _ _ (Matrix.ext fun a b => ?_) (fun x hx y => ?_)
      (fun x y hy => ?_)
    · change _ = (fromBlocks 0 1 (sign k • 1) 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1)
        (OrientedGroupRing w)) a b
      have fa (q : Fin 1) : f q = p := rfl
      rw [submatrix_apply]
      rcases a with a | a <;> rcases b with b | b <;> obtain rfl := Subsingleton.elim a b <;>
        simp only [Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.zero_apply, one_apply_eq, diagonal_apply_eq, fa, hd, he, Function.update_self,
          Pi.single_eq_same]
    · rw [← fromBlocks_one]
      have h := out x hx
      rcases x with x | x <;> rcases y with y | y <;> replace h : x ≠ p := h
      · exact dl x y h
      · exact el x y h
      · change sign k • diagonal e x y = 0
        rw [el x y h, smul_zero]
      · exact dl x y h
    · rw [← fromBlocks_one]
      have h := out y hy
      rcases x with x | x <;> rcases y with y | y <;> replace h : y ≠ p := h
      · exact dr x y h
      · exact er x y h
      · change sign k • diagonal e x y = 0
        rw [er x y h, smul_zero]
      · exact dr x y h
  have md : (diagonal d).map (trivialRingEquiv w) = diagonal (Function.update 1 p 0) := by
    rw [diagonal_map (map_zero (trivialRingEquiv w))]
    refine congrArg diagonal (funext fun q => ?_)
    by_cases hq : q = p
    · subst hq
      simp [hd]
    · simp [hd, hq]
  have me : (diagonal e).map (trivialRingEquiv w) = diagonal (Pi.single p 1) := by
    rw [diagonal_map (map_zero (trivialRingEquiv w))]
    refine congrArg diagonal (funext fun q => ?_)
    by_cases hq : q = p
    · subst hq
      simp [he]
    · simp [he, hq]
  have me' : (sign k • diagonal e).map (trivialRingEquiv w) =
      sign k • diagonal (Pi.single p 1) := by
    rw [← me]
    exact Matrix.ext fun _ _ => map_zsmul (trivialRingEquiv w) _ _
  have hM : intMatrix (embSU w k f (sigmaSU w k 1)) =
      fromBlocks (diagonal (Function.update 1 p 0)) (diagonal (Pi.single p 1))
        (sign k • diagonal (Pi.single p 1)) (diagonal (Function.update 1 p 0)) := by
    change (extendMatrix (f.sumMap f) (sigmaSU w k 1).1.val).map (trivialRingEquiv w) = _
    rw [hB, fromBlocks_map, md, me, me']
  have act (v : Fin r ⊕ Fin r → ℤ) : intMatrix (embSU w k f (sigmaSU w k 1)) *ᵥ v =
      Sum.elim (Function.update (v ∘ Sum.inl) p (v (Sum.inr p)))
        (Function.update (v ∘ Sum.inr) p (sign k * v (Sum.inl p))) := by
    rw [hM, fromBlocks_mulVec, smul_mulVec]
    congr 1 <;> refine funext fun q => ?_ <;>
      simp only [Pi.add_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul,
        Function.comp_apply] <;>
      by_cases hq : q = p
    · subst hq
      simp
    · simp [hq]
    · subst hq
      simp
    · simp [hq]
  refine ⟨_, ⟨(StableSU.of_embSU_mem_RU_iff_of f _).2 (of_sigmaSU_mem_RU 1),
    fun i hi => ⟨?_, ?_⟩⟩, act⟩
  · have hpi : p ≠ i := fun h => hi (h ▸ hp)
    rw [act, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply,
      Pi.single_eq_of_ne hpi, mul_zero]
    congr 1
    · exact Function.update_eq_self_iff.2 (Pi.single_eq_of_ne (M := fun _ : Fin r => ℤ) hpi 1).symm
    · exact Function.update_eq_self_iff.2 rfl
  · have hpi : p ≠ i := fun h => hi (h ▸ hp)
    rw [act, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply,
      Pi.single_eq_of_ne hpi, mul_zero]
    congr 1
    · exact Function.update_eq_self_iff.2 rfl
    · exact Function.update_eq_self_iff.2 (Pi.single_eq_of_ne (M := fun _ : Fin r => ℤ) hpi 1).symm

def Reduces (S : Finset (Fin r)) (j : Fin r) (U : SU w k r) : Prop :=
  ∃ T : SU w k r, IsMove S T ∧
    intMatrix (T * U) *ᵥ Pi.single (Sum.inl j) 1 = Pi.single (Sum.inl j) 1

theorem Reduces.of_move {U T : SU w k r} (hT : IsMove S T) (h : Reduces S j (T * U)) :
    Reduces S j U := by
  obtain ⟨T', hT', h'⟩ := h
  exact ⟨T' * T, hT'.mul hT, by rwa [mul_assoc]⟩

theorem IsMove.isSupported_mul {U T : SU w k r} (hT : IsMove S T)
    (hU : IsSupported S (intMatrix U)) : IsSupported S (intMatrix (T * U)) := by
  rw [intMatrix_mul]
  exact hT.2.mul hU

theorem reduces_of_unit (hj : j ∈ S) (hp : p ∈ S) (U : SU w k r) {m : ℤ} (hm : m = 1 ∨ m = -1)
    (hv : intMatrix U *ᵥ Pi.single (Sum.inl j) 1 = Sum.elim (Pi.single p m) 0) :
    Reduces S j U := by
  by_cases hpj : p = j
  · subst hpj
    rcases hm with rfl | rfl
    · exact ⟨1, isMove_one, by rw [one_mul, hv, single_inl_eq]⟩
    · set C : Matrix (Fin r) (Fin r) ℤ := diagonal (Function.update 1 p (-1)) with hC
      have sq : C * C = 1 := by
        rw [hC, diagonal_mul_diagonal, ← diagonal_one]
        refine congrArg diagonal (funext fun q => ?_)
        by_cases hq : q = p
        · subst hq
          simp
        · simp [hq]
      have fix : ∀ i ∉ S, C *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => by
        have hip : i ≠ p := fun h => hi (h ▸ hp)
        rw [hC, diagonal_mulVec_single, Function.update_of_ne hip, Pi.one_apply, one_mul]
      have tr : Cᵀ = C := diagonal_transpose _
      obtain ⟨T, hT, act⟩ := exists_move_hyperbolic (w := w) (k := k) C C sq sq fix
        (tr.symm ▸ fix)
      refine ⟨T, hT, ?_⟩
      rw [intMatrix_mul, ← mulVec_mulVec, hv, act, Sum.elim_comp_inl, Sum.elim_comp_inr,
        mulVec_zero, single_inl_eq, hC, diagonal_mulVec_single, Function.update_self,
        neg_mul_neg, one_mul]
  · have hjp : j ≠ p := Ne.symm hpj
    have mm : m * m = 1 := by rcases hm with rfl | rfl <;> rfl
    have zero (i q : Fin r) (hq : q ∈ S) (c : ℤ) (hi : i ∉ S) :
        (Pi.single q c : Fin r → ℤ) i = 0 :=
      Pi.single_eq_of_ne (fun h : i = q => hi (h ▸ hq)) _
    obtain ⟨T₁, h₁, act₁⟩ := exists_move_transvection (w := w) (k := k) (S := S)
      (Pi.single j m) (Pi.single p 1)
      (by rw [dotProduct_single, Pi.single_eq_of_ne hjp, zero_mul])
      (fun i hi => zero i j hj m hi) (fun i hi => zero i p hp 1 hi)
    obtain ⟨T₂, h₂, act₂⟩ := exists_move_transvection (w := w) (k := k) (S := S)
      (-Pi.single p m) (Pi.single j 1)
      (by rw [dotProduct_neg, dotProduct_single, Pi.single_eq_of_ne hjp.symm, zero_mul, neg_zero])
      (fun i hi => by rw [Pi.neg_apply, zero i p hp m hi, neg_zero])
      (fun i hi => zero i j hj 1 hi)
    have hv₁ : intMatrix T₁ *ᵥ Sum.elim (Pi.single p m : Fin r → ℤ) (0 : Fin r → ℤ) =
        Sum.elim (Pi.single p m + Pi.single j 1 : Fin r → ℤ) (0 : Fin r → ℤ) := by
      rw [act₁, Sum.elim_comp_inl, Sum.elim_comp_inr, single_one_dotProduct, Pi.single_eq_same,
        dotProduct_zero, zero_smul, sub_zero, ← Pi.single_smul, smul_eq_mul, mm]
    have hv₂ : intMatrix T₂ *ᵥ
        Sum.elim (Pi.single p m + Pi.single j 1 : Fin r → ℤ) (0 : Fin r → ℤ) =
        Sum.elim (Pi.single j 1 : Fin r → ℤ) (0 : Fin r → ℤ) := by
      rw [act₂, Sum.elim_comp_inl, Sum.elim_comp_inr, single_one_dotProduct, Pi.add_apply,
        Pi.single_eq_of_ne hjp, Pi.single_eq_same, zero_add, one_smul, dotProduct_zero, zero_smul,
        sub_zero, add_neg_cancel_comm]
    refine ⟨T₂ * T₁, h₂.mul h₁, ?_⟩
    rw [intMatrix_mul, intMatrix_mul, ← mulVec_mulVec, ← mulVec_mulVec, hv, hv₁, hv₂,
      single_inl_eq]

theorem exists_abs_sub_le (c : ℤ) {m : ℤ} (hm : m ≠ 0) : ∃ s : ℤ, |c - 2 * m * s| ≤ |m| := by
  have h : (0 : ℤ) < 2 * |m| := mul_pos two_pos (abs_pos.2 hm)
  refine ⟨m.sign * ((c + |m|) / (2 * |m|)), ?_⟩
  have h₁ : 2 * m * (m.sign * ((c + |m|) / (2 * |m|))) = 2 * |m| * ((c + |m|) / (2 * |m|)) := by
    rw [Int.abs_eq_natAbs, ← Int.mul_sign_self]
    ring
  have h₂ := Int.emod_def (c + |m|) (2 * |m|)
  have h₃ := Int.emod_nonneg (c + |m|) h.ne'
  have h₄ := Int.emod_lt_of_pos (c + |m|) h
  rw [h₁, abs_le]
  constructor <;> linarith

theorem natAbs_emod_lt_natAbs (x : ℤ) {m : ℤ} (hm : m ≠ 0) : (x % m).natAbs < m.natAbs := by
  have h₁ := Int.emod_nonneg x hm
  have h₂ := Int.emod_lt_abs x hm
  rw [Int.abs_eq_natAbs] at h₂
  omega

theorem reduces_of_single (hj : j ∈ S) (hp : p ∈ S) {n : ℕ}
    (ih : ∀ U : SU w k r, IsSupported S (intMatrix U) → ∀ q ∈ S, ∀ a c : Fin r → ℤ,
      intMatrix U *ᵥ Pi.single (Sum.inl j) 1 = Sum.elim a c → a q ≠ 0 → (a q).natAbs < n →
        Reduces S j U)
    (U : SU w k r) (hU : IsSupported S (intMatrix U)) {m : ℤ} (hm : m ≠ 0) (hn : m.natAbs = n)
    (c : Fin r → ℤ)
    (hv : intMatrix U *ᵥ Pi.single (Sum.inl j) 1 = Sum.elim (Pi.single p m) c) :
    Reduces S j U := by
  have hc0 (i : Fin r) (hi : i ∉ S) : c i = 0 := by
    have h := (apply_eq_zero_of_isSupported hU (y := Sum.inl j) hj hi).2
    rwa [hv] at h
  obtain ⟨s, hs⟩ := exists_abs_sub_le (c p) hm
  set b : Fin r → ℤ := Function.update (fun i => -(c i / m)) p (-s) with hb
  have hb0 (i : Fin r) (hi : i ∉ S) : b i = 0 := by
    have hip : i ≠ p := fun h => hi (h ▸ hp)
    rw [hb, Function.update_of_ne hip, hc0 i hi, Int.zero_ediv, neg_zero]
  obtain ⟨T₁, h₁, act₁⟩ := exists_move_lower (w := w) (k := k) hp b hb0
  set c' : Fin r → ℤ := c + (m • b - (sign k * (b p * m)) • Pi.single p 1) with hc'
  have hv₁ : intMatrix (T₁ * U) *ᵥ Pi.single (Sum.inl j) 1 = Sum.elim (Pi.single p m) c' := by
    rw [intMatrix_mul, ← mulVec_mulVec, hv, act₁, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_inl, Pi.single_eq_same, dotProduct_single]
  have hoff (i : Fin r) (hi : i ≠ p) : c' i = c i % m := by
    rw [hc', Int.emod_def]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi, hb,
      Function.update_of_ne hi]
    ring
  have hat : c' p = c p - (1 - sign k) * (m * s) := by
    rw [hc']
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hb,
      Function.update_self]
    ring
  have hU₁ := h₁.isSupported_mul hU
  refine Reduces.of_move h₁ ?_
  by_cases h : ∃ i, i ≠ p ∧ c' i ≠ 0
  · obtain ⟨i, hip, h0⟩ := h
    have hi : i ∈ S := by
      by_contra hi
      exact h0 (by rw [hoff i hip, hc0 i hi, Int.zero_emod])
    obtain ⟨T₂, h₂, act₂⟩ := exists_move_sigma (w := w) (k := k) hi
    refine Reduces.of_move h₂ (ih _ (h₂.isSupported_mul hU₁) i hi
      (Function.update (Pi.single p m) i (c' i))
      (Function.update c' i (sign k * (Pi.single p m : Fin r → ℤ) i)) ?_ ?_ ?_)
    · rw [intMatrix_mul, ← mulVec_mulVec, hv₁, act₂, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Sum.elim_inl, Sum.elim_inr]
    · rwa [Function.update_self]
    · rw [Function.update_self, hoff i hip, ← hn]
      exact natAbs_emod_lt_natAbs _ hm
  push Not at h
  have hc₂ : c' = Pi.single p (c' p) := by
    refine funext fun i => ?_
    by_cases hi : i = p
    · subst hi
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, h i hi]
  obtain ⟨χ, hχ⟩ := dotProduct_eq_of_intMatrix (T₁ * U) (Sum.inl j)
  rw [hv₁, Sum.elim_comp_inl, Sum.elim_comp_inr, single_dotProduct] at hχ
  obtain ⟨z, hz⟩ := exists_dotProduct_eq_one (T₁ * U) j
  have huni : z (Sum.inl p) * m + z (Sum.inr p) * c' p = 1 := by
    rw [hv₁, hc₂, ← Sum.elim_comp_inl_inr z, sumElim_dotProduct_sumElim, dotProduct_single,
      dotProduct_single] at hz
    exact hz
  by_cases h0 : c' p = 0
  · have hm1 : m = 1 ∨ m = -1 := by
      rw [h0, mul_zero, add_zero, mul_comm] at huni
      exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ huni)
    refine reduces_of_unit hj hp _ hm1 ?_
    rw [hv₁, hc₂, h0, Pi.single_zero]
  have hε : sign k = -1 := by
    refine (neg_one_pow_eq_or ℤ k).resolve_left fun h1 => ?_
    have h2 : sign k = 1 := h1
    rw [h2, sub_self, zero_mul] at hχ
    exact mul_ne_zero hm h0 hχ
  have hlt : |c' p| < |m| := by
    have hle : |c' p| ≤ |m| := by
      rw [hat, hε]
      convert hs using 2
      ring
    refine lt_of_le_of_ne hle fun heq => ?_
    have h2 : c' p = m ∨ c' p = -m := abs_eq_abs.1 heq
    have hm1 : m = 1 ∨ m = -1 := by
      refine Int.isUnit_iff.1 ?_
      rcases h2 with h2 | h2
      · refine IsUnit.of_mul_eq_one (z (Sum.inl p) + z (Sum.inr p)) ?_
        rw [h2] at huni
        rw [← huni]
        ring
      · refine IsUnit.of_mul_eq_one (z (Sum.inl p) - z (Sum.inr p)) ?_
        rw [h2] at huni
        rw [← huni]
        ring
    rw [hε] at hχ
    rcases hm1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> rw [h2] at hχ <;> omega
  obtain ⟨T₂, h₂, act₂⟩ := exists_move_sigma (w := w) (k := k) hp
  refine Reduces.of_move h₂ (ih _ (h₂.isSupported_mul hU₁) p hp
    (Function.update (Pi.single p m) p (c' p))
    (Function.update c' p (sign k * (Pi.single p m : Fin r → ℤ) p)) ?_ ?_ ?_)
  · rw [intMatrix_mul, ← mulVec_mulVec, hv₁, act₂, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_inl, Sum.elim_inr]
  · rwa [Function.update_self]
  · rw [Function.update_self, ← hn]
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hlt
    exact_mod_cast hlt

theorem reduces (hj : j ∈ S) (U : SU w k r) (hU : IsSupported S (intMatrix U)) :
    Reduces S j U := by
  have key : ∀ n : ℕ, ∀ U : SU w k r, IsSupported S (intMatrix U) → ∀ q ∈ S, ∀ a c : Fin r → ℤ,
      intMatrix U *ᵥ Pi.single (Sum.inl j) 1 = Sum.elim a c → a q ≠ 0 → (a q).natAbs = n →
        Reduces S j U := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro U hU p hp a c hv ha hn
      have ih' : ∀ U : SU w k r, IsSupported S (intMatrix U) → ∀ q ∈ S, ∀ a c : Fin r → ℤ,
          intMatrix U *ᵥ Pi.single (Sum.inl j) 1 = Sum.elim a c → a q ≠ 0 → (a q).natAbs < n →
            Reduces S j U :=
        fun U hU q hq a c hv h0 hlt => ih _ hlt U hU q hq a c hv h0 rfl
      have ha0 (i : Fin r) (hi : i ∉ S) : a i = 0 := by
        have h := (apply_eq_zero_of_isSupported hU (y := Sum.inl j) hj hi).1
        rwa [hv] at h
      by_cases hdvd : ∀ i ∈ S, a p ∣ a i
      · set z : Fin r → ℤ := fun i => if i = p then 0 else a i / a p with hz
        obtain ⟨T₁, h₁, act₁⟩ := exists_move_transvection (w := w) (k := k) (S := S) z
          (-Pi.single p 1)
          (by rw [neg_dotProduct, single_one_dotProduct, hz]; simp)
          (fun i hi => by simp [hz, ha0 i hi])
          (fun i hi => by
            have hip : i ≠ p := fun h => hi (h ▸ hp)
            rw [Pi.neg_apply, Pi.single_eq_of_ne hip, neg_zero])
        have ha₁ : a + ((-Pi.single p 1) ⬝ᵥ a) • z = Pi.single p (a p) := by
          rw [neg_dotProduct, single_one_dotProduct]
          refine funext fun i => ?_
          by_cases hip : i = p
          · subst hip
            simp [hz]
          rw [Pi.single_eq_of_ne hip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          simp only [hz, ite_eq_right hip]
          by_cases hi : i ∈ S
          · rw [neg_mul, Int.mul_ediv_cancel' (hdvd i hi), add_neg_cancel]
          · rw [ha0 i hi, Int.zero_ediv, mul_zero, add_zero]
        refine Reduces.of_move h₁ (reduces_of_single hj hp ih' _ (h₁.isSupported_mul hU) ha hn
          (c - (z ⬝ᵥ c) • -Pi.single p 1) ?_)
        rw [intMatrix_mul, ← mulVec_mulVec, hv, act₁, Sum.elim_comp_inl, Sum.elim_comp_inr, ha₁]
      · push Not at hdvd
        obtain ⟨i, hi, hnd⟩ := hdvd
        have hip : i ≠ p := by
          rintro rfl
          exact hnd dvd_rfl
        obtain ⟨T₁, h₁, act₁⟩ := exists_move_transvection (w := w) (k := k) (S := S)
          (Pi.single i 1) (Pi.single p (-(a i / a p)))
          (by rw [dotProduct_single_one, Pi.single_eq_of_ne hip])
          (fun q hq => Pi.single_eq_of_ne (fun h : q = i => hq (h ▸ hi)) _)
          (fun q hq => Pi.single_eq_of_ne (fun h : q = p => hq (h ▸ hp)) _)
        have val : (a + (Pi.single p (-(a i / a p)) ⬝ᵥ a) • (Pi.single i 1 : Fin r → ℤ)) i =
            a i % a p := by
          rw [single_dotProduct, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one, Int.emod_def]
          ring
        refine Reduces.of_move h₁ (ih' _ (h₁.isSupported_mul hU) i hi
          (a + (Pi.single p (-(a i / a p)) ⬝ᵥ a) • (Pi.single i 1 : Fin r → ℤ))
          (c - ((Pi.single i 1 : Fin r → ℤ) ⬝ᵥ c) • Pi.single p (-(a i / a p))) ?_ ?_ ?_)
        · rw [intMatrix_mul, ← mulVec_mulVec, hv, act₁, Sum.elim_comp_inl, Sum.elim_comp_inr]
        · rw [val]
          exact fun h => hnd (Int.dvd_of_emod_eq_zero h)
        · rw [val, ← hn]
          exact natAbs_emod_lt_natAbs _ ha
  set v := intMatrix U *ᵥ Pi.single (Sum.inl j) 1 with hv
  have hv' : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := (Sum.elim_comp_inl_inr v).symm
  by_cases h : ∃ q ∈ S, v (Sum.inl q) ≠ 0
  · obtain ⟨q, hq, h0⟩ := h
    exact key _ U hU q hq (v ∘ Sum.inl) (v ∘ Sum.inr) hv' h0 rfl
  push Not at h
  have ha : v ∘ Sum.inl = 0 := by
    refine funext fun i => ?_
    by_cases hi : i ∈ S
    · exact h i hi
    · exact (apply_eq_zero_of_isSupported hU (y := Sum.inl j) hj hi).1
  have hc : v ∘ Sum.inr ≠ 0 := by
    intro hc
    obtain ⟨z, hz⟩ := exists_dotProduct_eq_one U j
    rw [← hv, hv', ha, hc, Sum.elim_zero_zero, dotProduct_zero] at hz
    exact zero_ne_one hz
  obtain ⟨i, h0⟩ := Function.ne_iff.1 hc
  have hi : i ∈ S := by
    by_contra hi
    exact h0 (apply_eq_zero_of_isSupported hU (y := Sum.inl j) hj hi).2
  obtain ⟨T, hT, act⟩ := exists_move_sigma (w := w) (k := k) hi
  refine Reduces.of_move hT (key _ _ (hT.isSupported_mul hU) i hi
    (Function.update (v ∘ Sum.inl) i (v (Sum.inr i)))
    (Function.update (v ∘ Sum.inr) i (sign k * v (Sum.inl i))) ?_ ?_ rfl)
  · rw [intMatrix_mul, ← mulVec_mulVec, ← hv, act]
  · rwa [Function.update_self]

theorem exists_move_mulVec_inr (hj : j ∈ S) (U : SU w k r) (hU : IsSupported S (intMatrix U))
    (h : intMatrix U *ᵥ Pi.single (Sum.inl j) 1 = Pi.single (Sum.inl j) 1) :
    ∃ T : SU w k r, IsMove S T ∧
      intMatrix (T * U) *ᵥ Pi.single (Sum.inl j) 1 = Pi.single (Sum.inl j) 1 ∧
      intMatrix (T * U) *ᵥ Pi.single (Sum.inr j) 1 = Pi.single (Sum.inr j) 1 := by
  set v := intMatrix U *ᵥ Pi.single (Sum.inr j) 1 with hv
  set a := v ∘ Sum.inl with ha
  set c := v ∘ Sum.inr with hc
  have hcj : c j = 1 := by
    have h' := intSigma_mulVec_apply U h (Sum.inr j)
    rw [intSigma_mulVec, ← hv] at h'
    refine h'.trans ?_
    exact one_apply_eq j
  have hc0 (i : Fin r) (hi : i ∉ S) : c i = 0 :=
    (apply_eq_zero_of_isSupported hU (y := Sum.inr j) hj hi).2
  set t : Fin r → ℤ := Function.update c j 0 with ht
  have htj : t j = 0 := by rw [ht, Function.update_self]
  obtain ⟨T₁, h₁, act₁⟩ := exists_move_transvection (w := w) (k := k) (S := S) (Pi.single j 1) t
    (by rw [dotProduct_single_one, htj])
    (fun i hi => Pi.single_eq_of_ne (fun h : i = j => hi (h ▸ hj)) _)
    (fun i hi => by
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [ht, Function.update_of_ne hij, hc0 i hi])
  have hU₁ := h₁.isSupported_mul hU
  have fix₁ : intMatrix (T₁ * U) *ᵥ Pi.single (Sum.inl j) 1 = Pi.single (Sum.inl j) 1 := by
    rw [intMatrix_mul, ← mulVec_mulVec, h, single_inl_eq, act₁, Sum.elim_comp_inl,
      Sum.elim_comp_inr, dotProduct_single_one, htj, zero_smul, add_zero, dotProduct_zero,
      zero_smul, sub_zero]
  set a' : Fin r → ℤ := a + (t ⬝ᵥ a) • Pi.single j 1 with ha'
  have hv₁ : intMatrix (T₁ * U) *ᵥ Pi.single (Sum.inr j) 1 = Sum.elim a' (Pi.single j 1) := by
    rw [intMatrix_mul, ← mulVec_mulVec, ← hv, act₁, ← ha, ← hc, single_one_dotProduct, hcj,
      one_smul]
    congr 1
    refine funext fun i => ?_
    by_cases hij : i = j
    · subst hij
      rw [Pi.sub_apply, htj, hcj, sub_zero, Pi.single_eq_same]
    · rw [Pi.sub_apply, ht, Function.update_of_ne hij, sub_self, Pi.single_eq_of_ne hij]
  obtain ⟨s, hs⟩ := dotProduct_eq_of_intMatrix (T₁ * U) (Sum.inr j)
  rw [hv₁, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_single_one] at hs
  have ha'0 (i : Fin r) (hi : i ∉ S) : a' i = 0 := by
    have h := (apply_eq_zero_of_isSupported hU₁ (y := Sum.inr j) hj hi).1
    rwa [hv₁] at h
  set b : Fin r → ℤ := Function.update (-a') j (-s) with hb
  obtain ⟨T₂, h₂, act₂⟩ := exists_move_upper (w := w) (k := k) hj b (fun i hi => by
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    rw [hb, Function.update_of_ne hij, Pi.neg_apply, ha'0 i hi, neg_zero])
  refine ⟨T₂ * T₁, h₂.mul h₁, ?_, ?_⟩
  · rw [mul_assoc, intMatrix_mul, ← mulVec_mulVec, fix₁, single_inl_eq, act₂, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Sum.elim_inr, Pi.zero_apply, zero_smul, dotProduct_zero, mul_zero,
      zero_smul, sub_zero, add_zero]
  · rw [mul_assoc, intMatrix_mul, ← mulVec_mulVec, hv₁, act₂, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Sum.elim_inr, Pi.single_eq_same, one_smul, dotProduct_single_one,
      single_inr_eq]
    congr 1
    refine funext fun i => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hb,
        Function.update_self, Pi.zero_apply]
      rw [hs]
      ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij,
        hb, Function.update_of_ne hij, Pi.neg_apply, Pi.zero_apply]
      ring

theorem of_mem_RU (S : Finset (Fin r)) :
    ∀ U : SU w k r, IsSupported S (intMatrix U) → StableSU.of w k r U ∈ RU w k := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro U hU
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · have h : intMatrix U = 1 := by
        refine Matrix.ext fun x y => ?_
        have h : intMatrix U *ᵥ Pi.single y 1 = Pi.single y 1 := by
          rcases y with y | y
          · rw [single_inl_eq]
            exact (hU y (Finset.notMem_empty _)).1
          · rw [single_inr_eq]
            exact (hU y (Finset.notMem_empty _)).2
        have h' := congrFun h x
        rw [mulVec_single_one] at h'
        rw [one_apply, ← Pi.single_apply]
        exact h'
      have hU1 : U = 1 := by
        refine Subtype.ext (Units.ext (Matrix.ext fun x y => (trivialRingEquiv w).injective ?_))
        exact (congrFun (congrFun h x) y).trans
          (congrFun (congrFun (intMatrix_one (w := w) (k := k) (r := r)) x) y).symm
      rw [hU1, map_one]
      exact one_mem _
    · obtain ⟨T, hT, h₁⟩ := reduces hj U hU
      obtain ⟨T', hT', h₂, h₃⟩ := exists_move_mulVec_inr hj (T * U) (hT.isSupported_mul hU) h₁
      have h := ih (S.erase j) (Finset.erase_ssubset hj) (T' * (T * U)) fun i hi => by
        by_cases hij : i = j
        · subst hij
          rw [← single_inl_eq, ← single_inr_eq]
          exact ⟨h₂, h₃⟩
        · exact hT'.isSupported_mul (hT.isSupported_mul hU) i fun h =>
            hi (Finset.mem_erase.2 ⟨hij, h⟩)
      rw [← mul_assoc, map_mul] at h
      exact ((RU w k).mul_mem_cancel_left (hT'.mul hT).1).1 h

end OddTrivial

variable {π : Type*} [Group π] [Subsingleton π] {w : π →* ℤˣ} {k : ℕ}

instance : Subsingleton (OddLGroup w k) := by
  have h : ∀ x : StableSU w k ⧸ RU w k, x = 1 := fun x => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨r, U, rfl⟩ := StableSU.exists_of y
    exact (QuotientGroup.eq_one_iff _).2 (OddTrivial.of_mem_RU Finset.univ U fun i hi =>
      absurd (Finset.mem_univ i) hi)
  exact ⟨fun x y => Additive.toMul.injective ((h _).trans (h _).symm)⟩

end Novikov.Wall
