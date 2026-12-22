module

public import Novikov.SerreClass.Element.BundleClass
public import Novikov.SerreClass.PlaneStable
public import Novikov.SerreClass.Projection.Stabilize
public import Novikov.HomotopySphere.Framed.Obstruction.Complement

@[expose] public section

noncomputable section

open Set Function Matrix CategoryTheory Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Topology

namespace Novikov.HomotopySphere.EvenSurgery.Closing

def stack {N a b : ℕ} (A : Matrix (Fin a) (Fin N) ℝ) (B : Matrix (Fin b) (Fin N) ℝ) :
    Matrix (Fin (a + b)) (Fin N) ℝ :=
  (fromRows A B).submatrix finSumFinEquiv.symm id

theorem stack_transpose_mul_stack {N N' a b : ℕ} (A : Matrix (Fin a) (Fin N) ℝ)
    (B : Matrix (Fin b) (Fin N) ℝ) (C : Matrix (Fin a) (Fin N') ℝ)
    (D : Matrix (Fin b) (Fin N') ℝ) : (stack A B)ᵀ * stack C D = Aᵀ * C + Bᵀ * D := by
  unfold stack
  rw [transpose_submatrix, submatrix_mul_equiv, transpose_fromRows, fromCols_mul_fromRows,
    submatrix_id_id]

theorem stack_mul {N N' a b : ℕ} (A : Matrix (Fin a) (Fin N) ℝ) (B : Matrix (Fin b) (Fin N) ℝ)
    (G : Matrix (Fin N) (Fin N') ℝ) : stack A B * G = stack (A * G) (B * G) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  unfold stack
  change ∑ l, (fromRows A B) (finSumFinEquiv.symm (finSumFinEquiv x)) l * G l j =
    fromRows (A * G) (B * G) (finSumFinEquiv.symm (finSumFinEquiv x)) j
  rw [Equiv.symm_apply_apply]
  rcases x with x | x <;> rfl

theorem continuous_stack {X : Type*} [TopologicalSpace X] {N a b : ℕ}
    {A : X → Matrix (Fin a) (Fin N) ℝ} {B : X → Matrix (Fin b) (Fin N) ℝ} (hA : Continuous A)
    (hB : Continuous B) : Continuous fun x => stack (A x) (B x) := by
  refine continuous_matrix fun i j => ?_
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  rcases x with x | x
  · have e : (fun p => stack (A p) (B p) (finSumFinEquiv (Sum.inl x)) j) =
        fun p => A p x j := funext fun p => by
      change fromRows (A p) (B p) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x))) j = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [e]
    exact hA.matrix_elem x j
  · have e : (fun p => stack (A p) (B p) (finSumFinEquiv (Sum.inr x)) j) =
        fun p => B p x j := funext fun p => by
      change fromRows (A p) (B p) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr x))) j = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [e]
    exact hB.matrix_elem x j

theorem stack_mulVec {N a b : ℕ} (A : Matrix (Fin a) (Fin N) ℝ) (B : Matrix (Fin b) (Fin N) ℝ)
    (z : Fin N → ℝ) : stack A B *ᵥ z = Fin.append (A *ᵥ z) (B *ᵥ z) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    change (fromRows A B (finSumFinEquiv.symm (Fin.castAdd b i))) ⬝ᵥ z = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [Fin.append_right]
    change (fromRows A B (finSumFinEquiv.symm (Fin.natAdd a i))) ⬝ᵥ z = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl

theorem injective_of_orthonormal {N a : ℕ} {A : Matrix (Fin a) (Fin N) ℝ} (hA : Aᵀ * A = 1) :
    Function.Injective A.mulVec := fun x y h => by
  have := congrArg (Aᵀ *ᵥ ·) h
  change Aᵀ *ᵥ (A *ᵥ x) = Aᵀ *ᵥ (A *ᵥ y) at this
  rwa [mulVec_mulVec, mulVec_mulVec, hA, one_mulVec, one_mulVec] at this

theorem injective_stack_left {N a b : ℕ} {A : Matrix (Fin a) (Fin N) ℝ}
    (B : Matrix (Fin b) (Fin N) ℝ) (hA : Aᵀ * A = 1) {s t : ℝ} (hs : s ≠ 0) :
    Function.Injective (stack (s • A) (t • B)).mulVec := fun x y h => by
  have key (z : Fin N → ℝ) : (stack (s • A) (t • B) *ᵥ z) ∘ Fin.castAdd b = s • (A *ᵥ z) := by
    funext i
    rw [Function.comp_apply, stack_mulVec, Fin.append_left, smul_mulVec]
  have e := (key x).symm.trans ((congrArg (· ∘ Fin.castAdd b) h).trans (key y))
  exact injective_of_orthonormal hA (smul_right_injective _ hs e)

theorem injective_stack_right {N a b : ℕ} (A : Matrix (Fin a) (Fin N) ℝ)
    {B : Matrix (Fin b) (Fin N) ℝ} (hB : Bᵀ * B = 1) {s t : ℝ} (ht : t ≠ 0) :
    Function.Injective (stack (s • A) (t • B)).mulVec := fun x y h => by
  have key (z : Fin N → ℝ) : (stack (s • A) (t • B) *ᵥ z) ∘ Fin.natAdd a = t • (B *ᵥ z) := by
    funext i
    rw [Function.comp_apply, stack_mulVec, Fin.append_right, smul_mulVec]
  have e := (key x).symm.trans ((congrArg (· ∘ Fin.natAdd a) h).trans (key y))
  exact injective_of_orthonormal hB (smul_right_injective _ ht e)

theorem planeOperator_orientedComplement {q k r : ℕ} (h : r + k = q) (hk : 0 < k)
    {B : Matrix (Fin q) (Fin r) ℝ} (hB : Bᵀ * B = 1) (hi : Function.Injective B.mulVec) :
    planeOperator true (orientedComplement h hk B hi) = 1 - B * Bᵀ := by
  obtain ⟨A, hA⟩ := exists_isOrientedComplement h hk hi
  rw [orientedComplement_eq h hk hi hA, planeOperator_true, eq_sub_iff_add_eq, add_comm]
  set J := fromCols B A.1 with hJ
  have gram : Jᵀ * J = 1 := by
    have zero : A.1ᵀ * B = 0 := by
      have := congrArg Matrix.transpose hA.orthogonal
      rwa [transpose_mul, transpose_transpose, transpose_zero] at this
    rw [hJ, transpose_fromCols, fromRows_mul_fromCols, hB, hA.orthogonal, zero, A.2,
      fromBlocks_one]
  have other : J * Jᵀ = 1 :=
    (mul_eq_one_comm_of_equiv (finSumFinEquiv.trans (finCongr h))).mp
      (by exact gram) 
  rwa [hJ, transpose_fromCols, fromCols_mul_fromRows] at other

variable (c : ∀ j : ℕ, LinearStableCochain (4 * (j + 1)))

theorem total_const {X : Type} [TopologicalSpace X] {q k : ℕ} (h : k ≤ q)
    (P : OrientedPlane q k) : total c h (ContinuousMap.const X P) = 1 := by
  refine PowerSeries.ext fun a => ?_
  rw [PowerSeries.coeff_one]
  cases a with
  | zero => rw [coeff_total_zero, ite_eq_left rfl]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j), coeff_total_succ]
    have z : planeClass c h (ContinuousMap.const X P) j = 0 :=
      cohomologyMap_const (X := X) P (4 * (j + 1)) (by omega) _
    rw [z, evenClass_of _ (n := 2 * (j + 1)) (by omega)]
    have t : ∀ (d : ℕ) (e : 4 * (j + 1) = d),
        (e ▸ (0 : rationalCohomology (TopCat.of X) (4 * (j + 1)))) =
          (0 : rationalCohomology (TopCat.of X) d) := by
      rintro d rfl
      rfl
    rw [t, rationalEvenClass_zero]

theorem planeClass_eq_of_total_eq {X : Type} [TopologicalSpace X] {q q' k k' : ℕ} (h : k ≤ q)
    (h' : k' ≤ q') (f : C(X, OrientedPlane q k)) (f' : C(X, OrientedPlane q' k'))
    (e : total c h f = total c h' f') (j : ℕ) : planeClass c h f j = planeClass c h' f' j := by
  have q0 := congrArg (PowerSeries.coeff (j + 1)) e
  rw [coeff_total_succ, coeff_total_succ, evenClass_of _ (n := 2 * (j + 1)) (by omega),
    evenClass_of _ (n := 2 * (j + 1)) (by omega)] at q0
  have r := rationalEvenClass_injective _ _ q0
  have move : ∀ (d : ℕ) (e : 4 * (j + 1) = d)
      (x y : rationalCohomology (TopCat.of X) (4 * (j + 1))),
      (e ▸ x : rationalCohomology (TopCat.of X) d) = e ▸ y → x = y := by
    rintro d rfl x y h
    exact h
  exact move _ _ _ _ r

variable (hc : ∀ j, IsLinearStableCocycle (c j)) (hn : ∀ j, LinearNormalizedPontryagin j (c j))

include hc hn in
theorem total_eq_of_operator {X : Type} [TopologicalSpace X] {q k : ℕ} (h : k ≤ q)
    (f f' : C(X, OrientedPlane q k)) (e : ∀ x, planeOperator true (f x) =
      planeOperator true (f' x)) : total c h f = total c h f' := by
  refine total_isometry c hc hn h h f f'
    ⟨fun x => planeOperator true (f x), (continuous_planeOperator true).comp f.continuous⟩
    (fun x => ?_) fun x => ?_
  · change (planeOperator true (f x))ᵀ * planeOperator true (f x) = _
    rw [planeOperator_transpose, planeOperator_idem]
  · change planeOperator true (f x) * (planeOperator true (f x))ᵀ = _
    rw [planeOperator_transpose, planeOperator_idem, e]

include hc hn in
theorem total_complement_mul {X : Type} [TopologicalSpace X] {q k k' : ℕ} (hq : k' + k = q)
    (h : k ≤ q) (h' : k' ≤ q) (γ : C(X, OrientedPlane q k)) (E : C(X, OrientedPlane q k'))
    (e : ∀ x, planeOperator true (γ x) = 1 - planeOperator true (E x)) :
    total c h γ * total c h' E = 1 := by
  have sum : k + k' ≤ q + q := by omega
  have size : q ≤ q := le_refl q
  have hk : k + k' = q := by omega
  have whole : ∀ {a b : ℕ} (hab : a = b), ∃ P : OrientedPlane b a, planeOperator true P = 1 := by
    intro a b hab
    subst hab
    refine ⟨Quotient.mk _ ⟨1, by rw [transpose_one, Matrix.one_mul]⟩, ?_⟩
    rw [planeOperator_true]
    change (1 : Matrix (Fin a) (Fin a) ℝ) * (1 : Matrix (Fin a) (Fin a) ℝ)ᵀ = 1
    rw [transpose_one, Matrix.one_mul]
  obtain ⟨P, hP⟩ := whole hk
  rw [← total_planeSum c hc hn h h' sum γ E, ← total_const (X := X) c (le_of_eq hk) P]
  set f := (planeSum q k q k').comp (γ.prodMk E) with hf
  have op (x : X) : planeOperator true (f x) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (planeOperator true (γ x)) 0 0 (planeOperator true (E x))) := by
    obtain ⟨A, hA⟩ := Quotient.mk_surjective (γ x)
    obtain ⟨B, hB⟩ := Quotient.mk_surjective (E x)
    change planeOperator true (planeSum q k q k' (γ x, E x)) = _
    rw [← hA, ← hB, planeSum_mk, planeOperator_true, planeOperator_true, planeOperator_true]
    change realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ = _
    rw [realBlock_transpose, realBlock_mul]
    rfl
  set V : X → Matrix (Fin q) (Fin (q + q)) ℝ := fun x =>
    (fromCols (planeOperator true (γ x)) (planeOperator true (E x))).submatrix id
      finSumFinEquiv.symm with hV
  have Vc : Continuous V := by
    refine continuous_matrix fun i l => ?_
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective l
    have cg : Continuous fun x => planeOperator true (γ x) :=
      (continuous_planeOperator true).comp γ.continuous
    have cE : Continuous fun x => planeOperator true (E x) :=
      (continuous_planeOperator true).comp E.continuous
    have en : (fun x => V x i (finSumFinEquiv y)) = fun x =>
        Sum.elim (planeOperator true (γ x) i) (planeOperator true (E x) i) y := funext fun x => by
      change fromCols (planeOperator true (γ x)) (planeOperator true (E x)) i
        (finSumFinEquiv.symm (finSumFinEquiv y)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [en]
    rcases y with y | y
    · exact cg.matrix_elem i y
    · exact cE.matrix_elem i y
  have zero (x : X) : planeOperator true (γ x) * planeOperator true (E x) = 0 := by
    rw [e, Matrix.sub_mul, Matrix.one_mul, planeOperator_idem, sub_self]
  have zero' (x : X) : planeOperator true (E x) * planeOperator true (γ x) = 0 := by
    rw [e, Matrix.mul_sub, Matrix.mul_one, planeOperator_idem, sub_self]
  refine total_isometry c hc hn sum (le_of_eq hk) f (ContinuousMap.const X P) ⟨V, Vc⟩
    (fun x => ?_) fun x => ?_
  · change (V x)ᵀ * V x = _
    rw [op, hV]
    change ((fromCols (planeOperator true (γ x)) (planeOperator true (E x))).submatrix id
      finSumFinEquiv.symm)ᵀ * (fromCols (planeOperator true (γ x))
        (planeOperator true (E x))).submatrix id finSumFinEquiv.symm = _
    rw [transpose_submatrix, reindex_apply]
    have prod : (fromCols (planeOperator true (γ x)) (planeOperator true (E x)))ᵀ *
        fromCols (planeOperator true (γ x)) (planeOperator true (E x)) =
          fromBlocks (planeOperator true (γ x)) 0 0 (planeOperator true (E x)) := by
      rw [transpose_fromCols, fromRows_mul_fromCols, planeOperator_transpose,
        planeOperator_transpose, planeOperator_idem, planeOperator_idem, zero, zero']
    rw [← prod]
    rfl
  · change V x * (V x)ᵀ = planeOperator true P
    rw [hP, hV]
    change (fromCols (planeOperator true (γ x)) (planeOperator true (E x))).submatrix id
      finSumFinEquiv.symm * ((fromCols (planeOperator true (γ x))
        (planeOperator true (E x))).submatrix id finSumFinEquiv.symm)ᵀ = 1
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id, transpose_fromCols,
      fromCols_mul_fromRows, planeOperator_transpose, planeOperator_transpose,
      planeOperator_idem, planeOperator_idem, e, sub_add_cancel]

end Novikov.HomotopySphere.EvenSurgery.Closing
