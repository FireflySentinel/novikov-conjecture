module

public import Novikov.TransverseSimplex
public import Novikov.CollarSign
public import Novikov.NormalOrientation
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

noncomputable section

namespace Novikov

open _root_.CategoryTheory _root_.Set _root_.Filter _root_.Matrix
  OAI.Topology.SingularHomology OAI.Analysis
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped ContDiff Topology Simplicial

variable {q k m r s t n p N : ℕ} {Y : Type} [TopologicalSpace Y]

theorem det_mul_transpose_pos {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ)
    (R : Matrix (Fin b) (Fin a) ℝ) (hBR : B * R = 1) : 0 < (B * B.transpose).det := by
  have hps : (B * B.transpose).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
  refine lt_of_le_of_ne hps.det_nonneg fun h => ?_
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.mpr h.symm
  have h1 : B.transpose *ᵥ v = 0 := by
    refine dotProduct_self_eq_zero.mp ?_
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h0, zero_dotProduct]
  apply hv
  have h2 := congrArg (R.transpose *ᵥ ·) h1
  simp only [mulVec_mulVec, ← transpose_mul, hBR, transpose_one, one_mulVec, mulVec_zero] at h2
  exact h2

theorem det_normalMatrix_of_rightInverse (hN : N = n + k)
    (T : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) (B : Matrix (Fin k) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin k) ℝ) (hBT : B * LinearMap.toMatrix' T.toLinearMap = 0)
    (hBR : B * R = 1) (h : (normalMatrix hN T R).det ≠ 0) :
    (normalMatrix hN T B.transpose).det = (normalMatrix hN T R).det * (B * B.transpose).det := by
  let M := normalMatrix hN T R
  let W := M⁻¹ * B.transpose
  let W1 : Matrix (Fin n) (Fin k) ℝ := W.submatrix ((splitIndex hN).symm ∘ Sum.inl) id
  let W2 : Matrix (Fin k) (Fin k) ℝ := W.submatrix ((splitIndex hN).symm ∘ Sum.inr) id
  have hMW : M * W = B.transpose :=
    mul_nonsing_inv_cancel_left M B.transpose (isUnit_iff_ne_zero.mpr h)
  have hW : W.submatrix (splitIndex hN).symm id = fromRows W1 W2 := by
    ext a b
    cases a <;> rfl
  have hsum : LinearMap.toMatrix' T.toLinearMap * W1 + R * W2 = B.transpose := by
    rw [← fromCols_mul_fromRows, ← hW, ← hMW]
    exact (submatrix_mul_equiv (fromCols (LinearMap.toMatrix' T.toLinearMap) R)
      (W.submatrix (splitIndex hN).symm id) id (splitIndex hN).symm.symm id).symm.trans
        (by
          rw [Equiv.symm_symm, submatrix_submatrix]
          refine congrArg (M * ·) ?_
          ext a b
          simp)
  have h2 : W2 = B * B.transpose := by
    have h3 := congrArg (B * ·) hsum
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hBT, hBR, Matrix.zero_mul, zero_add,
      Matrix.one_mul] at h3
    exact h3
  have h4 : normalMatrix hN T B.transpose = M *
      (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) W1 0 (B * B.transpose)).submatrix
        (splitIndex hN) (splitIndex hN) := by
    change (fromCols (LinearMap.toMatrix' T.toLinearMap) B.transpose).submatrix id
        (splitIndex hN) =
      (fromCols (LinearMap.toMatrix' T.toLinearMap) R).submatrix id (splitIndex hN) * _
    rw [submatrix_mul_equiv, fromCols_mul_fromBlocks, ← h2, Matrix.mul_one, Matrix.mul_zero,
      add_zero, hsum]
  rw [h4, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, one_mul]

theorem det_affine_differences (Q : Matrix (Fin (t+1)) (Fin (t+1)) ℝ)
    (hQ : ∀ j, ∑ l, Q l j = 1) :
    (Matrix.of fun l j : Fin t => Q l.succ j.succ - Q l.succ 0).det = Q.det := by
  let U : Matrix (Fin (t+1)) (Fin (t+1)) ℝ :=
    Matrix.of fun a b => if a = b then 1 else if a = 0 then -1 else 0
  let L : Matrix (Fin (t+1)) (Fin (t+1)) ℝ :=
    Matrix.of fun a b => if a = 0 then 1 else if a = b then 1 else 0
  have hU : U.det = 1 := by
    rw [det_of_isUpperTriangular]
    · exact Finset.prod_eq_one fun i _ => ite_eq_left rfl
    intro a b (hab : b < a)
    change (if a = b then (1 : ℝ) else if a = 0 then -1 else 0) = 0
    rw [ite_eq_right (ne_of_gt hab), ite_eq_right (Fin.ne_zero_of_lt hab)]
  have hL : L.det = 1 := by
    rw [det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      change (if i = 0 then (1 : ℝ) else if i = i then 1 else 0) = 1
      split_ifs <;> first | rfl | exact absurd rfl ‹¬i = i›
    intro a b (hab : b < a)
    change (if a = 0 then (1 : ℝ) else if a = b then 1 else 0) = 0
    rw [ite_eq_right (Fin.ne_zero_of_lt hab), ite_eq_right (ne_of_gt hab)]
  have hQU (l : Fin (t+1)) (b : Fin (t+1)) :
      (Q * U) l b = if b = 0 then Q l 0 else Q l b - Q l 0 := by
    rw [Matrix.mul_apply]
    split_ifs with hb
    · subst hb
      rw [Finset.sum_eq_single 0]
      · change Q l 0 * (if (0 : Fin (t+1)) = 0 then (1 : ℝ)
          else if (0 : Fin (t+1)) = 0 then -1 else 0) = _
        rw [ite_eq_left rfl, mul_one]
      · intro a _ ha
        change Q l a * (if a = 0 then (1 : ℝ) else if a = 0 then -1 else 0) = 0
        rw [ite_eq_right ha, ite_eq_right ha, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have h (a : Fin (t+1)) : Q l a * U a b =
          (if a = b then Q l b else 0) + (if a = 0 then -Q l 0 else 0) := by
        change Q l a * (if a = b then (1 : ℝ) else if a = 0 then -1 else 0) = _
        by_cases h1 : a = b
        · subst h1
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hb, mul_one, add_zero]
        rw [ite_eq_right h1, ite_eq_right h1, zero_add]
        by_cases h2 : a = 0
        · subst h2
          rw [ite_eq_left rfl, ite_eq_left rfl, mul_neg_one]
        rw [ite_eq_right h2, ite_eq_right h2, mul_zero]
      simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [sub_eq_add_neg]
  have hL0 (b : Fin (t+1)) : (L * (Q * U)) 0 b = if b = 0 then 1 else 0 := by
    have h : (L * (Q * U)) 0 b = ∑ a, (Q * U) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (if (0 : Fin (t+1)) = 0 then (1 : ℝ) else if (0 : Fin (t+1)) = a then 1 else 0) *
        _ = _
      rw [ite_eq_left rfl, one_mul]
    rw [h]
    simp only [hQU]
    split_ifs with hb
    · exact hQ 0
    · rw [Finset.sum_sub_distrib, hQ, hQ, sub_self]
  have hLs (l : Fin t) (b : Fin (t+1)) : (L * (Q * U)) l.succ b = (Q * U) l.succ b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single l.succ]
    · change (if l.succ = 0 then (1 : ℝ) else if l.succ = l.succ then 1 else 0) * _ = _
      rw [ite_eq_right (Fin.succ_ne_zero _), ite_eq_left rfl, one_mul]
    · intro a _ ha
      change (if l.succ = 0 then (1 : ℝ) else if l.succ = a then 1 else 0) * _ = 0
      rw [ite_eq_right (Fin.succ_ne_zero _), ite_eq_right ha.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h : (L * (Q * U)).det = (Matrix.of fun l j : Fin t => Q l.succ j.succ - Q l.succ 0).det := by
    rw [det_succ_row_zero, Finset.sum_eq_single 0]
    · rw [hL0, ite_eq_left rfl, Fin.val_zero, pow_zero, one_mul, one_mul]
      refine congrArg Matrix.det ?_
      ext a b
      rw [submatrix_apply, Fin.succAbove_zero, hLs, hQU, ite_eq_right (Fin.succ_ne_zero _)]
      rfl
    · intro b _ hb
      rw [hL0, ite_eq_right hb, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← h, det_mul, det_mul, hL, hU, one_mul, mul_one]

def facePoint (i : Fin (t+2)) (c : Fin t → ℝ) : Fin (t+1) → ℝ :=
  fun l => Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric c) l.succ

def faceLinearMap (i : Fin (t+2)) : (Fin t → ℝ) →ₗ[ℝ] (Fin (t+1) → ℝ) where
  toFun c l := Fin.insertNth (α := fun _ => ℝ) i 0 (Fin.cons (-∑ j, c j) c : Fin (t+1) → ℝ) l.succ
  map_add' a b := by
    funext l
    have h : (Fin.cons (-∑ j, (a+b) j) (a+b) : Fin (t+1) → ℝ) =
        (Fin.cons (-∑ j, a j) a : Fin (t+1) → ℝ) + Fin.cons (-∑ j, b j) b := by
      funext w
      cases w using Fin.cases with
      | zero => simp [Finset.sum_add_distrib, add_comm]
      | succ w => simp
    change Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ = _
    rw [h]
    change Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ =
      Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ +
        Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ
    cases l.succ using Fin.succAboveCases i with
    | x => simp
    | p w => simp
  map_smul' a c := by
    funext l
    have h : (Fin.cons (-∑ j, (a • c) j) (a • c) : Fin (t+1) → ℝ) =
        a • (Fin.cons (-∑ j, c j) c : Fin (t+1) → ℝ) := by
      funext w
      cases w using Fin.cases with
      | zero => simp [Finset.mul_sum]
      | succ w => simp
    change Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ =
      a * Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ
    rw [h]
    cases l.succ using Fin.succAboveCases i with
    | x => simp
    | p w => simp

def faceLinear (i : Fin (t+2)) : (Fin t → ℝ) →L[ℝ] (Fin (t+1) → ℝ) :=
  (faceLinearMap i).toContinuousLinearMap

theorem facePoint_eq (i : Fin (t+2)) (c : Fin t → ℝ) :
    facePoint i c = faceLinear i c + facePoint i 0 := by
  have h : barycentric c =
      (Fin.cons (-∑ j, c j) c : Fin (t+1) → ℝ) + barycentric (0 : Fin t → ℝ) := by
    funext w
    cases w using Fin.cases with
    | zero => simp [barycentric, sub_eq_neg_add]
    | succ w => simp [barycentric]
  funext l
  change Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric c) l.succ =
    Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ + Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ
  rw [h]
  cases l.succ using Fin.succAboveCases i with
  | x => simp
  | p w => simp

theorem hasFDerivAt_facePoint (i : Fin (t+2)) (c : Fin t → ℝ) :
    HasFDerivAt (facePoint i) (faceLinear i) c :=
  ((faceLinear i).hasFDerivAt.add_const (facePoint i 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun c' => facePoint_eq i c')

def vertexCoordinates (i : Fin (t+2)) : Fin (t+1) → ℝ := fun l => if l.succ = i then 1 else 0

def coneMatrix (i : Fin (t+2)) (v : Fin (t+1) → ℝ) : Matrix (Fin (t+1)) (Fin (t+1)) ℝ :=
  Matrix.of fun l => Fin.cons (v l) fun j => faceLinear i (Pi.single j 1) l

theorem insertNth_single (i : Fin (t+2)) (w : Fin (t+1)) (x : Fin (t+2)) :
    Fin.insertNth (α := fun _ => ℝ) i 0 (Pi.single w 1 : Fin (t+1) → ℝ) x =
      if x = i.succAbove w then 1 else 0 := by
  cases x using Fin.succAboveCases i with
  | x => rw [Fin.insertNth_apply_same, ite_eq_right (Fin.succAbove_ne i w).symm]
  | p j =>
    rw [Fin.insertNth_apply_succAbove, Pi.single_apply]
    exact if_congr (Fin.succAbove_right_inj).symm rfl rfl

theorem det_coneMatrix (i : Fin (t+2)) (a : Fin t → ℝ) :
    (coneMatrix i (vertexCoordinates i - facePoint i a)).det = -(-1) ^ i.val := by
  let v0 := vertexCoordinates i - facePoint i 0
  let U : Matrix (Fin (t+1)) (Fin (t+1)) ℝ :=
    Matrix.of fun j b => Fin.cases (motive := fun _ => ℝ)
      (Fin.cases (motive := fun _ => ℝ) 1 (fun j' => -a j') j)
      (fun b' => if j = b'.succ then 1 else 0) b
  have hU : U.det = 1 := by
    rw [det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun j _ => ?_
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ite_eq_left rfl
    intro x b (hxb : x < b)
    cases b using Fin.cases with
    | zero => exact absurd hxb (Nat.not_lt_zero _)
    | succ b => exact ite_eq_right (ne_of_lt hxb)
  have h1 : coneMatrix i (vertexCoordinates i - facePoint i a) = coneMatrix i v0 * U := by
    ext l b
    rw [Matrix.mul_apply]
    cases b using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      change (vertexCoordinates i - facePoint i a) l =
        v0 l * 1 + ∑ j : Fin t, faceLinear i (Pi.single j 1) l * -a j
      have h2 : faceLinear i a l = ∑ j : Fin t, a j * faceLinear i (Pi.single j 1) l := by
        conv_lhs => rw [pi_eq_sum_univ' a]
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
      have h3 : ∑ j : Fin t, faceLinear i (Pi.single j 1) l * -a j = -faceLinear i a l := by
        rw [h2, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h3, mul_one]
      simp only [v0, Pi.sub_apply]
      rw [facePoint_eq i a, Pi.add_apply]
      ring
    | succ b =>
      rw [Finset.sum_eq_single b.succ]
      · change faceLinear i (Pi.single b 1) l =
          faceLinear i (Pi.single b 1) l * (if b.succ = b.succ then 1 else 0)
        rw [ite_eq_left rfl, mul_one]
      · intro j _ hj
        change _ * (if j = b.succ then (1 : ℝ) else 0) = 0
        rw [ite_eq_right hj, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
  let π : Equiv.Perm (Fin (t+2)) := (Fin.cycleRange i).symm * Equiv.swap 0 1
  let Q : Matrix (Fin (t+2)) (Fin (t+2)) ℝ := (π.permMatrix ℝ).transpose
  have hQa (l j : Fin (t+2)) : Q l j = if l = π j then 1 else 0 := by
    change (π.toPEquiv.toMatrix : Matrix _ _ ℝ) j l = _
    rw [PEquiv.toMatrix_apply]
    exact if_congr (by rw [Equiv.toPEquiv_apply, Option.mem_some_iff, eq_comm]) rfl rfl
  have hπ0 : π 0 = i.succAbove 0 := by
    change i.cycleRange.symm (Equiv.swap 0 1 0) = _
    rw [Equiv.swap_apply_left, ← Fin.succ_zero_eq_one, Fin.cycleRange_symm_succ]
  have hπ1 : π 1 = i := by
    change i.cycleRange.symm (Equiv.swap 0 1 1) = _
    rw [Equiv.swap_apply_right, Fin.cycleRange_symm_zero]
  have hπ (j : Fin t) : π j.succ.succ = i.succAbove j.succ := by
    change i.cycleRange.symm (Equiv.swap 0 1 j.succ.succ) = _
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _), Fin.cycleRange_symm_succ]
    rw [← Fin.succ_zero_eq_one]
    exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
  have hQ (j : Fin (t+2)) : ∑ l, Q l j = 1 := by
    simp only [hQa, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : coneMatrix i v0 = Matrix.of fun l j : Fin (t+1) => Q l.succ j.succ - Q l.succ 0 := by
    have hb : barycentric (0 : Fin t → ℝ) = Pi.single 0 1 := by
      funext w
      cases w using Fin.cases with
      | zero => simp [barycentric]
      | succ w => simp [barycentric]
    have h0 (l : Fin (t+1)) : facePoint i 0 l = if l.succ = i.succAbove 0 then 1 else 0 := by
      unfold facePoint
      rw [hb, insertNth_single]
    ext l j
    change coneMatrix i v0 l j = Q l.succ j.succ - Q l.succ 0
    cases j using Fin.cases with
    | zero =>
      change vertexCoordinates i l - facePoint i 0 l = _
      rw [h0, hQa, hQa, hπ0, Fin.succ_zero_eq_one, hπ1]
      rfl
    | succ j =>
      have h4 : (Fin.cons (-∑ w, (Pi.single j 1 : Fin t → ℝ) w) (Pi.single j 1) : Fin (t+1) → ℝ) =
          (Pi.single j.succ 1 : Fin (t+1) → ℝ) - Pi.single 0 1 := by
        funext w
        cases w using Fin.cases with
        | zero => simp [Pi.single_apply, (Fin.succ_ne_zero j).symm]
        | succ w => simp [Pi.single_apply]
      change Fin.insertNth (α := fun _ => ℝ) i 0 _ l.succ = _
      rw [h4, hQa, hQa, hπ0, hπ, ← insertNth_single, ← insertNth_single]
      cases l.succ using Fin.succAboveCases i with
      | x => simp
      | p w => simp
  rw [h1, det_mul, hU, mul_one, h3, det_affine_differences Q hQ]
  change (π.permMatrix ℝ).transpose.det = _
  rw [det_transpose, det_permutation]
  change ((Equiv.Perm.sign ((Fin.cycleRange i).symm * Equiv.swap 0 1) : ℤ) : ℝ) = _
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange,
    Equiv.Perm.sign_swap (zero_ne_one' (Fin (t+2)))]
  simp

theorem hasFDerivAt_univBall_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {ρ : ℝ} (hρ : 0 < ρ) :
    HasFDerivAt (OpenPartialHomeomorph.univBall c ρ) (ρ • ContinuousLinearMap.id ℝ E) 0 := by
  have e : ⇑(OpenPartialHomeomorph.univBall c ρ) =
      fun u : E => ρ • ((√(1 + ‖u‖ ^ 2))⁻¹ • u) + c := by
    unfold OpenPartialHomeomorph.univBall
    rw [dite_eq_left hρ]
    rfl
  have h : HasFDerivAt (fun u : E => (√(1 + ‖u‖ ^ 2))⁻¹ • u) (ContinuousLinearMap.id ℝ E) 0 := by
    have hc : Tendsto (fun u : E => (√(1 + ‖u‖ ^ 2))⁻¹ - 1) (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun u : E => (√(1 + ‖u‖ ^ 2))⁻¹ - 1) 0 :=
        (((continuous_const.add (continuous_norm.pow 2)).sqrt.continuousAt).inv₀
          (by simp)).sub continuousAt_const
      have h0 : (√(1 + ‖(0 : E)‖ ^ 2))⁻¹ - 1 = 0 := by simp
      exact h0 ▸ hcont.tendsto
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    have ho := ((Asymptotics.isLittleO_one_iff ℝ).mpr hc).smul_isBigO
      (Asymptotics.isBigO_refl (fun u : E => u) (𝓝 0))
    refine ho.congr (fun u => ?_) fun u => one_smul ℝ u
    simp [sub_smul]
  rw [e]
  exact (h.const_smul ρ).add_const c

def boxBall (c : Fin p → ℝ) (ρ : ℝ) : (Fin p → ℝ) → (Fin p → ℝ) :=
  Pi.map fun j => OpenPartialHomeomorph.univBall (c j) ρ

theorem boxBall_zero (c : Fin p → ℝ) (ρ : ℝ) : boxBall c ρ 0 = c :=
  funext fun j => OpenPartialHomeomorph.univBall_apply_zero (c j) ρ

theorem contDiff_boxBall (c : Fin p → ℝ) (ρ : ℝ) : ContDiff ℝ ∞ (boxBall c ρ) :=
  contDiff_pi.mpr fun j => OpenPartialHomeomorph.contDiff_univBall.comp
    (contDiff_apply ℝ (fun _ : Fin p => ℝ) j)

theorem isOpenEmbedding_boxBall (c : Fin p → ℝ) (ρ : ℝ) :
    Topology.IsOpenEmbedding (boxBall c ρ) := by
  have h (j : Fin p) : Topology.IsOpenEmbedding (OpenPartialHomeomorph.univBall (c j) ρ) :=
    (OpenPartialHomeomorph.univBall (c j) ρ).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _)
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (contDiff_boxBall c ρ).continuous (Function.Injective.piMap fun j => (h j).injective) ?_
  exact IsOpenMap.piMap (fun j => (h j).isOpenMap) (by simp)

theorem boxBall_mem_ball (c : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u : Fin p → ℝ) :
    boxBall c ρ u ∈ Metric.ball c ρ := by
  refine (dist_pi_lt_iff hρ).mpr fun j => ?_
  have h := (OpenPartialHomeomorph.univBall (c j) ρ).map_source
    (show u j ∈ (OpenPartialHomeomorph.univBall (c j) ρ).source by
      rw [OpenPartialHomeomorph.univBall_source]
      exact mem_univ _)
  rw [OpenPartialHomeomorph.univBall_target (c j) hρ] at h
  exact h

theorem hasFDerivAt_boxBall (c : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasFDerivAt (boxBall c ρ) (ρ • ContinuousLinearMap.id ℝ (Fin p → ℝ)) 0 := by
  refine hasFDerivAt_pi'' fun j => ?_
  have h := (hasFDerivAt_univBall_zero (c j) hρ).comp (0 : Fin p → ℝ)
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin p => ℝ) j 0)
  refine h.congr_fderiv ?_
  ext u
  rfl

theorem boxBall_zero_apply {ρ : ℝ} (hρ : 0 < ρ) (u : Fin p → ℝ) (j : Fin p) :
    boxBall 0 ρ u j = (ρ * (√(1 + ‖u j‖ ^ 2))⁻¹) * u j := by
  change OpenPartialHomeomorph.univBall (0 : ℝ) ρ (u j) = _
  unfold OpenPartialHomeomorph.univBall
  rw [dite_eq_left hρ, mul_assoc]
  exact add_zero _

theorem boxBall_homotopy_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (a : unitInterval) (u : Fin p → ℝ)
    (hu : u ≠ 0) : (1 - (a : ℝ)) • boxBall 0 ρ u + (a : ℝ) • u ≠ 0 := by
  intro h
  refine hu (funext fun j => ?_)
  have hj := congrFun h j
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, boxBall_zero_apply hρ, smul_eq_mul,
    smul_eq_mul, Pi.zero_apply, ← mul_assoc, ← add_mul] at hj
  have hpos : 0 < ρ * (√(1 + ‖u j‖ ^ 2))⁻¹ := by positivity
  have hc : 0 < (1 - (a : ℝ)) * (ρ * (√(1 + ‖u j‖ ^ 2))⁻¹) + a := by
    rcases eq_or_lt_of_le a.2.1 with ha | ha
    · rw [← ha, sub_zero, one_mul, add_zero]
      exact hpos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr a.2.2) hpos.le) ha
  exact (mul_eq_zero.mp hj).resolve_left hc.ne'

def zeroFrame (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (c : Fin r → ℝ)
    (A : Matrix (Fin q) (Fin k) ℝ) : Matrix (Fin k) (Fin r) ℝ :=
  LinearMap.toMatrix' (frameCoordinates A (fderiv ℝ (coordinateVector τ F) c)).toLinearMap

def HasFrameAt (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (x : Simplex r)
    (A : Frame q k) : Prop :=
  ∃ y : Y, τ (simplexFace F x) = ThomSpace.mk (.inl (⟨(A.1, 0), A.2, by simp⟩, y))

def IsFrameParametrization (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (hr : r = p + k) (x : zeroSet τ F) (e : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ))
    (ε : ℤˣ) : Prop :=
  x ∈ e.source ∧ ContDiffOn ℝ ∞ (fun u => simplexCoordinates (e.symm u).1) e.target ∧
    ∀ A : Frame q k, HasFrameAt τ F x.1 A →
      0 < ((ε : ℤ) : ℝ) * (normalMatrix hr
        (fderiv ℝ (fun u => simplexCoordinates (e.symm u).1) (e x))
        (zeroFrame τ F (simplexCoordinates x.1) A.1).transpose).det

def IsOrientedZeroChain (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ)
    (c : Chains ℤ (zeroSet τ F) p) : Prop :=
  ∀ (hr : r = p + k) (x : zeroSet τ F) (e : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ))
    (ε : ℤˣ), (∀ i, 0 < x.1.1 i) → ∀ H : IsFrameParametrization τ F hr x e ε,
      HasLocalClass ((orientationSign p * (ε : ℤ)) • c) x e H.1

theorem exists_hasFrameAt (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : zeroSet τ F) : ∃ A : Frame q k, HasFrameAt τ F x.1 A := by
  have h : ThomSpace.height (τ (simplexFace F x.1)) = 0 := x.2
  obtain ⟨a, ha⟩ := Quotient.exists_rep (τ (simplexFace F x.1))
  rw [← ha] at h
  rcases a with ⟨⟨⟨A, v⟩, hA, hv⟩, y⟩ | u
  · have h0 : v = 0 := norm_eq_zero.mp h
    subst h0
    exact ⟨⟨A, hA⟩, y, ha.symm⟩
  · exact absurd h one_ne_zero

theorem HasFrameAt.exists_mul {τ : C(Simplex m, ThomSpace q k Y)} {F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ}
    {x : Simplex r} {A A' : Frame q k} (h : HasFrameAt τ F x A) (h' : HasFrameAt τ F x A') :
    ∃ g ∈ specialOrthogonalGroup (Fin k) ℝ, A'.1 = A.1 * g := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  rcases Quotient.exact (hy.symm.trans hy') with hb | hb
  · have h0 : ‖(0 : EuclideanSpace ℝ (Fin k))‖ = 1 := hb.1
    rw [norm_zero] at h0
    exact absurd h0 zero_ne_one
  · exact hb.1

theorem det_zeroFrame_mul (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (hr : r = p + k) (c : Fin r → ℝ) (D : (Fin p → ℝ) →L[ℝ] (Fin r → ℝ))
    (A : Matrix (Fin q) (Fin k) ℝ) {g : Matrix (Fin k) (Fin k) ℝ} (hg : g.det = 1) :
    (normalMatrix hr D (zeroFrame τ F c (A * g)).transpose).det =
      (normalMatrix hr D (zeroFrame τ F c A).transpose).det := by
  have h : zeroFrame τ F c (A * g) = g.transpose * zeroFrame τ F c A := by
    have e : (frameCoordinates (A * g) (fderiv ℝ (coordinateVector τ F) c)).toLinearMap =
        (Matrix.toLin' g.transpose).comp
          (frameCoordinates A (fderiv ℝ (coordinateVector τ F) c)).toLinearMap := by
      refine LinearMap.ext fun v => ?_
      change (A * g).transpose *ᵥ _ = g.transpose *ᵥ (A.transpose *ᵥ _)
      rw [transpose_mul, mulVec_mulVec]
    unfold zeroFrame
    rw [e, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
  rw [h, transpose_mul, transpose_transpose, det_normalMatrix_mul, hg, mul_one]

theorem differentiableAt_coordinateVector {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (x : zeroSet τ F) (hx : ∀ i, 0 < x.1.1 i) :
    DifferentiableAt ℝ (coordinateVector τ F) (simplexCoordinates x.1) ∧
      ∀ A : Frame q k, HasFrameAt τ F x.1 A → ∀ w : Fin k → ℝ,
        ∃ v, zeroFrame τ F (simplexCoordinates x.1) A.1 *ᵥ v = w := by
  set c := simplexCoordinates x.1 with hc
  have hco : c ∈ openCoordinates r := mem_openCoordinates_iff.mpr fun i => by
    rw [show barycentric c = x.1.1 from barycentric_simplexTail x.1]
    exact hx i
  have hxc : coordinatesSimplex c = x.1 := by
    rw [coordinatesSimplex_of_mem hco]
    exact coordinatePoint_simplexTail x.1
  have h0 : ThomSpace.height (τ (simplexFace F (coordinatesSimplex c))) = 0 := by
    rw [hxc]
    exact x.2
  obtain ⟨U, hU, hcU, hP, hv, hreg⟩ := h.transverse F c hco h0
  have hPd := (hP.contDiffAt (hU.mem_nhds hcU)).differentiableAt (by simp)
  have hvd := (hv.contDiffAt (hU.mem_nhds hcU)).differentiableAt (by simp)
  refine ⟨hvd, fun A hA w => ?_⟩
  obtain ⟨y, hy⟩ := hA
  have hb : ¬ThomRep.IsBase (.inl (⟨(A.1, 0), A.2, by simp⟩, y) : ThomRep q k Y) := fun hb => by
    have h1 : ‖(0 : EuclideanSpace ℝ (Fin k))‖ = 1 := hb
    rw [norm_zero] at h1
    exact zero_ne_one h1
  classical
  have hPc : coordinateProjection τ F c = frameProjection A.1 := by
    unfold coordinateProjection
    rw [hxc, hy]
    exact ite_eq_right hb
  have hvc : coordinateVector τ F c = 0 := by
    unfold coordinateVector
    rw [hxc, hy]
    exact (ite_eq_right hb).trans (map_zero (frameMap A.1))
  have hd := hPd.hasFDerivAt.clm_apply hvd.hasFDerivAt
  rw [hvc, map_zero, add_zero] at hd
  have hfix : coordinateProjection τ F c (frameMap A.1 (WithLp.toLp 2 w)) =
      frameMap A.1 (WithLp.toLp 2 w) := by
    rw [hPc]
    exact frameProjection_frameMap A.2 _
  obtain ⟨v, hv'⟩ := hreg _ hfix
  rw [hd.fderiv] at hv'
  refine ⟨v, ?_⟩
  rw [zeroFrame, LinearMap.toMatrix'_mulVec]
  have h2 : frameMap A.1.transpose (coordinateProjection τ F c
      (fderiv ℝ (coordinateVector τ F) c v)) = WithLp.toLp 2 w := by
    rw [show coordinateProjection τ F c (fderiv ℝ (coordinateVector τ F) c v) =
      frameMap A.1 (WithLp.toLp 2 w) from hv']
    change (frameMap A.1.transpose).comp (frameMap A.1) _ = _
    rw [← frameMap_mul, A.2, frameMap_one]
    rfl
  have h3 : frameMap A.1.transpose (coordinateProjection τ F c
      (fderiv ℝ (coordinateVector τ F) c v)) =
        frameMap A.1.transpose (fderiv ℝ (coordinateVector τ F) c v) := by
    rw [hPc]
    change (frameMap A.1.transpose).comp ((frameMap A.1).comp (frameMap A.1.transpose)) _ = _
    rw [← ContinuousLinearMap.comp_assoc, ← frameMap_mul A.1.transpose A.1, A.2, frameMap_one,
      ContinuousLinearMap.id_comp]
  exact congrArg WithLp.ofLp (h3.symm.trans h2)

theorem injective_of_det_normalMatrix (hN : N = n + k) (D : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin k) ℝ) (h : (normalMatrix hN D B).det ≠ 0) : Function.Injective D := by
  refine (injective_iff_map_eq_zero D).mpr fun w hw => ?_
  let v : Fin N → ℝ := Sum.elim w 0 ∘ splitIndex hN
  have h1 : v ∘ (splitIndex hN).symm ∘ Sum.inl = w := by
    funext j
    change Sum.elim w 0 (splitIndex hN ((splitIndex hN).symm (Sum.inl j))) = w j
    rw [Equiv.apply_symm_apply]
    rfl
  have h2 : v ∘ (splitIndex hN).symm ∘ Sum.inr = 0 := by
    funext j
    change Sum.elim w 0 (splitIndex hN ((splitIndex hN).symm (Sum.inr j))) = 0
    rw [Equiv.apply_symm_apply]
    rfl
  have h3 : v = 0 := by
    refine eq_zero_of_mulVec_eq_zero h ?_
    rw [normalMatrix_mulVec, h1, h2, hw, mulVec_zero, add_zero]
  rw [← h1, h3]
  rfl

theorem chartLocalClass_of_transition {M : Type} [TopologicalSpace M] [T2Space M]
    (e e' : OpenPartialHomeomorph M (Fin p → ℝ)) (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hdet : (fderiv ℝ (e.symm.trans e') (e x)).det ≠ 0) :
    relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) p (chartLocalClass p e' x hx') =
      (SignType.sign (fderiv ℝ (e.symm.trans e') (e x)).det : ℤ) •
        relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) p (chartLocalClass p e x hx) := by
  set sg : ℤ := (SignType.sign (fderiv ℝ (e.symm.trans e') (e x)).det : ℤ) with hsg
  have hsg2 : sg * sg = 1 := by
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [hsg, sign_neg h]
      rfl
    · rw [hsg, sign_pos h]
      rfl
  have h := chartIso_transition p e e' x hx hx' hdet (chartLocalClass p e x hx)
  rw [← hsg] at h
  have h1 (f : OpenPartialHomeomorph M (Fin p → ℝ)) (hf : x ∈ f.source) :
      (chartIso p f x hf p).hom (chartLocalClass p f x hf) =
        (RealLocalHomology.Cycles.topIso p).inv (1 : ℤ) :=
    Iso.inv_hom_id_apply (chartIso p f x hf p) _
  have h2 : chartLocalClass p e x hx = sg • chartLocalClass p e' x hx' := by
    have hinj : Function.Injective ((chartIso p e' x hx' p).hom) :=
      (ConcreteCategory.bijective_of_isIso (chartIso p e' x hx' p).hom).1
    refine hinj ?_
    rw [map_zsmul, h1, h, h1]
  rw [h2, map_zsmul, smul_smul, hsg2, one_smul]

theorem frameClass_eq {τ : C(Simplex m, ThomSpace q k Y)} {F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ} {hr : r = p + k}
    {x : zeroSet τ F} {e₁ e₂ : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ)} {ε₁ ε₂ : ℤˣ}
    (H₁ : IsFrameParametrization τ F hr x e₁ ε₁) (H₂ : IsFrameParametrization τ F hr x e₂ ε₂) :
    relativeEquivChains (TopCat.of (zeroSet τ F)) ({x}ᶜ : Set (zeroSet τ F)) p
        (chartLocalClass p e₂ x H₂.1) =
      ((ε₁ * ε₂ : ℤˣ) : ℤ) •
        relativeEquivChains (TopCat.of (zeroSet τ F)) ({x}ᶜ : Set (zeroSet τ F)) p
          (chartLocalClass p e₁ x H₁.1) := by
  obtain ⟨A, hA⟩ := exists_hasFrameAt τ F x
  set B := (zeroFrame τ F (simplexCoordinates x.1) A.1).transpose with hB
  set Φ₁ : (Fin p → ℝ) → (Fin r → ℝ) := fun u => simplexCoordinates (e₁.symm u).1 with hΦ₁
  set Φ₂ : (Fin p → ℝ) → (Fin r → ℝ) := fun u => simplexCoordinates (e₂.symm u).1 with hΦ₂
  set D₁ := fderiv ℝ Φ₁ (e₁ x) with hD₁
  set D₂ := fderiv ℝ Φ₂ (e₂ x) with hD₂
  have d₁ : 0 < ((ε₁ : ℤ) : ℝ) * (normalMatrix hr D₁ B).det := H₁.2.2 A hA
  have d₂ : 0 < ((ε₂ : ℤ) : ℝ) * (normalMatrix hr D₂ B).det := H₂.2.2 A hA
  have n₁ : (normalMatrix hr D₁ B).det ≠ 0 := fun h => by
    rw [h, mul_zero] at d₁
    exact lt_irrefl _ d₁
  have n₂ : (normalMatrix hr D₂ B).det ≠ 0 := fun h => by
    rw [h, mul_zero] at d₂
    exact lt_irrefl _ d₂
  have hsm (e : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ)) (hx : x ∈ e.source)
      (hs : ContDiffOn ℝ ∞ (fun u => simplexCoordinates (e.symm u).1) e.target) :
      ContDiffAt ℝ ∞ (fun u => simplexCoordinates (e.symm u).1) (e x) :=
    hs.contDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have s₁ : ContDiffAt ℝ ∞ Φ₁ (e₁ x) := hsm e₁ H₁.1 H₁.2.1
  have s₂ : ContDiffAt ℝ ∞ Φ₂ (e₂ x) := hsm e₂ H₂.1 H₂.2.1
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective D₂.toLinearMap
    (LinearMap.ker_eq_bot.mpr (injective_of_det_normalMatrix hr D₂ B n₂))
  set L' := L.toContinuousLinearMap with hL'
  have hLD : L'.comp D₂ = (ContinuousLinearEquiv.refl ℝ (Fin p → ℝ) :
      (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v
  have hg : HasStrictFDerivAt (L' ∘ Φ₂) (ContinuousLinearEquiv.refl ℝ (Fin p → ℝ) :
      (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) (e₂ x) :=
    hLD ▸ L'.hasStrictFDerivAt.comp (e₂ x) (s₂.hasStrictFDerivAt (by simp))
  set T₀ : (Fin p → ℝ) → (Fin p → ℝ) := ⇑(e₁.symm.trans e₂) with hT₀
  have hu₀ : e₁ x ∈ (e₁.symm.trans e₂).source := by
    refine ⟨e₁.map_source H₁.1, ?_⟩
    change e₁.symm (e₁ x) ∈ e₂.source
    rw [e₁.left_inv H₁.1]
    exact H₂.1
  have hT₀x : T₀ (e₁ x) = e₂ x := by
    change e₂ (e₁.symm (e₁ x)) = e₂ x
    rw [e₁.left_inv H₁.1]
  have hsrc := (e₁.symm.trans e₂).open_source.mem_nhds hu₀
  have hcont : ContinuousAt T₀ (e₁ x) := (e₁.symm.trans e₂).continuousAt hu₀
  have heq : ∀ᶠ u in 𝓝 (e₁ x), Φ₂ (T₀ u) = Φ₁ u := by
    filter_upwards [hsrc] with u hu
    change simplexCoordinates (e₂.symm (e₂ (e₁.symm u))).1 = simplexCoordinates (e₁.symm u).1
    rw [e₂.left_inv (x := e₁.symm u) hu.2]
  set gi := hg.localInverse (L' ∘ Φ₂) (ContinuousLinearEquiv.refl ℝ (Fin p → ℝ)) (e₂ x) with hgi
  have hinv : T₀ =ᶠ[𝓝 (e₁ x)] fun u => gi (L' (Φ₁ u)) := by
    have h1 : ∀ᶠ v in 𝓝 (e₂ x), gi ((L' ∘ Φ₂) v) = v := hg.eventually_left_inverse
    have h2 := (hT₀x ▸ hcont.tendsto : Tendsto T₀ (𝓝 (e₁ x)) (𝓝 (e₂ x))).eventually h1
    filter_upwards [h2, heq] with u hu hu'
    rw [← hu']
    exact hu.symm
  have hgid : DifferentiableAt ℝ gi (L' (Φ₁ (e₁ x))) := by
    have h1 : L' (Φ₁ (e₁ x)) = (L' ∘ Φ₂) (e₂ x) := by
      rw [← hT₀x, Function.comp_apply, heq.self_of_nhds]
    rw [h1]
    exact hg.to_localInverse.hasFDerivAt.differentiableAt
  have hTd : DifferentiableAt ℝ T₀ (e₁ x) :=
    (hgid.comp (e₁ x) (L'.differentiableAt.comp (e₁ x)
      (s₁.differentiableAt (by simp)))).congr_of_eventuallyEq hinv
  set T := fderiv ℝ T₀ (e₁ x) with hT
  have hchain : D₁ = D₂.comp T := by
    have h1 : HasFDerivAt (Φ₂ ∘ T₀) (D₂.comp T) (e₁ x) := by
      refine HasFDerivAt.comp (e₁ x) ?_ hTd.hasFDerivAt
      rw [hT₀x]
      exact (s₂.differentiableAt (by simp)).hasFDerivAt
    exact (h1.congr_of_eventuallyEq (EventuallyEq.symm heq)).fderiv
  have hdet : (normalMatrix hr D₁ B).det = (normalMatrix hr D₂ B).det * T.det := by
    rw [hchain, det_normalMatrix_comp]
  have hTne : T.det ≠ 0 := fun h => n₁ (by rw [hdet, h, mul_zero])
  rw [chartLocalClass_of_transition e₁ e₂ x H₁.1 H₂.1 hTne]
  refine congrArg (· • _) ?_
  change (SignType.sign T.det : ℤ) = _
  rw [hdet] at d₁
  rcases Int.units_eq_one_or ε₁ with h1 | h1 <;>
    rcases Int.units_eq_one_or ε₂ with h2 | h2 <;> subst h1 <;> subst h2 <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      mul_one, mul_neg, neg_neg, Left.neg_pos_iff] at d₁ d₂ ⊢
  · rw [sign_pos (pos_of_mul_pos_right d₁ d₂.le), SignType.coe_one]
  · have h3 : T.det < 0 := by
      by_contra h4
      exact absurd d₁ (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg d₂.le (not_lt.mp h4)))
    rw [sign_neg h3, SignType.coe_neg_one]
  · have h3 : T.det < 0 := by
      by_contra h4
      exact absurd d₁ (not_lt.mpr (mul_nonneg d₂.le (not_lt.mp h4)))
    rw [sign_neg h3, SignType.coe_neg_one]
  · have h3 : 0 < T.det := by
      by_contra h4
      exact absurd d₁ (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos d₂.le (not_lt.mp h4)))
    rw [sign_pos h3, SignType.coe_one]

theorem exists_box_parametrization {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (Fin p → ℝ)) (x : M) (hx : x ∈ e.source) (O : Set (Fin p → ℝ))
    (hO : IsOpen O) (hxO : e x ∈ O) :
    ∃ ρ > (0 : ℝ), ∃ g : C(Fin p → ℝ, M), Topology.IsOpenEmbedding g ∧ g 0 = x ∧
      (∀ u, g u = e.symm (boxBall (e x) ρ u)) ∧ (∀ u, boxBall (e x) ρ u ∈ O ∩ e.target) ∧
      ∃ h : MapsTo g ({0}ᶜ : Set (Fin p → ℝ)) ({x}ᶜ : Set M),
        relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) p (chartLocalClass p e x hx) =
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin p → ℝ)) ({x}ᶜ : Set M) g h).homologyMap p
            (localStandardClass p) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hO.inter e.open_target) (e x)
    ⟨hxO, e.map_source hx⟩
  have hb (u : Fin p → ℝ) : boxBall (e x) ρ u ∈ O ∩ e.target :=
    hball (boxBall_mem_ball _ hρ u)
  have hge : Topology.IsOpenEmbedding fun u => e.symm (boxBall (e x) ρ u) := by
    have h1 : Topology.IsOpenEmbedding fun u => (⟨boxBall (e x) ρ u, (hb u).2⟩ : e.target) :=
      (e.open_target.isOpenEmbedding_subtypeVal.of_comp_iff _).mp (isOpenEmbedding_boxBall _ _)
    exact e.symm.isOpenEmbedding_restrict.comp h1
  let g : C(Fin p → ℝ, M) := ⟨fun u => e.symm (boxBall (e x) ρ u), hge.continuous⟩
  have hg : Topology.IsOpenEmbedding g := hge
  have hg0 : g 0 = x := by
    change e.symm (boxBall (e x) ρ 0) = x
    rw [boxBall_zero]
    exact e.left_inv hx
  have key : ∀ y : M, g 0 = y → ∀ hy : y ∈ e.source, e y = e x →
      ∃ h : MapsTo g ({0}ᶜ : Set (Fin p → ℝ)) ({y}ᶜ : Set M),
        relativeEquivChains (TopCat.of M) ({y}ᶜ : Set M) p (chartLocalClass p e y hy) =
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin p → ℝ)) ({y}ᶜ : Set M) g h).homologyMap p
            (localStandardClass p) := by
    rintro y rfl hy hey
    have hm := mapsTo_compl_point g hg.injective 0
    refine ⟨hm, ?_⟩
    set c := (hg.toOpenPartialHomeomorph g).symm with hc
    have hcx : g 0 ∈ c.source := by
      change g 0 ∈ (hg.toOpenPartialHomeomorph g).target
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact mem_range_self _
    have hc0 : c (g 0) = 0 := hg.toOpenPartialHomeomorph_left_inv g
    have htr : ⇑(c.symm.trans e) = boxBall (e x) ρ :=
      funext fun u => e.right_inv (hb u).2
    have hd : fderiv ℝ (c.symm.trans e) (c (g 0)) =
        ρ • ContinuousLinearMap.id ℝ (Fin p → ℝ) := by
      rw [htr, hc0]
      exact (hasFDerivAt_boxBall _ hρ).fderiv
    have hpos : 0 < (fderiv ℝ (c.symm.trans e) (c (g 0))).det := by
      rw [hd]
      change 0 < LinearMap.det (ρ • (LinearMap.id : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hρ _
    rw [chartLocalClass_of_transition c e (g 0) hcx hy hpos.ne', sign_pos hpos,
      SignType.coe_one, one_smul]
    exact relativeEquivChains_chartLocalClass p g hg hm hcx
  obtain ⟨h, hcl⟩ := key x hg0 hx rfl
  exact ⟨ρ, hρ, g, hg, hg0, fun u => rfl, hb, h, hcl⟩

theorem HasLocalClass.zsmul {Z : Type} [TopologicalSpace Z] [T1Space Z] {z : Chains ℤ Z p} {x : Z}
    {e e' : OpenPartialHomeomorph Z (Fin p → ℝ)} {hx : x ∈ e.source} {hx' : x ∈ e'.source}
    (a : ℤ) (H : HasLocalClass z x e hx)
    (he : relativeEquivChains (TopCat.of Z) ({x}ᶜ : Set Z) p (chartLocalClass p e' x hx') =
      a • relativeEquivChains (TopCat.of Z) ({x}ᶜ : Set Z) p (chartLocalClass p e x hx)) :
    HasLocalClass (a • z) x e' hx' := by
  obtain ⟨h, hq⟩ := H
  have h' : (Chains.supportedComplex ℤ ({x}ᶜ : Set Z)).projection.f p (a • z) ∈
      (Relative.complex ℤ ({x}ᶜ : Set Z)).cycles p :=
    (congrArg (· ∈ (Relative.complex ℤ ({x}ᶜ : Set Z)).cycles p) (map_zsmul _ a z)).mpr
      (Submodule.smul_mem _ a h)
  refine ⟨h', ?_⟩
  rw [he, ← hq]
  change (Relative.complex ℤ ({x}ᶜ : Set Z)).quotientMap p ⟨_, h'⟩ =
    a • (Relative.complex ℤ ({x}ᶜ : Set Z)).quotientMap p ⟨_, h⟩
  rw [← map_zsmul]
  exact congrArg _ (Subtype.ext (map_zsmul _ a z))

theorem isOrientedZeroChain_of_reference {τ : C(Simplex m, ThomSpace q k Y)} {F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ}
    (c : Chains ℤ (zeroSet τ F) p)
    (h : ∀ (hr : r = p + k) (x : zeroSet τ F), (∀ i, 0 < x.1.1 i) →
      ∃ (e : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ)) (ε : ℤˣ)
        (H : IsFrameParametrization τ F hr x e ε),
        HasLocalClass ((orientationSign p * (ε : ℤ)) • c) x e H.1) :
    IsOrientedZeroChain τ F p c := by
  intro hr x e ε hx H
  obtain ⟨e₀, ε₀, H₀, h₀⟩ := h hr x hx
  have h1 := h₀.zsmul (hx' := H.1) ((ε₀ * ε : ℤˣ) : ℤ) (frameClass_eq H₀ H)
  have h2 : ((ε₀ * ε : ℤˣ) : ℤ) • ((orientationSign p * (ε₀ : ℤ)) • c) =
      (orientationSign p * (ε : ℤ)) • c := by
    rw [smul_smul]
    refine congrArg (· • c) ?_
    have h3 : (ε₀ : ℤ) * ε₀ = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [Units.val_mul]
    linear_combination (orientationSign p * (ε : ℤ)) * h3
  exact h2 ▸ h1

theorem exists_frameParametrization {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (hr : r = p + k) (x : zeroSet τ F)
    (hx : ∀ i, 0 < x.1.1 i) :
    ∃ (e : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ)) (ε : ℤˣ),
      IsFrameParametrization τ F hr x e ε := by
  subst hr
  have hxA : x ∈ ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))) := by
    rintro ⟨i, hi⟩
    exact (hx i).ne' hi
  obtain ⟨cs, -, hpar⟩ := h.exists_interior_chartedSpace F
  let := cs
  let x' : ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))) := ⟨x, hxA⟩
  have : Nonempty ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))) := ⟨x'⟩
  set e₀ := chartAt (Fin p → ℝ) x' with he₀
  have hx₀ : x' ∈ e₀.source := mem_chart_source _ x'
  set e := e₀.lift_openEmbedding (isOpen_compl_zeroEdge τ F) with he
  have hxe : x ∈ e.source := ⟨x', hx₀, rfl⟩
  rcases Nat.eq_zero_or_pos p with hp | hp
  · obtain ⟨A, hA⟩ := exists_hasFrameAt τ F x
    have hsur := (differentiableAt_coordinateVector h F x hx).2 A hA
    set D := fderiv ℝ (fun u => simplexCoordinates (e.symm u).1) (e x) with hD
    set B := zeroFrame τ F (simplexCoordinates x.1) A.1 with hB
    have hne : (normalMatrix (rfl : p+k = p+k) D B.transpose).det ≠ 0 := by
      subst hp
      have hD0 : D = 0 := ContinuousLinearMap.ext fun v => by
        rw [Subsingleton.elim v 0, map_zero, map_zero]
      choose v hv using fun j : Fin k => hsur (Pi.single j 1)
      have hBR : B * (Matrix.of fun l j => v j l) = 1 := by
        ext a b
        have h1 := congrFun (hv b) a
        rw [Matrix.one_apply, ← Pi.single_apply]
        exact h1
      have hBT : B * LinearMap.toMatrix' D.toLinearMap = 0 := by
        rw [hD0]
        simp
      have h1 := det_mul_transpose_pos B _ hBR
      intro h0
      have h2 : (normalMatrix (rfl : 0+k = 0+k) D B.transpose).det *
          (normalMatrix (rfl : 0+k = 0+k) D B.transpose).det ≠ 0 := by
        have h3 : (normalMatrix (rfl : 0+k = 0+k) D B.transpose).det *
            (normalMatrix (rfl : 0+k = 0+k) D B.transpose).det = (B * B.transpose).det := by
          have h4 : (normalMatrix (rfl : 0+k = 0+k) D B.transpose).transpose *
              normalMatrix (rfl : 0+k = 0+k) D B.transpose =
              (B * B.transpose).submatrix
                (finCongr (Nat.zero_add k)) (finCongr (Nat.zero_add k)) := by
            have h5 (l : Fin (0+k)) (j : Fin (0+k)) :
                normalMatrix (rfl : 0+k = 0+k) D B.transpose l j =
                  B (finCongr (Nat.zero_add k) j) l := by
              have h6 : splitIndex (rfl : 0+k = 0+k) j =
                  Sum.inr (finCongr (Nat.zero_add k) j) := by
                refine (finSumFinEquiv.symm_apply_eq).mpr (Fin.ext ?_)
                simp
              change fromCols (LinearMap.toMatrix' D.toLinearMap) B.transpose l
                (splitIndex (rfl : 0+k = 0+k) j) = _
              rw [h6]
              rfl
            ext a b
            rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
            refine Fintype.sum_equiv (finCongr rfl) _ _ fun l => ?_
            rw [transpose_apply, transpose_apply, h5, h5]
            rfl
          have h7 := congrArg Matrix.det h4
          rw [det_mul, det_transpose, det_submatrix_equiv_self] at h7
          exact h7
        rw [h3]
        exact h1.ne'
      exact h2 (by rw [h0, mul_zero])
    have hsmooth : ContDiffOn ℝ ∞ (fun u => simplexCoordinates (e.symm u).1) e.target := by
      subst hp
      intro u hu
      have hc : (fun u => simplexCoordinates (e.symm u).1) =
          fun _ => simplexCoordinates (e.symm u).1 :=
        funext fun v => by rw [Subsingleton.elim v u]
      rw [hc]
      exact contDiffWithinAt_const
    let ε : ℤˣ := if 0 < (normalMatrix (rfl : p+k = p+k) D B.transpose).det then 1 else -1
    refine ⟨e, ε, hxe, hsmooth, fun A' hA' => ?_⟩
    obtain ⟨g, hg, hAg⟩ := hA.exists_mul hA'
    have h1 := det_zeroFrame_mul τ F rfl (simplexCoordinates x.1) D A.1
      (mem_specialOrthogonalGroup_iff.mp hg).2
    rw [← hAg] at h1
    rw [← hD, h1, ← hB]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [show ε = -1 from ite_eq_right (not_lt.mpr hneg.le), Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_one_mul]
      exact neg_pos.mpr hneg
    · rw [show ε = 1 from ite_eq_left hpos, Units.val_one, Int.cast_one, one_mul]
      exact hpos
  · have H := hpar hp e₀ (chart_mem_atlas _ x') x' hx₀
    refine ⟨e, 1, hxe, H.2.1, fun A hA => ?_⟩
    rw [Units.val_one, Int.cast_one, one_mul]
    exact H.2.2 A hA

theorem exists_interior_charted {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (hr : r = p + k) (hp : 0 < p) :
    ∃ cs : ChartedSpace (Fin p → ℝ) ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))),
      (∀ e ∈ cs.atlas, ∀ e' ∈ cs.atlas, ∀ u ∈ (e.symm.trans e').source,
        0 < (fderiv ℝ (e.symm.trans e') u).det) ∧
      (∀ e ∈ cs.atlas, ∀ x ∈ e.source,
        IsFrameParametrization τ F hr x.1 (e.lift_openEmbedding (isOpen_compl_zeroEdge τ F)) 1) := by
  subst hr
  obtain ⟨cs, h1, h2⟩ := h.exists_interior_chartedSpace F
  refine ⟨cs, h1, fun e he x hx => ?_⟩
  have H := h2 hp e he x hx
  refine ⟨H.1, H.2.1, fun A hA => ?_⟩
  rw [Units.val_one, Int.cast_one, one_mul]
  exact H.2.2 A hA

def pointChain {Z : Type} [TopologicalSpace Z] (x : Z) : Chains ℤ Z 0 :=
  Chains.generator (ContinuousMap.const (Simplex 0) x)

theorem push_pointChain {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (f : C(Z, W))
    (x : Z) : Chains.push ℤ f 0 (pointChain x) = pointChain (f x) :=
  Chains.push_generator ℤ f _

def standardPointClass : Relative.Homology ℤ ({0}ᶜ : Set (Fin 0 → ℝ)) 0 :=
  (Relative.complex ℤ ({0}ᶜ : Set (Fin 0 → ℝ))).cycleClass
    ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin 0 → ℝ))).projection.f 0 (pointChain (0 : Fin 0 → ℝ)))
    (Complex.mem_cycles_zero _ _)

def pointSign : ℤ := RealLocalHomology.Cycles.topEquiv 0 standardPointClass

theorem isUnit_pointSign : IsUnit pointSign := by
  have hu : Unique (SingularSimplex (Fin 0 → ℝ) 0) :=
    ⟨⟨ContinuousMap.const _ 0⟩, fun f => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  set a : ℤ := (modelChain 0 : SingularSimplex (Fin 0 → ℝ) 0 →₀ ℤ)
    (ContinuousMap.const _ 0) with ha
  have hm : modelChain 0 = a • pointChain (0 : Fin 0 → ℝ) := by
    change modelChain 0 = a • Finsupp.single (ContinuousMap.const (Simplex 0) 0) (1 : ℤ)
    rw [Finsupp.smul_single_one]
    refine Finsupp.ext fun f => ?_
    obtain rfl : f = ContinuousMap.const (Simplex 0) (0 : Fin 0 → ℝ) :=
      ContinuousMap.ext fun _ => Subsingleton.elim _ _
    exact Finsupp.single_eq_same.symm
  have h : localStandardClass 0 = a • standardPointClass := by
    rw [← modelChain_class]
    change (Relative.complex ℤ ({0}ᶜ : Set (Fin 0 → ℝ))).quotientMap 0 ⟨_, modelChain_cycle 0⟩ =
      a • (Relative.complex ℤ ({0}ᶜ : Set (Fin 0 → ℝ))).quotientMap 0
        ⟨_, Complex.mem_cycles_zero _ _⟩
    rw [← map_zsmul]
    refine congrArg _ (Subtype.ext ?_)
    exact (congrArg ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin 0 → ℝ))).projection.f 0) hm).trans
      (map_zsmul _ a _)
  have h1 := congrArg (RealLocalHomology.Cycles.topEquiv 0) h
  rw [localStandardClass, LinearEquiv.apply_symm_apply, map_zsmul, smul_eq_mul] at h1
  exact IsUnit.of_mul_eq_one_right _ h1.symm

theorem pointSign_mul_self : pointSign * pointSign = 1 := by
  rcases Int.isUnit_iff.mp isUnit_pointSign with h | h <;> rw [h] <;> rfl

theorem localStandardClass_zero : localStandardClass 0 = pointSign • standardPointClass := by
  refine (RealLocalHomology.Cycles.topEquiv 0).injective ?_
  rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul]
  exact pointSign_mul_self.symm

theorem chartLocalClass_zero {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (Fin 0 → ℝ)) (x : M) (hx : x ∈ e.source) :
    relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) 0 (chartLocalClass 0 e x hx) =
      pointSign • (Relative.complex ℤ ({x}ᶜ : Set M)).cycleClass
        ((Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f 0 (pointChain x))
        (Complex.mem_cycles_zero _ _) := by
  obtain ⟨ρ, -, g, -, hg0, -, -, hm, h⟩ :=
    exists_box_parametrization e x hx univ isOpen_univ (mem_univ _)
  rw [h, localStandardClass_zero, map_zsmul]
  refine congrArg _ ?_
  unfold standardPointClass
  rw [ChainMap.homologyMap_cycleClass]
  refine congrArg ((Relative.complex ℤ ({x}ᶜ : Set M)).quotientMap 0) (Subtype.ext ?_)
  change (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f 0
    (Chains.push ℤ g 0 (pointChain (0 : Fin 0 → ℝ))) = _
  rw [push_pointChain, hg0]

theorem le_of_mem_zeroSet {τ : C(Simplex m, ThomSpace q k Y)} (h : IsTransverseSimplex τ)
    (d : ℕ) (G : ⦋d⦌ₛ ⟶ ⦋m⦌ₛ) (x : zeroSet τ G) : k ≤ d := by
  have interior {d : ℕ} (G : ⦋d⦌ₛ ⟶ ⦋m⦌ₛ) (x : zeroSet τ G) (hx : ∀ i, 0 < x.1.1 i) : k ≤ d := by
    obtain ⟨A, hA⟩ := exists_hasFrameAt τ G x
    have hs := (differentiableAt_coordinateVector h G x hx).2 A hA
    have h1 := LinearMap.finrank_le_finrank_of_surjective
      (f := Matrix.mulVecLin (zeroFrame τ G (simplexCoordinates x.1) A.1)) hs
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  induction d with
  | zero =>
    refine interior G x fun i => ?_
    have h1 := x.1.2.2
    rw [Fin.sum_univ_one] at h1
    rw [Fin.fin_one_eq_zero i, h1]
    exact one_pos
  | succ d ih =>
    by_cases hx : ∀ i, 0 < x.1.1 i
    · exact interior G x hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨i, y, -⟩ := (mem_zeroEdge_iff τ G x).mp ⟨i, le_antisymm hi (x.1.2.1 i)⟩
    exact (ih _ y).trans d.le_succ

theorem exists_zeroPointChain {τ : C(Simplex m, ThomSpace q k Y)} (h : IsTransverseSimplex τ)
    (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (hr : r = 0 + k) :
    ∃ c : Chains ℤ (zeroSet τ F) 0, IsOrientedZeroChain τ F 0 c := by
  classical
  have hint (x : zeroSet τ F) (i : Fin (r+1)) : 0 < x.1.1 i := by
    refine lt_of_le_of_ne (x.1.2.1 i) fun h0 => ?_
    cases r with
    | zero =>
      have h1 := x.1.2.2
      rw [Fin.sum_univ_one] at h1
      rw [Fin.fin_one_eq_zero i, h1] at h0
      exact zero_ne_one h0
    | succ r =>
      obtain ⟨j, y, -⟩ := (mem_zeroEdge_iff τ F x).mp ⟨i, h0.symm⟩
      have h1 := le_of_mem_zeroSet h r _ y
      omega
  choose e ε H using fun x => exists_frameParametrization h F hr x (hint x)
  have : DiscreteTopology (zeroSet τ F) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    have hs : (e x).source = {x} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨(H x).1, fun y hy => ?_⟩
      exact (e x).injOn hy (H x).1 (Subsingleton.elim _ _)
    rw [← hs]
    exact (e x).open_source
  have : Finite (zeroSet τ F) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (zeroSet τ F)
  refine ⟨∑ x, (pointSign * (ε x : ℤ)) • pointChain x,
    isOrientedZeroChain_of_reference _ fun _ x _ => ⟨e x, ε x, H x, ?_⟩⟩
  set w := ∑ y, (pointSign * (ε y : ℤ)) • pointChain y with hw
  set P := (Chains.supportedComplex ℤ ({x}ᶜ : Set (zeroSet τ F))).projection.f 0 with hP
  have h1 : P w = (pointSign * (ε x : ℤ)) • P (pointChain x) := by
    refine (map_sum P _ _).trans ((Finset.sum_eq_single x (fun y _ hy => ?_) ?_).trans
      (map_zsmul _ _ _))
    · refine (map_zsmul _ _ _).trans ?_
      have h0 : P (pointChain y) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Chains.generator_mem_supported fun _ => hy)
      rw [h0, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : P ((orientationSign 0 * (ε x : ℤ)) • w) = pointSign • P (pointChain x) := by
    have h3 : (ε x : ℤ) * (ε x : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [show orientationSign 0 = 1 from rfl, one_mul]
    refine (map_zsmul _ _ _).trans ?_
    rw [h1, smul_smul]
    refine congrArg (· • P (pointChain x)) ?_
    linear_combination pointSign * h3
  refine ⟨Complex.mem_cycles_zero _ _, ?_⟩
  rw [chartLocalClass_zero]
  change (Relative.complex ℤ ({x}ᶜ : Set (zeroSet τ F))).quotientMap 0 ⟨_, _⟩ =
    pointSign • (Relative.complex ℤ ({x}ᶜ : Set (zeroSet τ F))).quotientMap 0 ⟨_, _⟩
  rw [← map_zsmul]
  exact congrArg _ (Subtype.ext h2)

def faceCone (i : Fin (t+2)) (z : Simplex t) (s : unitInterval) : Simplex (t+1) :=
  simplexSegment (facet i z) (FunctionSimplex.stdSimplex.vertex i) s

theorem faceCone_apply (i : Fin (t+2)) (z : Simplex t) (s : unitInterval) (w : Fin (t+2)) :
    (faceCone i z s).1 w =
      (1 - (s : ℝ)) * (facet i z).1 w + s * (Pi.single i 1 : Fin (t+2) → ℝ) w := rfl

theorem faceCone_apply_self (i : Fin (t+2)) (z : Simplex t) (s : unitInterval) :
    (faceCone i z s).1 i = s := by
  rw [faceCone_apply, facet_apply_self, mul_zero, zero_add, Pi.single_eq_same, mul_one]

theorem faceCone_apply_succAbove (i : Fin (t+2)) (z : Simplex t) (s : unitInterval)
    (j : Fin (t+1)) : (faceCone i z s).1 (i.succAbove j) = (1 - (s : ℝ)) * z.1 j := by
  rw [faceCone_apply, facet_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne i j), mul_zero,
    add_zero]

theorem continuous_faceCone_comp {X : Type*} [TopologicalSpace X] (i : Fin (t+2))
    {z : X → Simplex t} {s : X → unitInterval} (hz : Continuous z) (hs : Continuous s) :
    Continuous fun x => faceCone i (z x) (s x) := by
  have h₁ : Continuous fun x => ((s x : unitInterval) : ℝ) := continuous_subtype_val.comp hs
  have h₂ : Continuous fun x => (facet i (z x)).1 :=
    continuous_subtype_val.comp ((facet i).continuous.comp hz)
  have h : Continuous fun x => (1 - (s x : ℝ)) • (facet i (z x)).1 +
      (s x : ℝ) • (Pi.single i 1 : Fin (t+2) → ℝ) :=
    ((continuous_const.sub h₁).smul h₂).add (h₁.smul continuous_const)
  exact h.subtype_mk fun x => (faceCone i (z x) (s x)).2

def faceRetract (i : Fin (t+2)) (x : Simplex (t+1)) (hx : x.1 i < 1) : Simplex t :=
  ⟨fun j => x.1 (i.succAbove j) / (1 - x.1 i),
    fun _ => div_nonneg (x.2.1 _) (sub_pos.mpr hx).le, by
    have h := x.2.2
    rw [Fin.sum_univ_succAbove _ i] at h
    rw [← Finset.sum_div, div_eq_one_iff_eq (sub_pos.mpr hx).ne']
    linear_combination h⟩

theorem faceCone_faceRetract (i : Fin (t+2)) (x : Simplex (t+1)) (hx : x.1 i < 1)
    (s : unitInterval) (hs : (s : ℝ) = x.1 i) : faceCone i (faceRetract i x hx) s = x := by
  refine Subtype.ext (funext fun w => ?_)
  cases w using Fin.succAboveCases i with
  | x => rw [faceCone_apply_self, hs]
  | p j =>
    rw [faceCone_apply_succAbove, hs]
    exact mul_div_cancel₀ _ (sub_pos.mpr hx).ne'

theorem faceRetract_faceCone (i : Fin (t+2)) (z : Simplex t) (s : unitInterval)
    (hx : (faceCone i z s).1 i < 1) : faceRetract i (faceCone i z s) hx = z := by
  refine Subtype.ext (funext fun j => ?_)
  change (faceCone i z s).1 (i.succAbove j) / (1 - (faceCone i z s).1 i) = z.1 j
  rw [faceCone_apply_self] at hx ⊢
  rw [faceCone_apply_succAbove, mul_div_cancel_left₀ _ (sub_pos.mpr hx).ne']

theorem apply_faceCone {α : Type*} {τ : Simplex (t+1) → α} {δ₀ : ℝ}
    (hprod : ∀ (i : Fin (t+2)) (x y : Simplex (t+1)), x.1 i < δ₀ → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) → τ x = τ y)
    (i : Fin (t+2)) (z : Simplex t) (s : unitInterval) (hs : (s : ℝ) < δ₀) :
    τ (faceCone i z s) = τ (facet i z) := by
  refine hprod i _ _ (by rwa [faceCone_apply_self]) (facet_apply_self i z) fun j hj => ?_
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
  rw [faceCone_apply_self, faceCone_apply_succAbove, facet_apply_succAbove, mul_comm]

theorem exists_faceHalfSpace {τ : C(Simplex m, ThomSpace q k Y)} (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ)
    {δ₀ δ : ℝ} (hδ : 0 < δ) (hδ0 : δ < δ₀) (hδ1 : δ < 1)
    (hprod : ∀ (i : Fin (t+2)) (x y : Simplex (t+1)), x.1 i < δ₀ → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) →
        τ (simplexFace F x) = τ (simplexFace F y))
    (i : Fin (t+2)) (g : C(Fin n → ℝ, zeroSet τ (facetMorphism i ≫ F)))
    (hg : Topology.IsOpenEmbedding g) :
    ∃ f : C(NNReal × (Fin n → ℝ), zeroSet τ F), Topology.IsOpenEmbedding f ∧
      ∀ a u, ∃ s : unitInterval, (s : ℝ) = δ * halfLineMap a ∧
        (f (a, u)).1 = faceCone i (g u).1 s := by
  have hface (z : Simplex t) : simplexFace (facetMorphism i ≫ F) z = simplexFace F (facet i z) :=
    simplexFace_comp _ _ z
  have hcone (z : Simplex t) (s : unitInterval) (hs : (s : ℝ) < δ₀) :
      τ (simplexFace F (faceCone i z s)) = τ (simplexFace (facetMorphism i ≫ F) z) := by
    rw [hface]
    exact apply_faceCone (τ := fun x => τ (simplexFace F x)) hprod i z s hs
  have hsc (s : unitInterval) : δ * (s : ℝ) ∈ unitInterval :=
    ⟨mul_nonneg hδ.le s.2.1,
      (mul_le_mul hδ1.le s.2.2 s.2.1 zero_le_one).trans_eq (one_mul 1)⟩
  let sc (s : unitInterval) : unitInterval := ⟨δ * s, hsc s⟩
  have hsc_lt (s : unitInterval) (hs : (s : ℝ) < 1) : ((sc s : unitInterval) : ℝ) < δ :=
    (mul_lt_mul_of_pos_left hs hδ).trans_eq (mul_one δ)
  have hsc_cont : Continuous sc := (continuous_const.mul continuous_subtype_val).subtype_mk _
  let S : Set (unitInterval × zeroSet τ (facetMorphism i ≫ F)) := {p | (p.1 : ℝ) < 1}
  have hS : IsOpen S := isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
  let O : Set (zeroSet τ F) := {x | x.1.1 i < δ}
  have hO : IsOpen O := isOpen_lt ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
  have hzero (p : S) : faceCone i p.1.2.1 (sc p.1.1) ∈ zeroSet τ F := by
    change ThomSpace.height (τ (simplexFace F (faceCone i p.1.2.1 (sc p.1.1)))) = 0
    rw [hcone _ _ ((hsc_lt _ p.2).trans hδ0)]
    exact p.1.2.2
  have hlt (x : O) : x.1.1.1 i < 1 := lt_trans x.2 hδ1
  have hretract (x : O) : faceRetract i x.1.1 (hlt x) ∈ zeroSet τ (facetMorphism i ≫ F) := by
    change ThomSpace.height (τ (simplexFace (facetMorphism i ≫ F) _)) = 0
    have hs : (⟨x.1.1.1 i, x.1.1.2.1 i, (hlt x).le⟩ : unitInterval).1 < δ₀ := lt_trans x.2 hδ0
    rw [← hcone _ _ hs, faceCone_faceRetract i x.1.1 (hlt x) _ rfl]
    exact x.1.2
  have hq (x : O) : x.1.1.1 i / δ ∈ unitInterval :=
    ⟨div_nonneg (x.1.1.2.1 i) hδ.le, (div_le_one hδ).mpr (le_of_lt x.2)⟩
  have hcoord : Continuous fun x : O => x.1.1.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  let Ψ : S ≃ₜ O :=
    { toFun := fun p => ⟨⟨_, hzero p⟩, by
        change (faceCone i p.1.2.1 (sc p.1.1)).1 i < δ
        rw [faceCone_apply_self]
        exact hsc_lt _ p.2⟩
      invFun := fun x => ⟨(⟨x.1.1.1 i / δ, hq x⟩, ⟨_, hretract x⟩), (div_lt_one hδ).mpr x.2⟩
      left_inv := fun p => by
        have h1 : (faceCone i p.1.2.1 (sc p.1.1)).1 i = δ * p.1.1 := faceCone_apply_self _ _ _
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · change (faceCone i p.1.2.1 (sc p.1.1)).1 i / δ = p.1.1
          rw [h1, mul_div_cancel_left₀ _ hδ.ne']
        · exact faceRetract_faceCone i p.1.2.1 (sc p.1.1) (by
            rw [h1]
            exact lt_trans (hsc_lt _ p.2) hδ1)
      right_inv := fun x => by
        refine Subtype.ext (Subtype.ext ?_)
        exact faceCone_faceRetract i x.1.1 (hlt x) _ (mul_div_cancel₀ _ hδ.ne')
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_faceCone_comp i
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          (hsc_cont.comp (continuous_fst.comp continuous_subtype_val))
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
          (hcoord.div_const δ) _) (Continuous.subtype_mk (Continuous.subtype_mk
            (continuous_pi fun j => ?_) _) _)) _
        refine Continuous.div ((continuous_apply (i.succAbove j)).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
          (continuous_const.sub hcoord) fun x => (sub_pos.mpr (hlt x)).ne' }
  let G : NNReal × (Fin n → ℝ) → S := fun p => ⟨(halfLineMap p.1, g p.2), halfLineMap_lt_one p.1⟩
  have hG : Topology.IsOpenEmbedding G := by
    refine (hS.isOpenEmbedding_subtypeVal.of_comp_iff G).mp ?_
    have e : Subtype.val ∘ G = Prod.map halfLineMap g := rfl
    rw [e]
    exact isOpenEmbedding_halfLineMap.prodMap hg
  have hf := hO.isOpenEmbedding_subtypeVal.comp (Ψ.isOpenEmbedding.comp hG)
  refine ⟨⟨_, hf.continuous⟩, hf, fun a u => ⟨sc (halfLineMap a), rfl, rfl⟩⟩

theorem dense_zeroEdge_facets {τ : C(Simplex m, ThomSpace q k Y)} (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ)
    {δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hprod : ∀ (i : Fin (t+2)) (x y : Simplex (t+1)), x.1 i < δ₀ → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) →
        τ (simplexFace F x) = τ (simplexFace F y)) :
    Dense (X := ↥(zeroEdge τ F)) {a | ∀ i j, a.1.1.1 i = 0 → a.1.1.1 j = 0 → i = j} := by
  classical
  let S : Set ↥(zeroEdge τ F) := {a | ∀ i j, a.1.1.1 i = 0 → a.1.1.1 j = 0 → i = j}
  change Dense S
  let zeros (a : zeroEdge τ F) : Finset (Fin (t+2)) := Finset.univ.filter fun l => a.1.1.1 l = 0
  have key (N : ℕ) : ∀ a : zeroEdge τ F, (zeros a).card = N → a ∈ closure S := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a ha
      by_cases haS : a ∈ S
      · exact subset_closure haS
      obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j, a.1.1.1 i = 0 ∧ a.1.1.1 j = 0 ∧ i ≠ j := by
        by_contra hc
        refine haS fun i j hi hj => ?_
        by_contra hij
        exact hc ⟨i, j, hi, hj, hij⟩
      have hj1 : a.1.1.1 j < 1 := hj ▸ one_pos
      set z := faceRetract j a.1.1 hj1 with hz
      have haz : faceCone j z 0 = a.1.1 := faceCone_faceRetract j a.1.1 hj1 0 hj.symm
      set δ := min (δ₀ / 2) (1 / 2) with hδ
      have hδpos : 0 < δ := lt_min (half_pos hδ0) (by norm_num)
      have hδlt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let sc (s : unitInterval) : unitInterval :=
        ⟨δ * s, mul_nonneg hδpos.le s.2.1,
          (mul_le_mul hδ1.le s.2.2 s.2.1 zero_le_one).trans_eq (one_mul 1)⟩
      have hsc (s : unitInterval) : ((sc s : unitInterval) : ℝ) ≤ δ :=
        (mul_le_mul_of_nonneg_left s.2.2 hδpos.le).trans_eq (mul_one δ)
      have hmem (s : unitInterval) : faceCone j z (sc s) ∈ zeroSet τ F := by
        change ThomSpace.height (τ (simplexFace F (faceCone j z (sc s)))) = 0
        rw [apply_faceCone (τ := fun x => τ (simplexFace F x)) hprod j z (sc s)
          (lt_of_le_of_lt (hsc s) hδlt)]
        have h0 : faceCone j z 0 = facet j z := Subtype.ext (funext fun w => by
          rw [faceCone_apply]
          simp)
        rw [← h0, haz]
        exact a.1.2
      have hcoord (s : unitInterval) (l : Fin (t+2)) (hl : l ≠ j) :
          (faceCone j z (sc s)).1 l = (1 - ((sc s : unitInterval) : ℝ)) * a.1.1.1 l := by
        obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
        rw [faceCone_apply_succAbove, ← haz, faceCone_apply_succAbove]
        simp
      have hedge (s : unitInterval) : (⟨_, hmem s⟩ : zeroSet τ F) ∈ zeroEdge τ F :=
        ⟨i, show (faceCone j z (sc s)).1 i = 0 by rw [hcoord s i hij, hi, mul_zero]⟩
      let path (s : unitInterval) : zeroEdge τ F := ⟨⟨_, hmem s⟩, hedge s⟩
      have hpath : Continuous path := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_faceCone_comp j continuous_const
          ((continuous_const.mul continuous_subtype_val).subtype_mk _)
      have hpath0 : path 0 = a := by
        refine Subtype.ext (Subtype.ext ?_)
        change faceCone j z (sc 0) = a.1.1
        rw [show sc 0 = 0 from Subtype.ext (mul_zero δ), haz]
      have hpos (s : unitInterval) (hs : 0 < (s : ℝ)) : path s ∈ closure S := by
        have hs' : 0 < ((sc s : unitInterval) : ℝ) := mul_pos hδpos hs
        refine ih _ ?_ (path s) rfl
        rw [← ha]
        refine Finset.card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
        · have hl' : (faceCone j z (sc s)).1 l = 0 := (Finset.mem_filter.mp hl).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hlj : l ≠ j := fun e => by
            rw [e, faceCone_apply_self] at hl'
            exact hs'.ne' hl'
          rw [hcoord s l hlj] at hl'
          exact (mul_eq_zero.mp hl').resolve_left
            (sub_pos.mpr (lt_of_le_of_lt (hsc s) hδ1)).ne'
        · have h1 := Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
          have h2 : (faceCone j z (sc s)).1 j = 0 := h1.2
          rw [faceCone_apply_self] at h2
          exact hs'.ne' h2
      let u (N : ℕ) : unitInterval := ⟨1 / ((N : ℝ) + 1), by positivity,
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg N))⟩
      have hu : Tendsto u atTop (𝓝 0) :=
        tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
      have ht : Tendsto (fun N => path (u N)) atTop (𝓝 a) :=
        hpath0 ▸ (hpath.tendsto 0).comp hu
      have h1 := mem_closure_of_tendsto (s := closure S) ht (Eventually.of_forall fun N =>
        hpos (u N) (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity))
      rwa [closure_closure] at h1
  exact fun a => key _ a rfl

theorem mem_cycles_of_push {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X, Z))
    (hf : Function.Injective f) (n : ℕ) (c : Chains ℤ X n)
    (h : Chains.push ℤ f n c ∈ (singularComplex ℤ Z).cycles n) :
    c ∈ (singularComplex ℤ X).cycles n := by
  cases n with
  | zero => exact Complex.mem_cycles_zero _ _
  | succ n =>
    change Chains.boundary ℤ n c = 0
    apply Chains.injective_push ℤ f hf n
    rw [map_zero, Chains.push_boundary]
    exact h

theorem relativeEquivChains_embedding {M : Type} [TopologicalSpace M] [T2Space M]
    (g : C(Fin p → ℝ, M)) (hg : Topology.IsOpenEmbedding g) (x : M) (hx : g 0 = x)
    (hm : MapsTo g ({0}ᶜ : Set (Fin p → ℝ)) ({x}ᶜ : Set M))
    (hs : x ∈ (hg.toOpenPartialHomeomorph g).symm.source) :
    relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) p
        (chartLocalClass p (hg.toOpenPartialHomeomorph g).symm x hs) =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin p → ℝ)) ({x}ᶜ : Set M) g hm).homologyMap p
        (localStandardClass p) := by
  subst hx
  exact relativeEquivChains_chartLocalClass p g hg hm hs

theorem IsFrameParametrization.comp_box {τ : C(Simplex m, ThomSpace q k Y)} {F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ}
    {hr : r = p + k} {x : zeroSet τ F} {e : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ)}
    {ε : ℤˣ} (H : IsFrameParametrization τ F hr x e ε) {ρ : ℝ} (hρ : 0 < ρ)
    (g : C(Fin p → ℝ, zeroSet τ F)) (hg : Topology.IsOpenEmbedding g) (hg0 : g 0 = x)
    (hval : ∀ u, g u = e.symm (boxBall (e x) ρ u)) (hmem : ∀ u, boxBall (e x) ρ u ∈ e.target) :
    IsFrameParametrization τ F hr x (hg.toOpenPartialHomeomorph g).symm ε := by
  set c := (hg.toOpenPartialHomeomorph g).symm with hc
  have hxc : x ∈ c.source := by
    change x ∈ (hg.toOpenPartialHomeomorph g).target
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨0, hg0⟩
  have hc0 : c x = 0 := by
    rw [← hg0]
    exact hg.toOpenPartialHomeomorph_left_inv g
  set Φ : (Fin p → ℝ) → (Fin r → ℝ) := fun u => simplexCoordinates (e.symm u).1 with hΦ
  have hcomp : (fun u => simplexCoordinates (c.symm u).1) = Φ ∘ boxBall (e x) ρ :=
    funext fun u => congrArg (fun z : zeroSet τ F => simplexCoordinates z.1) (hval u)
  have hΦs (u : Fin p → ℝ) : ContDiffAt ℝ ∞ Φ (boxBall (e x) ρ u) :=
    H.2.1.contDiffAt (e.open_target.mem_nhds (hmem u))
  have hs : ContDiff ℝ ∞ (Φ ∘ boxBall (e x) ρ) := contDiff_iff_contDiffAt.mpr fun u =>
    (hΦs u).comp u (contDiff_boxBall _ _).contDiffAt
  refine ⟨hxc, hcomp ▸ hs.contDiffOn, fun A hA => ?_⟩
  have hΦ0 : DifferentiableAt ℝ Φ (e x) := by
    have h := (hΦs 0).differentiableAt (by simp)
    rwa [boxBall_zero] at h
  have hd : fderiv ℝ (fun u => simplexCoordinates (c.symm u).1) (c x) =
      (fderiv ℝ Φ (e x)).comp (ρ • ContinuousLinearMap.id ℝ (Fin p → ℝ)) := by
    rw [hcomp, hc0]
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (e x)) (boxBall (e x) ρ 0) := by
      rw [boxBall_zero]
      exact hΦ0.hasFDerivAt
    exact (h1.comp 0 (hasFDerivAt_boxBall _ hρ)).fderiv
  rw [hd, det_normalMatrix_comp]
  have h2 : (ρ • ContinuousLinearMap.id ℝ (Fin p → ℝ)).det = ρ ^ p := by
    change LinearMap.det (ρ • (LinearMap.id : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  rw [h2, ← mul_assoc]
  exact mul_pos (H.2.2 A hA) (pow_pos hρ _)

theorem exists_interior_reference {τ : C(Simplex m, ThomSpace q k Y)} {F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ}
    {n : ℕ} (hr : r = n + 1 + k)
    [ChartedSpace (Fin (n+1) → ℝ) ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F)))]
    (hpar : ∀ e ∈ atlas (Fin (n+1) → ℝ) ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))),
      ∀ x ∈ e.source, IsFrameParametrization τ F hr x.1
        (e.lift_openEmbedding (isOpen_compl_zeroEdge τ F)) 1)
    (x : zeroSet τ F) (hx : x ∉ zeroEdge τ F) :
    ∃ (e : OpenPartialHomeomorph (zeroSet τ F) (Fin (n+1) → ℝ))
      (H : IsFrameParametrization τ F hr x e 1),
      relativeEquivChains (TopCat.of (zeroSet τ F)) ({x}ᶜ : Set (zeroSet τ F)) (n+1)
          (chartLocalClass (n+1) e x H.1) =
        ManifoldCollar.interiorClass (W := TopCat.of (zeroSet τ F)) (A := zeroEdge τ F) n x hx := by
  let x' : ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))) := ⟨x, hx⟩
  have : Nonempty ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))) := ⟨x'⟩
  set c₀ := chartAt (Fin (n+1) → ℝ) x' with hc₀
  have hx₀ : x' ∈ c₀.source := mem_chart_source _ x'
  obtain ⟨ρ, hρ, g₀, hg₀, hg₀0, hval, hmem, hm₀, hcl⟩ :=
    exists_box_parametrization c₀ x' hx₀ univ isOpen_univ (mem_univ _)
  set E := c₀.lift_openEmbedding (isOpen_compl_zeroEdge τ F) with hE
  have HE : IsFrameParametrization τ F hr x E 1 := hpar c₀ (chart_mem_atlas _ x') x' hx₀
  have hEx : E x = c₀ x' :=
    c₀.lift_openEmbedding_apply (isOpen_compl_zeroEdge τ F) (x := x')
  let ι : C(((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))), zeroSet τ F) :=
    ⟨fun z => z.1, continuous_subtype_val⟩
  have hG : Topology.IsOpenEmbedding (ι.comp g₀) := (isOpen_compl_zeroEdge τ F).comp hg₀
  have hG0 : (ι.comp g₀) 0 = x := congrArg Subtype.val hg₀0
  have H : IsFrameParametrization τ F hr x (hG.toOpenPartialHomeomorph (ι.comp g₀)).symm 1 := by
    refine HE.comp_box hρ (ι.comp g₀) hG hG0 (fun u => ?_) fun u => ?_
    · rw [hEx]
      exact congrArg Subtype.val (hval u)
    · rw [hEx]
      exact (hmem u).2
  refine ⟨_, H, ?_⟩
  have hιm : MapsTo ι ({x'}ᶜ : Set ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))))
      ({x}ᶜ : Set (zeroSet τ F)) := fun y hy h => hy (Subtype.ext h)
  have hGm : MapsTo (ι.comp g₀) ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({x}ᶜ : Set (zeroSet τ F)) :=
    hιm.comp hm₀
  rw [relativeEquivChains_embedding (ι.comp g₀) hG x hG0 hGm H.1,
    ← relativeInducedMap_comp g₀ ι hm₀ hιm, ← hcl]
  rfl

theorem simplexCoordinates_faceCone (i : Fin (t+2)) (z : Simplex t) (s : unitInterval) :
    simplexCoordinates (faceCone i z s) =
      (1 - (s : ℝ)) • facePoint i (simplexCoordinates z) + (s : ℝ) • vertexCoordinates i := by
  have h : (facet i z).1 = Fin.insertNth (α := fun _ => ℝ) i 0 z.1 := by
    funext w
    cases w using Fin.succAboveCases i with
    | x => rw [facet_apply_self, Fin.insertNth_apply_same]
    | p j => rw [facet_apply_succAbove, Fin.insertNth_apply_succAbove]
  funext l
  change (1 - (s : ℝ)) * (facet i z).1 l.succ + s * (Pi.single i 1 : Fin (t+2) → ℝ) l.succ =
    (1 - (s : ℝ)) * Fin.insertNth (α := fun _ => ℝ) i 0
      (barycentric (simplexCoordinates z)) l.succ + s * vertexCoordinates i l
  rw [h, show barycentric (simplexCoordinates z) = z.1 from barycentric_simplexTail z,
    Pi.single_apply]
  rfl

theorem barycentric_faceCoordinates (i : Fin (t+2)) (c : Fin t → ℝ) (s : ℝ)
    (w : Fin (t+2)) :
    barycentric ((1 - s) • facePoint i c + s • vertexCoordinates i) w =
      (1 - s) * Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric c) w +
        s * (if w = i then 1 else 0) := by
  set f : Fin (t+2) → ℝ := fun w =>
    (1 - s) * Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric c) w +
      s * (if w = i then 1 else 0) with hf
  have hsum : ∑ w, f w = 1 := by
    have h1 : ∑ w, Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric c) w = 1 := by
      rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_add]
      simp only [Fin.insertNth_apply_succAbove]
      exact sum_barycentric c
    have h2 : ∑ w : Fin (t+2), (if w = i then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq']
      exact ite_eq_left (Finset.mem_univ i)
    rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
    ring
  have hs : (1 - s) • facePoint i c + s • vertexCoordinates i = fun l => f l.succ := rfl
  have h : barycentric (fun l : Fin (t+1) => f l.succ) = f := by
    funext w
    cases w using Fin.cases with
    | zero =>
      change 1 - ∑ l : Fin (t+1), f l.succ = f 0
      rw [Fin.sum_univ_succ] at hsum
      linear_combination -hsum
    | succ l => rfl
  rw [hs, h]

def retractCoordinates (i : Fin (t+2)) (c : Fin (t+1) → ℝ) : Fin t → ℝ :=
  fun j => barycentric c (i.succAbove j.succ) / (1 - barycentric c i)

theorem differentiableAt_retractCoordinates (i : Fin (t+2)) (c : Fin (t+1) → ℝ)
    (hc : barycentric c i ≠ 1) : DifferentiableAt ℝ (retractCoordinates i) c := by
  refine differentiableAt_pi.mpr fun j => ?_
  have h1 : DifferentiableAt ℝ (fun c => barycentric c (i.succAbove j.succ)) c :=
    (contDiff_barycentric _).differentiable (by simp) c
  have h2 : DifferentiableAt ℝ (fun c => 1 - barycentric c i) c :=
    ((contDiff_barycentric i).differentiable (by simp) c).const_sub 1
  exact h1.mul (h2.inv (sub_ne_zero.mpr hc.symm))

theorem retractCoordinates_cone (i : Fin (t+2)) (c : Fin t → ℝ) (s : ℝ) (hs : s ≠ 1) :
    retractCoordinates i ((1 - s) • facePoint i c + s • vertexCoordinates i) = c := by
  funext j
  unfold retractCoordinates
  rw [barycentric_faceCoordinates, barycentric_faceCoordinates, Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_same, ite_eq_right (Fin.succAbove_ne _ _), ite_eq_left rfl, mul_zero,
    add_zero, mul_zero, zero_add, mul_one]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs.symm)

theorem coordinatesSimplex_simplexCoordinates (x : Simplex r) :
    coordinatesSimplex (simplexCoordinates x) = x :=
  (dite_eq_left (simplexTail_mem x)).trans (coordinatePoint_simplexTail x)

theorem coordinateVector_zeroSet (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : zeroSet τ F) : coordinateVector τ F (simplexCoordinates x.1) = 0 := by
  unfold coordinateVector
  rw [coordinatesSimplex_simplexCoordinates]
  have h0 : ThomSpace.height (τ (simplexFace F x.1)) = 0 := x.2
  have hd := ThomSpace.data_of_height_lt (show ThomSpace.height (τ (simplexFace F x.1)) < 1 by
    rw [h0]
    exact one_pos)
  rw [← norm_eq_zero, hd.2.2.2.2, h0]

theorem exists_halfSpace_box {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (f : C(NNReal × (Fin n → ℝ), Z)) (hf : Topology.IsOpenEmbedding f) :
    ∃ G : C(Fin (n+1) → ℝ, Z), Topology.IsOpenEmbedding G ∧
      G 0 = f (1/4, 0) ∧
      (∀ y : Fin (n+1) → ℝ, 0 < boxBall 0 (1/8) y 0 + 1/4) ∧
      (∀ y, G y = f (Real.toNNReal (boxBall 0 (1/8) y 0 + 1/4), Fin.tail (boxBall 0 (1/8) y))) ∧
      ∃ hm : MapsTo G ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set Z),
        ∀ hhm : MapsTo (halfCoordinates f) ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set Z),
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))
            ({f (1/4, 0)}ᶜ : Set Z) G hm).homologyMap (n+1) (localStandardClass (n+1)) =
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))
            ({f (1/4, 0)}ᶜ : Set Z) (halfCoordinates f) hhm).homologyMap (n+1)
              (localStandardClass (n+1)) := by
  set x := f (1/4, 0) with hx
  have h18 : (0 : ℝ) < 1/8 := by norm_num
  set β₀ : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) := boxBall 0 (1/8) with hβ₀
  have hβ₀c : Continuous β₀ := (contDiff_boxBall _ _).continuous
  have hβ₀0 : β₀ 0 = 0 := boxBall_zero _ _
  have hβ₀pos (y : Fin (n+1) → ℝ) : 0 < β₀ y 0 + 1/4 := by
    have h1 := (dist_pi_lt_iff h18).mp (boxBall_mem_ball (0 : Fin (n+1) → ℝ) h18 y) 0
    rw [Pi.zero_apply, Real.dist_eq, sub_zero] at h1
    have h2 := (abs_lt.mp h1).1
    change -(1/8 : ℝ) < β₀ y 0 at h2
    linarith
  let μ : (Fin (n+1) → ℝ) → NNReal × (Fin n → ℝ) :=
    fun y => (Real.toNNReal (β₀ y 0 + 1/4), Fin.tail (β₀ y))
  have hμc : Continuous μ :=
    (continuous_real_toNNReal.comp (((continuous_apply 0).comp hβ₀c).add continuous_const)).prodMk
      (continuous_pi fun j => (continuous_apply j.succ).comp hβ₀c)
  let κ : (Fin (n+1) → ℝ) ≃ₜ ℝ × (Fin n → ℝ) :=
    { toFun := fun v => (v 0 + 1/4, Fin.tail v)
      invFun := fun p => Fin.cons (p.1 - 1/4) p.2
      left_inv := fun v => by
        change Fin.cons (v 0 + 1/4 - 1/4) (Fin.tail v) = v
        rw [add_sub_cancel_right, Fin.cons_self_tail]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · change p.1 - 1/4 + 1/4 = p.1
          exact sub_add_cancel _ _
        · exact Fin.tail_cons (α := fun _ => ℝ) (p.1 - 1/4) p.2
      continuous_toFun := ((continuous_apply 0).add continuous_const).prodMk
        (continuous_pi fun j => continuous_apply j.succ)
      continuous_invFun := by
        refine continuous_pi fun j => ?_
        cases j using Fin.cases with
        | zero => exact continuous_fst.sub continuous_const
        | succ j => exact (continuous_apply j).comp continuous_snd }
  have hμe : Prod.map ((↑) : NNReal → ℝ) id ∘ μ = κ ∘ β₀ :=
    funext fun y => Prod.ext (Real.coe_toNNReal _ (hβ₀pos y).le) rfl
  have hμinj : Function.Injective (Prod.map ((↑) : NNReal → ℝ) (id : (Fin n → ℝ) → _)) :=
    NNReal.coe_injective.prodMap Function.injective_id
  have hκβ : Topology.IsOpenEmbedding (κ ∘ β₀) :=
    κ.isOpenEmbedding.comp (isOpenEmbedding_boxBall _ _)
  have hμ : Topology.IsOpenEmbedding μ := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hμc (fun a b hab => ?_)
      fun U hU => ?_
    · refine hκβ.injective ?_
      rw [← hμe]
      exact congrArg (Prod.map ((↑) : NNReal → ℝ) id) hab
    · have e : μ '' U = Prod.map ((↑) : NNReal → ℝ) id ⁻¹' ((κ ∘ β₀) '' U) := by
        rw [← hμe, image_comp, hμinj.preimage_image]
      rw [e]
      exact (hκβ.isOpenMap U hU).preimage
        (NNReal.continuous_coe.prodMap continuous_id)
  let G : C(Fin (n+1) → ℝ, Z) := f.comp ⟨μ, hμc⟩
  have hG : Topology.IsOpenEmbedding G := hf.comp hμ
  have hG0 : G 0 = x := by
    change f (Real.toNNReal (β₀ 0 0 + 1/4), Fin.tail (β₀ 0)) = f (1/4, 0)
    rw [hβ₀0]
    refine congrArg f (Prod.ext (NNReal.coe_injective ?_) rfl)
    change ((Real.toNNReal (0 + 1/4) : NNReal) : ℝ) = ((1/4 : NNReal) : ℝ)
    rw [Real.coe_toNNReal _ (by norm_num), NNReal.coe_div]
    norm_num
  have hm : MapsTo G ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({x}ᶜ : Set Z) :=
    fun y hy hxy => hy (hG.injective (hxy.trans hG0.symm))
  have hβm : MapsTo (⟨β₀, hβ₀c⟩ : C(Fin (n+1) → ℝ, Fin (n+1) → ℝ))
      ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({0}ᶜ : Set (Fin (n+1) → ℝ)) :=
    fun y hy h0 => hy ((isOpenEmbedding_boxBall _ _).injective (h0.trans hβ₀0.symm))
  refine ⟨G, hG, hG0, hβ₀pos, fun _ => rfl, hm, fun hhm => ?_⟩
  have hid : MapsTo (ContinuousMap.id (Fin (n+1) → ℝ))
      ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({0}ᶜ : Set (Fin (n+1) → ℝ)) := fun _ h => h
  have h1 : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))
      ({0}ᶜ : Set (Fin (n+1) → ℝ)) ⟨β₀, hβ₀c⟩ hβm).homologyMap (n+1)
        (localStandardClass (n+1)) =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({0}ᶜ : Set (Fin (n+1) → ℝ))
        (ContinuousMap.id _) hid).homologyMap (n+1) (localStandardClass (n+1)) := by
    refine relative_homologyMap_eq_of_homotopy
      { toFun := fun v => (1 - (v.1 : ℝ)) • β₀ v.2 + (v.1 : ℝ) • v.2
        continuous_toFun := ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).smul (hβ₀c.comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)
        map_zero_left := fun y => by
          change (1 - (0 : ℝ)) • β₀ y + (0 : ℝ) • y = β₀ y
          rw [sub_zero, one_smul, zero_smul, add_zero]
        map_one_left := fun y => by
          change (1 - (1 : ℝ)) • β₀ y + (1 : ℝ) • y = y
          rw [sub_self, zero_smul, one_smul, zero_add] }
      ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({0}ᶜ : Set (Fin (n+1) → ℝ)) hβm hid
      (fun a y hy => boxBall_homotopy_ne_zero h18 a y hy) (n+1) _
  have h2 := congrArg (fun b => (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))
    ({x}ᶜ : Set Z) (halfCoordinates f) hhm).homologyMap (n+1) b) h1
  simp only [relativeInducedMap_comp] at h2
  exact h2

def halfCone (i : Fin (t+2)) (δ : ℝ) (q₁ : (Fin (n+1) → ℝ) → (Fin t → ℝ))
    (v : Fin (n+1) → ℝ) : Fin (t+1) → ℝ :=
  (1 - δ * ((v 0 + 1/4) / (1 + (v 0 + 1/4)))) • facePoint i (q₁ v) +
    (δ * ((v 0 + 1/4) / (1 + (v 0 + 1/4)))) • vertexCoordinates i

theorem contDiffAt_halfCone (i : Fin (t+2)) (δ : ℝ) {q₁ : (Fin (n+1) → ℝ) → (Fin t → ℝ)}
    {v : Fin (n+1) → ℝ} (hq : ContDiffAt ℝ ∞ q₁ v) (hv : 0 < v 0 + 1/4) :
    ContDiffAt ℝ ∞ (halfCone i δ q₁) v := by
  have hfp : ContDiff ℝ ∞ (facePoint i) := by
    have e1 : facePoint i = fun c => faceLinear i c + facePoint i 0 :=
      funext (facePoint_eq i)
    rw [e1]
    exact (faceLinear i).contDiff.add contDiff_const
  have h0 : ContDiffAt ℝ ∞ (fun w : Fin (n+1) → ℝ => w 0 + 1/4) v :=
    (contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) 0).contDiffAt.add contDiffAt_const
  have hS : ContDiffAt ℝ ∞ (fun w : Fin (n+1) → ℝ => δ * ((w 0 + 1/4) / (1 + (w 0 + 1/4)))) v :=
    contDiffAt_const.mul (h0.div (contDiffAt_const.add h0) (ne_of_gt (add_pos one_pos hv)))
  exact ((contDiffAt_const.sub hS).smul (hfp.contDiffAt.comp v hq)).add
    (hS.smul contDiffAt_const)

theorem hasFDerivAt_halfCone (i : Fin (t+2)) (δ : ℝ) {q₁ : (Fin (n+1) → ℝ) → (Fin t → ℝ)}
    {Dq : (Fin (n+1) → ℝ) →L[ℝ] (Fin t → ℝ)} (hq : HasFDerivAt q₁ Dq 0) :
    HasFDerivAt (halfCone i δ q₁)
      (((δ * (16/25)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) 0).smulRight
          (vertexCoordinates i - facePoint i (q₁ 0)) +
        (1 - δ/5) • (faceLinear i).comp Dq) 0 := by
  set S : (Fin (n+1) → ℝ) → ℝ := fun v => δ * ((v 0 + 1/4) / (1 + (v 0 + 1/4))) with hS
  have hDS : HasFDerivAt S
      ((δ * (16/25)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) 0) 0 := by
    have h1 : HasDerivAt (fun a : ℝ => δ * ((a + 1/4) / (1 + (a + 1/4)))) (δ * (16/25)) 0 := by
      have h2 : HasDerivAt (fun a : ℝ => a + 1/4) 1 0 := (hasDerivAt_id 0).add_const _
      have h3 := (h2.div (h2.const_add 1) (by norm_num)).const_mul δ
      refine h3.congr_deriv ?_
      norm_num
    have h4 : HasFDerivAt (fun v : Fin (n+1) → ℝ => v 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) 0) 0 :=
      hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (n+1) => ℝ) 0 0
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun a : ℝ => δ * ((a + 1/4) / (1 + (a + 1/4))))
      (f := fun v : Fin (n+1) → ℝ => v 0) (0 : Fin (n+1) → ℝ) h1 h4
  have hS0 : S 0 = δ/5 := by
    change δ * ((0 + 1/4) / (1 + (0 + 1/4))) = δ/5
    ring
  have h1 := (hasFDerivAt_facePoint i (q₁ 0)).comp (0 : Fin (n+1) → ℝ) hq
  have h2 := ((hDS.const_sub 1).smul h1).add (hDS.smul_const (vertexCoordinates i))
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  rw [hS0]
  funext l
  simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, _root_.neg_apply,
    ContinuousLinearMap.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem det_normalMatrix_halfCone (hF : n+k+1 = n+1+k) (i : Fin (n+k+2))
    (T : (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+k+1) → ℝ)) (R : Matrix (Fin (n+k+1)) (Fin k) ℝ)
    (D : (Fin n → ℝ) →L[ℝ] (Fin (n+k) → ℝ)) (R' : Matrix (Fin (n+k)) (Fin k) ℝ)
    (v : Fin (n+k+1) → ℝ) (a b : ℝ) (h0 : T (Pi.single 0 1) = a • v)
    (hs : ∀ j : Fin n, T (Pi.single j.succ 1) = b • faceLinear i (D (Pi.single j 1)))
    (hR : ∀ j : Fin k, (fun l => R l j) = b • faceLinear i (fun l => R' l j)) :
    (normalMatrix hF T R).det = (coneMatrix i v).det *
      (a * (b ^ (n+k) * (normalMatrix (rfl : n+k = n+k) D R').det)) := by
  set M := normalMatrix (rfl : n+k = n+k) D R' with hM
  let E : Matrix (Fin (n+k+1)) (Fin (n+k+1)) ℝ := Matrix.of fun c d =>
    Fin.cases (motive := fun _ => ℝ)
      (Fin.cases (motive := fun _ => ℝ) a (fun _ => 0) d)
      (fun c' => Fin.cases (motive := fun _ => ℝ) 0 (fun d' => b * M c' d') d) c
  have hsplit0 : splitIndex hF (0 : Fin (n+k+1)) = Sum.inl 0 := by
    change finSumFinEquiv.symm (finCongr hF 0) = Sum.inl 0
    exact finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
  have hsplit (d : Fin (n+k)) : splitIndex hF d.succ =
      Sum.map Fin.succ id (splitIndex (rfl : n+k = n+k) d) := by
    change finSumFinEquiv.symm (finCongr hF d.succ) = _
    refine finSumFinEquiv.symm_apply_eq.mpr (Fin.ext ?_)
    have h1 : finSumFinEquiv (splitIndex (rfl : n+k = n+k) d) = d :=
      finSumFinEquiv.apply_symm_apply _
    have h2 := congrArg Fin.val h1
    rcases hd : splitIndex (rfl : n+k = n+k) d with c | c <;> rw [hd] at h2
    · rw [finSumFinEquiv_apply_left, Fin.val_castAdd] at h2
      rw [Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_succ, h2]
      rfl
    · rw [finSumFinEquiv_apply_right, Fin.val_natAdd] at h2
      rw [Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
      change d.val + 1 = n + 1 + c.val
      omega
  have hface (u : Fin (n+k) → ℝ) (l : Fin (n+k+1)) :
      faceLinear i u l = ∑ c, faceLinear i (Pi.single c 1) l * u c := by
    conv_lhs => rw [pi_eq_sum_univ' u]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hNE : normalMatrix hF T R = coneMatrix i v * E := by
    ext l d
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases d using Fin.cases with
    | zero =>
      have h1 : normalMatrix hF T R l 0 = a * v l := by
        change fromCols (LinearMap.toMatrix' T.toLinearMap) R l (splitIndex hF 0) = _
        rw [hsplit0, fromCols_apply_inl, LinearMap.toMatrix'_apply]
        exact congrFun h0 l
      have h4 : ∑ c : Fin (n+k), coneMatrix i v l c.succ * E c.succ 0 = 0 :=
        Finset.sum_eq_zero fun c _ => mul_zero _
      rw [h1, h4, add_zero]
      exact mul_comm _ _
    | succ d =>
      have h0' : coneMatrix i v l 0 * E 0 d.succ = 0 := mul_zero _
      have h1 : ∑ c : Fin (n+k), coneMatrix i v l c.succ * E c.succ d.succ =
          b * faceLinear i (fun c => M c d) l := by
        rw [hface, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        change faceLinear i (Pi.single c 1) l * (b * M c d) = _
        ring
      rw [h0', zero_add, h1]
      change fromCols (LinearMap.toMatrix' T.toLinearMap) R l (splitIndex hF d.succ) =
        b * faceLinear i (fun c => fromCols (LinearMap.toMatrix' D.toLinearMap) R' c
          (splitIndex (rfl : n+k = n+k) d)) l
      rw [hsplit]
      rcases splitIndex (rfl : n+k = n+k) d with c | c
      · have h2 : (fun j => fromCols (LinearMap.toMatrix' D.toLinearMap) R' j (Sum.inl c)) =
            D (Pi.single c 1) :=
          funext fun j => LinearMap.toMatrix'_apply D.toLinearMap j c
        rw [Sum.map_inl, fromCols_apply_inl, LinearMap.toMatrix'_apply, h2]
        exact congrFun (hs c) l
      · rw [Sum.map_inr, fromCols_apply_inr]
        exact congrFun (hR c) l
  have hEdet : E.det = a * (b ^ (n+k) * M.det) := by
    rw [det_succ_column_zero, Finset.sum_eq_single 0]
    · rw [Fin.val_zero, pow_zero, one_mul]
      refine congrArg (a * ·) ?_
      have h1 : E.submatrix (Fin.succAbove 0) Fin.succ = b • M := by
        ext c d
        rw [submatrix_apply, Fin.succAbove_zero]
        rfl
      rw [h1, det_smul, Fintype.card_fin]
    · intro c _ hc
      obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr hc
      rw [show E c'.succ 0 = 0 from rfl, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hNE, det_mul, hEdet]

theorem coordinateVector_eventuallyEq_retract (τ : C(Simplex m, ThomSpace q k Y))
    (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ) (i : Fin (t+2)) {δ₀ : ℝ}
    (hprod : ∀ (i : Fin (t+2)) (x y : Simplex (t+1)), x.1 i < δ₀ → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) →
        τ (simplexFace F x) = τ (simplexFace F y))
    {c : Fin (t+1) → ℝ} (hc : c ∈ openCoordinates (t+1)) (hci : barycentric c i < δ₀) :
    coordinateVector τ F =ᶠ[𝓝 c]
      coordinateVector τ (facetMorphism i ≫ F) ∘ retractCoordinates i := by
  have h1 : ∀ᶠ c' in 𝓝 c, barycentric c' i < δ₀ :=
    (contDiff_barycentric i).continuous.continuousAt.eventually_lt_const hci
  filter_upwards [isOpen_openCoordinates.mem_nhds hc, h1] with c' hc' hci'
  set x' := coordinatePoint ⟨c', openCoordinates_subset hc'⟩ with hx'
  have hx'1 : x'.1 = barycentric c' := funext fun j => coordinatePoint_apply _ j
  have hx'i : x'.1 i < 1 := by
    rw [hx'1]
    have h3 := sum_barycentric c'
    have h4 := mem_openCoordinates_iff.mp hc'
    have h6 : barycentric c' i + barycentric c' (i.succAbove 0) ≤ ∑ l, barycentric c' l := by
      rw [← Finset.sum_pair (Fin.succAbove_ne i 0).symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => (h4 l).le
    have h7 := h4 (i.succAbove 0)
    linarith
  set z := faceRetract i x' hx'i with hz
  have hz1 : retractCoordinates i c' = simplexCoordinates z := by
    funext j
    change _ = x'.1 (i.succAbove j.succ) / (1 - x'.1 i)
    rw [hx'1]
    rfl
  have hcone : faceCone i z ⟨x'.1 i, x'.2.1 i, hx'i.le⟩ = x' :=
    faceCone_faceRetract i x' hx'i _ rfl
  have hτ : τ (simplexFace F x') = τ (simplexFace (facetMorphism i ≫ F) z) := by
    have h2 := apply_faceCone (τ := fun z => τ (simplexFace F z)) hprod i z
      ⟨x'.1 i, x'.2.1 i, hx'i.le⟩ (show x'.1 i < δ₀ by rw [hx'1]; exact hci')
    rw [hcone] at h2
    rw [simplexFace_comp]
    exact h2
  change coordinateVector τ F c' =
    coordinateVector τ (facetMorphism i ≫ F) (retractCoordinates i c')
  unfold coordinateVector
  rw [coordinatesSimplex_of_mem hc', hz1, coordinatesSimplex_simplexCoordinates, ← hx', hτ]

theorem zeroFrame_mul_parametrization {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (w : zeroSet τ G) (hw : ∀ j, 0 < w.1.1 j)
    (e : OpenPartialHomeomorph (zeroSet τ G) (Fin p → ℝ)) (hwe : w ∈ e.source)
    (hΦ : DifferentiableAt ℝ (fun u => simplexCoordinates (e.symm u).1) (e w))
    (A : Matrix (Fin q) (Fin k) ℝ) :
    zeroFrame τ G (simplexCoordinates w.1) A *
      LinearMap.toMatrix' (fderiv ℝ (fun u => simplexCoordinates (e.symm u).1) (e w)).toLinearMap
        = 0 := by
  have hvid := differentiableAt_coordinateVector h G w hw
  set Φe : (Fin p → ℝ) → (Fin r → ℝ) := fun u => simplexCoordinates (e.symm u).1 with hΦe
  set cw := simplexCoordinates w.1 with hcw
  have h1 : (coordinateVector τ G ∘ Φe) =ᶠ[𝓝 (e w)] fun _ => 0 := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hwe)] with u _
    exact coordinateVector_zeroSet τ G (e.symm u)
  have h2 : Φe (e w) = cw := by
    change simplexCoordinates (e.symm (e w)).1 = _
    rw [e.left_inv hwe]
  have h5 : (fderiv ℝ (coordinateVector τ G) cw).comp (fderiv ℝ Φe (e w)) = 0 := by
    have h6 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp (e w) (by rw [h2]; exact hvid.1) hΦ, h2, fderiv_fun_const] at h6
    exact h6
  have h7 : (frameCoordinates A (fderiv ℝ (coordinateVector τ G) cw)).toLinearMap.comp
      (fderiv ℝ Φe (e w)).toLinearMap = 0 := by
    refine LinearMap.ext fun y => ?_
    have h8 : fderiv ℝ (coordinateVector τ G) cw (fderiv ℝ Φe (e w) y) = 0 :=
      congrArg (fun L : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q) => L y) h5
    change A.transpose *ᵥ WithLp.ofLp
      (fderiv ℝ (coordinateVector τ G) cw (fderiv ℝ Φe (e w) y)) = 0
    rw [h8]
    exact mulVec_zero _
  rw [zeroFrame, ← LinearMap.toMatrix'_comp, h7, map_zero]

theorem halfSpace_frame_sign {τ : C(Simplex m, ThomSpace q k Y)} (h : IsTransverseSimplex τ)
    {n : ℕ} (F : ⦋n+k+1⦌ₛ ⟶ ⦋m⦌ₛ) (hF : n+k+1 = n+1+k) (i : Fin (n+k+2)) {δ₀ δ : ℝ}
    (hδ : 0 < δ) (hδ0 : δ < δ₀) (hδ1 : δ < 1)
    (hprod : ∀ (i : Fin (n+k+2)) (x y : Simplex (n+k+1)), x.1 i < δ₀ → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) →
        τ (simplexFace F x) = τ (simplexFace F y))
    (w : zeroSet τ (facetMorphism i ≫ F)) (hw : ∀ j, 0 < w.1.1 j)
    (e : OpenPartialHomeomorph (zeroSet τ (facetMorphism i ≫ F)) (Fin n → ℝ)) (ε : ℤˣ)
    (He : IsFrameParametrization τ (facetMorphism i ≫ F) rfl w e ε) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Simplex (n+k+1)) (hxpos : ∀ j, 0 < x.1 j)
    (hx : ∃ s : unitInterval, (s : ℝ) = δ/5 ∧ x = faceCone i w.1 s)
    (A : Frame q k) (hA : HasFrameAt τ F x A)
    (T : (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+k+1) → ℝ))
    (hΦe0 : DifferentiableAt ℝ (fun u => simplexCoordinates (e.symm u).1) (e w))
    (hPT : (fderiv ℝ (retractCoordinates i) (simplexCoordinates x)).comp T =
      ((fderiv ℝ (fun u => simplexCoordinates (e.symm u).1) (e w)).comp
        ((ρ/8) • ContinuousLinearMap.id ℝ (Fin n → ℝ))).comp
          (ContinuousLinearMap.pi fun j : Fin n => ContinuousLinearMap.proj j.succ))
    (h0 : T (Pi.single 0 1) = (δ * (16/25) / 8) •
      (vertexCoordinates i - facePoint i (simplexCoordinates w.1)))
    (hTs : ∀ a : Fin n, T (Pi.single a.succ 1) = (1 - δ/5) • faceLinear i
      (((fderiv ℝ (fun u => simplexCoordinates (e.symm u).1) (e w)).comp
        ((ρ/8) • ContinuousLinearMap.id ℝ (Fin n → ℝ))) (Pi.single a 1))) :
    0 < (((-(-1) ^ i.val * ε : ℤˣ) : ℤ) : ℝ) *
      (normalMatrix hF T (zeroFrame τ F (simplexCoordinates x) A.1).transpose).det := by
  obtain ⟨s₁, hs₁S, hxw⟩ := hx
  set Φe : (Fin n → ℝ) → (Fin (n+k) → ℝ) := fun u => simplexCoordinates (e.symm u).1 with hΦe
  set De := fderiv ℝ Φe (e w) with hDe
  let tailL : (Fin (n+1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  set S₀ : ℝ := δ/5 with hS₀
  have hS₀1 : 0 < 1 - S₀ := by
    rw [hS₀]
    linarith
  set κ₀ : ℝ := δ * (16/25) with hκ₀
  have hκ₀pos : 0 < κ₀ := mul_pos hδ (by norm_num)
  set v := vertexCoordinates i - facePoint i (simplexCoordinates w.1) with hv
  have hs₁δ : (s₁ : ℝ) < δ₀ := by
    rw [hs₁S]
    linarith
  have hτx : τ (simplexFace F x) = τ (simplexFace (facetMorphism i ≫ F) w.1) := by
    rw [hxw, simplexFace_comp]
    exact apply_faceCone (τ := fun z => τ (simplexFace F z)) hprod i w.1 s₁ hs₁δ
  have hA' : HasFrameAt τ (facetMorphism i ≫ F) w.1 A := by
    obtain ⟨y, hy⟩ := hA
    exact ⟨y, hτx.symm.trans hy⟩
  set cx := simplexCoordinates x with hcx
  set cw := simplexCoordinates w.1 with hcw
  set B' := zeroFrame τ (facetMorphism i ≫ F) cw A.1 with hB'
  set B := zeroFrame τ F cx A.1 with hB
  have hbi : barycentric cx i = S₀ := by
    rw [show barycentric cx = x.1 from barycentric_simplexTail x, hxw,
      faceCone_apply_self, hs₁S]
  have hcxaff : cx = (1 - S₀) • facePoint i cw + S₀ • vertexCoordinates i := by
    rw [hcx, hxw, simplexCoordinates_faceCone, hs₁S]
  have hS₀ne : S₀ ≠ 1 := (sub_pos.mp hS₀1).ne
  have hπcx : retractCoordinates i cx = cw := by
    rw [hcxaff]
    exact retractCoordinates_cone i cw S₀ hS₀ne
  have hcxo : cx ∈ openCoordinates (n+k+1) := mem_openCoordinates_iff.mpr fun j => by
    rw [show barycentric cx = x.1 from barycentric_simplexTail x]
    exact hxpos j
  have hvec := coordinateVector_eventuallyEq_retract τ F i hprod hcxo
    (show barycentric cx i < δ₀ by rw [hbi, hS₀]; linarith)
  have hπd : DifferentiableAt ℝ (retractCoordinates i) cx :=
    differentiableAt_retractCoordinates i cx (by
      rw [hbi]
      exact hS₀ne)
  set P := fderiv ℝ (retractCoordinates i) cx with hP
  have hvid := differentiableAt_coordinateVector h (facetMorphism i ≫ F) w hw
  have hBP : B = B' * LinearMap.toMatrix' P.toLinearMap := by
    have h1 : fderiv ℝ (coordinateVector τ F) cx =
        (fderiv ℝ (coordinateVector τ (facetMorphism i ≫ F)) cw).comp P := by
      rw [hvec.fderiv_eq, fderiv_comp cx (by rw [hπcx]; exact hvid.1) hπd, hπcx]
    rw [hB, hB', zeroFrame, zeroFrame, h1, ← LinearMap.toMatrix'_comp]
    rfl
  have hBsur := hvid.2 A hA'
  choose r₀ hr₀ using fun j : Fin k => hBsur (Pi.single j 1)
  have hB'R₀ : B' * (Matrix.of fun l j => r₀ j l) = 1 := by
    ext a b
    have h1 := congrFun (hr₀ b) a
    rw [Matrix.one_apply, ← Pi.single_apply]
    exact h1
  have hgram := det_mul_transpose_pos B' _ hB'R₀
  set X := (B' * B'.transpose)⁻¹ with hX
  set R' := B'.transpose * X with hR'
  have hB'R' : B' * R' = 1 := by
    rw [hR', ← Matrix.mul_assoc, hX]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hgram.ne')
  have hR'det : 0 < ((ε : ℤ) : ℝ) * (normalMatrix (rfl : n+k = n+k) De R').det := by
    rw [hR', det_normalMatrix_mul, ← mul_assoc]
    refine mul_pos (He.2.2 A hA') ?_
    rw [hX, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.mpr hgram
  have hB'De : B' * LinearMap.toMatrix' De.toLinearMap = 0 :=
    zeroFrame_mul_parametrization h (facetMorphism i ≫ F) w hw e He.1 hΦe0 A.1
  set J : (Fin (n+k) → ℝ) →L[ℝ] (Fin (n+k+1) → ℝ) := (1 - S₀) • faceLinear i with hJ
  have hPJ : P.comp J = ContinuousLinearMap.id ℝ (Fin (n+k) → ℝ) := by
    set aff : (Fin (n+k) → ℝ) → (Fin (n+k+1) → ℝ) :=
      fun c' => (1 - S₀) • facePoint i c' + S₀ • vertexCoordinates i with haff
    have h1 : HasFDerivAt aff J cw :=
      ((hasFDerivAt_facePoint i cw).const_smul (1 - S₀)).add_const _
    have h2 : HasFDerivAt (retractCoordinates i) P (aff cw) := by
      rw [show aff cw = cx from hcxaff.symm]
      exact hπd.hasFDerivAt
    have h3 : retractCoordinates i ∘ aff = id :=
      funext fun c' => retractCoordinates_cone i c' S₀ hS₀ne
    have h4 := h2.comp cw h1
    rw [h3] at h4
    exact h4.unique (hasFDerivAt_id cw)
  set R := LinearMap.toMatrix' J.toLinearMap * R' with hR
  have hBR : B * R = 1 := by
    have h1 : LinearMap.toMatrix' P.toLinearMap * LinearMap.toMatrix' J.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp, show P.toLinearMap.comp J.toLinearMap = LinearMap.id from
        congrArg ContinuousLinearMap.toLinearMap hPJ, LinearMap.toMatrix'_id]
    rw [hBP, hR, Matrix.mul_assoc, ← Matrix.mul_assoc (LinearMap.toMatrix' P.toLinearMap), h1,
      Matrix.one_mul, hB'R']
  have hBT : B * LinearMap.toMatrix' T.toLinearMap = 0 := by
    rw [hBP, Matrix.mul_assoc, ← LinearMap.toMatrix'_comp,
      show P.toLinearMap.comp T.toLinearMap =
        De.toLinearMap.comp (((ρ/8) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).comp
          tailL).toLinearMap from congrArg ContinuousLinearMap.toLinearMap hPT,
      LinearMap.toMatrix'_comp, ← Matrix.mul_assoc, hB'De, Matrix.zero_mul]
  set D := De.comp ((ρ/8) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) with hD
  have hRc (j : Fin k) : (fun l => R l j) = (1 - S₀) • faceLinear i (fun l => R' l j) :=
    funext fun l => congrFun (LinearMap.toMatrix'_mulVec J.toLinearMap (fun l => R' l j)) l
  have hMdet : (normalMatrix (rfl : n+k = n+k) D R').det =
      (normalMatrix (rfl : n+k = n+k) De R').det * (ρ/8) ^ n := by
    rw [hD, det_normalMatrix_comp]
    refine congrArg _ ?_
    change LinearMap.det ((ρ/8) • (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have hsign : 0 < (((-(-1) ^ i.val * ε : ℤˣ) : ℤ) : ℝ) * (normalMatrix hF T R).det := by
    have h1 : (((-(-1) ^ i.val * ε : ℤˣ) : ℤ) : ℝ) = -(-1) ^ i.val * ((ε : ℤ) : ℝ) := by
      push_cast
      ring
    have h2 : ((-1 : ℝ) ^ i.val) * (-1) ^ i.val = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [h1, det_normalMatrix_halfCone hF i T R D R' v (κ₀/8) (1 - S₀) h0 hTs hRc,
      det_coneMatrix, hMdet]
    have h3 : -(-1 : ℝ) ^ i.val * ((ε : ℤ) : ℝ) *
        (-(-1) ^ i.val * (κ₀ / 8 * ((1 - S₀) ^ (n + k) *
          ((normalMatrix (rfl : n+k = n+k) De R').det * (ρ / 8) ^ n)))) =
        (κ₀ / 8 * (1 - S₀) ^ (n + k) * (ρ / 8) ^ n) *
          (((ε : ℤ) : ℝ) * (normalMatrix (rfl : n+k = n+k) De R').det) := by
      linear_combination (((ε : ℤ) : ℝ) * (κ₀ / 8 * ((1 - S₀) ^ (n + k) *
        ((normalMatrix (rfl : n+k = n+k) De R').det * (ρ / 8) ^ n)))) * h2
    rw [h3]
    exact mul_pos (mul_pos (mul_pos (div_pos hκ₀pos (by norm_num)) (pow_pos hS₀1 _))
      (pow_pos (div_pos hρ (by norm_num)) _)) hR'det
  have hne : (normalMatrix hF T R).det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hsign
    exact lt_irrefl _ hsign
  rw [det_normalMatrix_of_rightInverse hF T B R hBT hBR hne, ← mul_assoc]
  exact mul_pos hsign (det_mul_transpose_pos B R hBR)

theorem exists_halfSpace_parametrization {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) {n : ℕ} (F : ⦋n+k+1⦌ₛ ⟶ ⦋m⦌ₛ) (hF : n+k+1 = n+1+k)
    (i : Fin (n+k+2)) {δ₀ δ : ℝ} (hδ : 0 < δ) (hδ0 : δ < δ₀) (hδ1 : δ < 1)
    (hprod : ∀ (i : Fin (n+k+2)) (x y : Simplex (n+k+1)), x.1 i < δ₀ → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) →
        τ (simplexFace F x) = τ (simplexFace F y))
    (w : zeroSet τ (facetMorphism i ≫ F)) (hw : ∀ j, 0 < w.1.1 j)
    (e : OpenPartialHomeomorph (zeroSet τ (facetMorphism i ≫ F)) (Fin n → ℝ)) (ε : ℤˣ)
    (He : IsFrameParametrization τ (facetMorphism i ≫ F) rfl w e ε)
    {ρ : ℝ} (hρ : 0 < ρ) (g : C(Fin n → ℝ, zeroSet τ (facetMorphism i ≫ F))) (hg0 : g 0 = w)
    (hgval : ∀ u, g u = e.symm (boxBall (e w) ρ u)) (hgmem : ∀ u, boxBall (e w) ρ u ∈ e.target)
    (f : C(NNReal × (Fin n → ℝ), zeroSet τ F)) (hf : Topology.IsOpenEmbedding f)
    (hfc : ∀ a u, ∃ s : unitInterval, (s : ℝ) = δ * halfLineMap a ∧
      (f (a, u)).1 = faceCone i (g u).1 s)
    (hfx : f (1/4, 0) ∉ zeroEdge τ F) :
    ∃ G : C(Fin (n+1) → ℝ, zeroSet τ F), ∃ hG : Topology.IsOpenEmbedding G,
      G 0 = f (1/4, 0) ∧
      IsFrameParametrization τ F hF (f (1/4, 0)) (hG.toOpenPartialHomeomorph G).symm
        (-(-1) ^ i.val * ε) ∧
      ∃ hm : MapsTo G ({0}ᶜ : Set (Fin (n+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set (zeroSet τ F)),
        ∀ hhm : MapsTo (halfCoordinates f) ({0}ᶜ : Set (Fin (n+1) → ℝ))
          ({f (1/4, 0)}ᶜ : Set (zeroSet τ F)),
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))
            ({f (1/4, 0)}ᶜ : Set (zeroSet τ F)) G hm).homologyMap (n+1)
              (localStandardClass (n+1)) =
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))
            ({f (1/4, 0)}ᶜ : Set (zeroSet τ F)) (halfCoordinates f) hhm).homologyMap (n+1)
              (localStandardClass (n+1)) := by
  obtain ⟨G, hG, hG0, hβ₀pos, hGf, hm, hclass⟩ := exists_halfSpace_box f hf
  refine ⟨G, hG, hG0, ?_, hm, hclass⟩
  set x := f (1/4, 0) with hx
  have h18 : (0 : ℝ) < 1/8 := by norm_num
  set β₀ : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) := boxBall 0 (1/8) with hβ₀
  have hβ₀0 : β₀ 0 = 0 := boxBall_zero _ _
  set c := (hG.toOpenPartialHomeomorph G).symm with hc
  have hxc : x ∈ c.source := by
    change x ∈ (hG.toOpenPartialHomeomorph G).target
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨0, hG0⟩
  have hc0 : c x = 0 := by
    rw [← hG0]
    exact hG.toOpenPartialHomeomorph_left_inv G
  set Φe : (Fin n → ℝ) → (Fin (n+k) → ℝ) := fun u => simplexCoordinates (e.symm u).1 with hΦe
  set β := boxBall (e w) ρ with hβ
  let q₁ : (Fin (n+1) → ℝ) → (Fin (n+k) → ℝ) := fun v => Φe (β (Fin.tail v))
  have hqg (u : Fin n → ℝ) : simplexCoordinates (g u).1 = Φe (β u) :=
    congrArg (fun z : zeroSet τ (facetMorphism i ≫ F) => simplexCoordinates z.1) (hgval u)
  have hΦ : (fun y => simplexCoordinates (c.symm y).1) = halfCone i δ q₁ ∘ β₀ := by
    funext y
    obtain ⟨s, hs, hfs⟩ := hfc (Real.toNNReal (β₀ y 0 + 1/4)) (Fin.tail (β₀ y))
    have hs' : (s : ℝ) = δ * ((β₀ y 0 + 1/4) / (1 + (β₀ y 0 + 1/4))) := by
      rw [hs]
      change δ * (((Real.toNNReal (β₀ y 0 + 1/4) : NNReal) : ℝ) /
        (1 + ((Real.toNNReal (β₀ y 0 + 1/4) : NNReal) : ℝ))) = _
      rw [Real.coe_toNNReal _ (hβ₀pos y).le]
    change simplexCoordinates (G y).1 = _
    rw [hGf]
    rw [hfs, simplexCoordinates_faceCone, hqg, hs']
    rfl
  have hΦes (u : Fin n → ℝ) : ContDiffAt ℝ ∞ Φe (β u) :=
    He.2.1.contDiffAt (e.open_target.mem_nhds (hgmem u))
  have htail : ContDiff ℝ ∞ (Fin.tail : (Fin (n+1) → ℝ) → (Fin n → ℝ)) :=
    contDiff_pi.mpr fun j => contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) j.succ
  have hs : ContDiffOn ℝ ∞ (fun y => simplexCoordinates (c.symm y).1) c.target := by
    rw [hΦ]
    refine (contDiff_iff_contDiffAt.mpr fun y => ?_).contDiffOn
    have hq : ContDiffAt ℝ ∞ q₁ (β₀ y) :=
      ContDiffAt.comp (g := Φe) (f := β ∘ Fin.tail) (β₀ y) (hΦes (Fin.tail (β₀ y)))
        ((contDiff_boxBall (e w) ρ).comp htail).contDiffAt
    exact (contDiffAt_halfCone i δ hq (hβ₀pos y)).comp y (contDiff_boxBall _ _).contDiffAt
  refine ⟨hxc, hs, fun A hA => ?_⟩
  set De := fderiv ℝ Φe (e w) with hDe
  have hΦe0 : DifferentiableAt ℝ Φe (e w) := by
    have h1 := (hΦes 0).differentiableAt (by simp)
    rwa [show β 0 = e w from boxBall_zero _ _] at h1
  let tailL : (Fin (n+1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  have hq0 : q₁ 0 = simplexCoordinates w.1 := by
    change simplexCoordinates (e.symm (β 0)).1 = _
    rw [show β 0 = e w from boxBall_zero _ _, e.left_inv He.1]
  have hDq : HasFDerivAt q₁ (De.comp ((ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)).comp tailL))
      0 := by
    have h1 : HasFDerivAt β (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) (tailL 0) := by
      rw [map_zero]
      exact hasFDerivAt_boxBall _ hρ
    have h2 : HasFDerivAt Φe De (β (tailL 0)) := by
      rw [map_zero, show β 0 = e w from boxBall_zero _ _]
      exact hΦe0.hasFDerivAt
    exact h2.comp 0 (h1.comp 0 tailL.hasFDerivAt)
  set S₀ : ℝ := δ/5 with hS₀
  have hS₀1 : 0 < 1 - S₀ := by
    rw [hS₀]
    linarith
  set κ₀ : ℝ := δ * (16/25) with hκ₀
  have hκ₀pos : 0 < κ₀ := mul_pos hδ (by norm_num)
  set v := vertexCoordinates i - facePoint i (simplexCoordinates w.1) with hv
  set DΨ : (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+k+1) → ℝ) :=
    (κ₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) 0).smulRight v +
      (1 - S₀) • (faceLinear i).comp
        (De.comp ((ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)).comp tailL)) with hDΨ
  have hΨ0 : HasFDerivAt (halfCone i δ q₁) DΨ 0 := by
    have h1 := hasFDerivAt_halfCone i δ hDq
    rw [hq0] at h1
    exact h1
  set T : (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+k+1) → ℝ) :=
    DΨ.comp ((1/8 : ℝ) • ContinuousLinearMap.id ℝ (Fin (n+1) → ℝ)) with hT
  have hTd : HasFDerivAt (fun y => simplexCoordinates (c.symm y).1) T 0 := by
    rw [hΦ]
    have h1 : HasFDerivAt (halfCone i δ q₁) DΨ (β₀ 0) := by
      rw [hβ₀0]
      exact hΨ0
    exact h1.comp 0 (hasFDerivAt_boxBall _ h18)
  have hd : fderiv ℝ (fun y => simplexCoordinates (c.symm y).1) (c x) = T := by
    rw [hc0]
    exact hTd.fderiv
  obtain ⟨s₁, hs₁, hfs₁⟩ := hfc (1/4) 0
  have hs₁S : (s₁ : ℝ) = S₀ := by
    rw [hs₁, hS₀]
    change δ * (((1/4 : NNReal) : ℝ) / (1 + ((1/4 : NNReal) : ℝ))) = _
    rw [NNReal.coe_div]
    norm_num
    ring
  have hxw : x.1 = faceCone i w.1 s₁ := by
    rw [hg0] at hfs₁
    exact hfs₁
  have hs₁δ : (s₁ : ℝ) < δ₀ := by
    rw [hs₁S, hS₀]
    linarith
  have hPT : (fderiv ℝ (retractCoordinates i) (simplexCoordinates x.1)).comp T =
      (De.comp ((ρ/8) • ContinuousLinearMap.id ℝ (Fin n → ℝ))).comp tailL := by
    have h1 : retractCoordinates i ∘ (fun y => simplexCoordinates (c.symm y).1) = q₁ ∘ β₀ := by
      rw [hΦ]
      funext y
      refine retractCoordinates_cone i (q₁ (β₀ y)) _ (ne_of_lt ?_)
      have h2 : (β₀ y 0 + 1/4) / (1 + (β₀ y 0 + 1/4)) < 1 :=
        (div_lt_one (add_pos one_pos (hβ₀pos y))).mpr (lt_one_add _)
      exact lt_trans ((mul_lt_mul_of_pos_left h2 hδ).trans_eq (mul_one δ)) hδ1
    have hπd : DifferentiableAt ℝ (retractCoordinates i) (simplexCoordinates x.1) := by
      refine differentiableAt_retractCoordinates i _ ?_
      rw [show barycentric (simplexCoordinates x.1) = x.1.1 from barycentric_simplexTail x.1,
        hxw, faceCone_apply_self, hs₁S, hS₀]
      exact ne_of_lt (by linarith)
    have h2 : HasFDerivAt (retractCoordinates i ∘ (fun y => simplexCoordinates (c.symm y).1))
        ((fderiv ℝ (retractCoordinates i) (simplexCoordinates x.1)).comp T) 0 := by
      refine HasFDerivAt.comp 0 ?_ hTd
      have h3 : simplexCoordinates (c.symm 0).1 = simplexCoordinates x.1 := by
        rw [← hc0, c.left_inv hxc]
      rw [h3]
      exact hπd.hasFDerivAt
    have h4 : HasFDerivAt (q₁ ∘ β₀) ((De.comp ((ρ • ContinuousLinearMap.id ℝ
        (Fin n → ℝ)).comp tailL)).comp ((1/8 : ℝ) • ContinuousLinearMap.id ℝ (Fin (n+1) → ℝ)))
        0 := by
      have h5 : HasFDerivAt q₁ (De.comp ((ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)).comp tailL))
          (β₀ 0) := by
        rw [hβ₀0]
        exact hDq
      exact h5.comp 0 (hasFDerivAt_boxBall _ h18)
    rw [h1] at h2
    rw [h2.unique h4]
    refine ContinuousLinearMap.ext fun y => ?_
    change De (ρ • tailL ((1/8 : ℝ) • y)) = De ((ρ/8) • tailL y)
    refine congrArg De ?_
    rw [map_smul, smul_smul, mul_one_div]
  have h0 : T (Pi.single 0 1) = (κ₀/8) • v := by
    have h2 : tailL (Pi.single 0 1) = 0 := funext fun j => by
      change (Pi.single 0 1 : Fin (n+1) → ℝ) j.succ = 0
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) _
    have h3 : DΨ (Pi.single 0 1) = κ₀ • v := by
      change (κ₀ * (Pi.single 0 1 : Fin (n+1) → ℝ) 0) • v +
        (1 - S₀) • faceLinear i (De (ρ • tailL (Pi.single 0 1))) = _
      rw [h2, smul_zero, map_zero, map_zero, smul_zero, add_zero, Pi.single_eq_same, mul_one]
    change DΨ ((1/8 : ℝ) • Pi.single 0 1) = _
    rw [map_smul, h3, smul_smul, one_div_mul_eq_div]
  have hTs (a : Fin n) : T (Pi.single a.succ 1) =
      (1 - S₀) • faceLinear i ((De.comp ((ρ/8) • ContinuousLinearMap.id ℝ (Fin n → ℝ)))
        (Pi.single a 1)) := by
    have h4 : tailL (Pi.single a.succ 1) = Pi.single a 1 := funext fun j => by
      change (Pi.single a.succ 1 : Fin (n+1) → ℝ) j.succ = (Pi.single a 1 : Fin n → ℝ) j
      rw [Pi.single_apply, Pi.single_apply]
      exact if_congr (Fin.succ_inj) rfl rfl
    have h6 : DΨ (Pi.single a.succ 1) = (1 - S₀) • faceLinear i (De (ρ • Pi.single a 1)) := by
      change (κ₀ * (Pi.single a.succ 1 : Fin (n+1) → ℝ) 0) • v +
        (1 - S₀) • faceLinear i (De (ρ • tailL (Pi.single a.succ 1))) = _
      rw [h4, Pi.single_eq_of_ne (Fin.succ_ne_zero a).symm, mul_zero, zero_smul, zero_add]
    change DΨ ((1/8 : ℝ) • Pi.single a.succ 1) =
      (1 - S₀) • faceLinear i (De ((ρ/8) • Pi.single a 1))
    rw [map_smul, h6, smul_comm]
    refine congrArg ((1 - S₀) • ·) ?_
    rw [← map_smul, ← map_smul, smul_smul, one_div_mul_eq_div]
  have hΦe0' : DifferentiableAt ℝ (fun u => simplexCoordinates (e.symm u).1) (e w) := hΦe0
  rw [hd]
  exact halfSpace_frame_sign h F hF i hδ hδ0 hδ1 hprod w hw e ε He hρ x.1
    (fun j => lt_of_le_of_ne (x.1.2.1 j) fun h0 => hfx ⟨j, h0.symm⟩)
    ⟨s₁, hs₁S, hxw⟩ A hA T hΦe0' hPT h0 hTs

def edgeInclusion (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ) (i : Fin (t+2)) :
    C(zeroSet τ (facetMorphism i ≫ F), zeroEdge τ F) :=
  ⟨fun w => ⟨zeroInclusion τ F (facetMorphism i) w, ⟨i, facet_apply_self i w.1⟩⟩,
    (zeroInclusion τ F (facetMorphism i)).continuous.subtype_mk _⟩

theorem edgeInclusion_injective (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ)
    (i : Fin (t+2)) : Function.Injective (edgeInclusion τ F i) := fun a b hab => by
  have h1 : facet i a.1 = facet i b.1 := congrArg (fun y : zeroEdge τ F => y.1.1) hab
  refine Subtype.ext (Subtype.ext (funext fun j => ?_))
  have h2 := congrArg (fun y : Simplex (t+1) => y.1 (i.succAbove j)) h1
  simpa only [facet_apply_succAbove] using h2

theorem pointClass_edge {τ : C(Simplex m, ThomSpace q k Y)} (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ) {n : ℕ}
    (z : ∀ i : Fin (t+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n) (o : ℤ)
    (mc : Chains ℤ (zeroEdge τ F) n)
    (hmc : mc = o • ∑ i : Fin (t+2), (-1 : ℤ)^i.val •
      Chains.push ℤ (edgeInclusion τ F i) n (z i))
    (hmcyc : mc ∈ (singularComplex ℤ (zeroEdge τ F)).cycles n) (i : Fin (t+2))
    (a : zeroEdge τ F) (ha : ∀ i j, a.1.1.1 i = 0 → a.1.1.1 j = 0 → i = j)
    (hai : a.1.1.1 i = 0) (w : zeroSet τ (facetMorphism i ≫ F))
    (g : C(Fin n → ℝ, zeroSet τ (facetMorphism i ≫ F)))
    (hg0 : g 0 = w) (hσ0 : edgeInclusion τ F i (g 0) = a)
    (hgm : MapsTo g ({0}ᶜ : Set (Fin n → ℝ)) ({w}ᶜ : Set (zeroSet τ (facetMorphism i ≫ F))))
    (e : OpenPartialHomeomorph (zeroSet τ (facetMorphism i ≫ F)) (Fin n → ℝ)) (he : w ∈ e.source)
    (c : ℤ) (hcc : c * c = 1) (h1 : HasLocalClass (c • z i) w e he)
    (hgcl : relativeEquivChains (TopCat.of (zeroSet τ (facetMorphism i ≫ F)))
        ({w}ᶜ : Set (zeroSet τ (facetMorphism i ≫ F))) n (chartLocalClass n e w he) =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
        ({w}ᶜ : Set (zeroSet τ (facetMorphism i ≫ F))) g hgm).homologyMap n
          (localStandardClass n))
    (sg : C(Fin n → ℝ, zeroEdge τ F)) (hsg : sg = (edgeInclusion τ F i).comp g)
    (hσi : Function.Injective sg) :
    pointClass n mc hmcyc (sg 0) = (o * (-1)^i.val * c) •
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({sg 0}ᶜ : Set (zeroEdge τ F)) sg
        (mapsTo_compl_point sg hσi 0)).homologyMap n (localStandardClass n) := by
  subst hsg
  set sg := (edgeInclusion τ F i).comp g with hsg
  set ι := edgeInclusion τ F with hι
  have hιinj (i : Fin (t+2)) : Function.Injective (ι i) := edgeInclusion_injective τ F i
  have hσ0' : sg 0 = a := hσ0
  set k₀ : ℤ := o * (-1)^i.val * c with hk₀
  have hσm := mapsTo_compl_point sg hσi 0
  have hιm : MapsTo (ι i) ({w}ᶜ : Set (zeroSet τ (facetMorphism i ≫ F)))
      ({sg 0}ᶜ : Set (zeroEdge τ F)) := fun y hy h0 => by
    refine hy (hιinj i (h0.trans ?_))
    change ι i (g 0) = ι i w
    rw [hg0]
  obtain ⟨hcyc, hcl⟩ := h1
  set Q := (Chains.supportedComplex ℤ ({sg 0}ᶜ : Set (zeroEdge τ F))).projection.f n with hQ
  have hXc : Q (Chains.push ℤ (ι i) n (c • z i)) ∈
      (Relative.complex ℤ ({sg 0}ᶜ : Set (zeroEdge τ F))).cycles n :=
    (Relative.inducedMap ℤ _ _ (ι i) hιm).maps_cycles hcyc
  have hX : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
      ({sg 0}ᶜ : Set (zeroEdge τ F)) sg hσm).homologyMap n (localStandardClass n) =
      (Relative.complex ℤ ({sg 0}ᶜ : Set (zeroEdge τ F))).cycleClass _ hXc := by
    rw [← relativeInducedMap_comp g (ι i) hgm hιm, ← hgcl, ← hcl]
    exact ChainMap.homologyMap_cycleClass _ _
  have hother (j : Fin (t+2)) (hj : j ≠ i) : Q (Chains.push ℤ (ι j) n (z j)) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    refine Chains.push_supportedIn ℤ (ι j) (A := univ)
      (U := ({sg 0}ᶜ : Set (zeroEdge τ F))) (fun y _ h0 => ?_) n
      (Chains.mem_supportedIn_univ _)
    have h2 : a.1.1.1 j = 0 := by
      rw [← hσ0', ← show ι j y = sg 0 from h0]
      exact facet_apply_self j y.1
    exact hj (ha j i h2 hai)
  have hQm : Q mc = (o * (-1)^i.val) • Q (Chains.push ℤ (ι i) n (z i)) := by
    rw [hmc]
    refine (map_zsmul Q _ _).trans ?_
    refine (congrArg (o • ·) ((map_sum Q _ _).trans
      (Finset.sum_eq_single i (fun j _ hj => ?_) ?_))).trans ?_
    · exact (map_zsmul Q _ _).trans (by rw [hother j hj, smul_zero])
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact (congrArg (o • ·) (map_zsmul Q _ _)).trans (smul_smul _ _ _)
  have hQc : Q (Chains.push ℤ (ι i) n (c • z i)) = c • Q (Chains.push ℤ (ι i) n (z i)) :=
    (congrArg Q (map_zsmul _ c (z i))).trans (map_zsmul Q c _)
  have hQmc : Q mc ∈ (Relative.complex ℤ ({sg 0}ᶜ : Set (zeroEdge τ F))).cycles n :=
    (Chains.supportedComplex ℤ ({sg 0}ᶜ : Set (zeroEdge τ F))).projection.maps_cycles hmcyc
  have hpc : pointClass n mc hmcyc (sg 0) =
      (Relative.complex ℤ ({sg 0}ᶜ : Set (zeroEdge τ F))).cycleClass _ hQmc :=
    ChainMap.homologyMap_cycleClass _ _
  rw [hpc, hX]
  change (Relative.complex ℤ ({sg 0}ᶜ : Set (zeroEdge τ F))).quotientMap n ⟨_, hQmc⟩ =
    k₀ • (Relative.complex ℤ ({sg 0}ᶜ : Set (zeroEdge τ F))).quotientMap n ⟨_, hXc⟩
  rw [← map_zsmul]
  refine congrArg _ (Subtype.ext ?_)
  change Q mc = k₀ • Q (Chains.push ℤ (ι i) n (c • z i))
  rw [hQm, hQc, smul_smul, hk₀]
  refine congrArg (· • _) ?_
  linear_combination (-(o * (-1)^i.val)) * hcc

theorem interiorClass_edge {τ : C(Simplex m, ThomSpace q k Y)} (h : IsTransverseSimplex τ)
    {n : ℕ} (F : ⦋n+k+1⦌ₛ ⟶ ⦋m⦌ₛ) (hF : n+k+1 = n+1+k)
    [ChartedSpace (Fin (n+1) → ℝ) ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F)))]
    (hpar : ∀ e ∈ atlas (Fin (n+1) → ℝ) ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))),
      ∀ x ∈ e.source, IsFrameParametrization τ F hF x.1
        (e.lift_openEmbedding (isOpen_compl_zeroEdge τ F)) 1)
    (i : Fin (n+k+2)) {δ₀ δ : ℝ} (hδ : 0 < δ) (hδ0 : δ < δ₀) (hδ1 : δ < 1)
    (hprod : ∀ (i : Fin (n+k+2)) (x y : Simplex (n+k+1)), x.1 i < δ₀ → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) →
        τ (simplexFace F x) = τ (simplexFace F y))
    (w : zeroSet τ (facetMorphism i ≫ F)) (hw : ∀ j, 0 < w.1.1 j)
    (e : OpenPartialHomeomorph (zeroSet τ (facetMorphism i ≫ F)) (Fin n → ℝ)) (ε : ℤˣ)
    (He : IsFrameParametrization τ (facetMorphism i ≫ F) rfl w e ε)
    {ρ : ℝ} (hρ : 0 < ρ) (g : C(Fin n → ℝ, zeroSet τ (facetMorphism i ≫ F))) (hg0 : g 0 = w)
    (hgval : ∀ u, g u = e.symm (boxBall (e w) ρ u)) (hgmem : ∀ u, boxBall (e w) ρ u ∈ e.target)
    (f : C(NNReal × (Fin n → ℝ), zeroSet τ F)) (hf : Topology.IsOpenEmbedding f)
    (hfc : ∀ a u, ∃ s : unitInterval, (s : ℝ) = δ * halfLineMap a ∧
      (f (a, u)).1 = faceCone i (g u).1 s)
    (hx : f (1/4, 0) ∉ zeroEdge τ F) :
    ∀ hhm : MapsTo (halfCoordinates f) ({0}ᶜ : Set (Fin (n+1) → ℝ))
        ({f (1/4, 0)}ᶜ : Set (zeroSet τ F)),
      ManifoldCollar.interiorClass (W := TopCat.of (zeroSet τ F)) (A := zeroEdge τ F) n
          (f (1/4, 0)) hx =
        ((-(-1) ^ i.val * ε : ℤˣ) : ℤ) •
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))
            ({f (1/4, 0)}ᶜ : Set (zeroSet τ F)) (halfCoordinates f) hhm).homologyMap (n+1)
              (localStandardClass (n+1)) := by
  intro hhm
  obtain ⟨c₁, H₁, hc₁⟩ := exists_interior_reference hF hpar (f (1/4, 0)) hx
  obtain ⟨G, hG, hG0, H₂, hGm, hGcl⟩ := exists_halfSpace_parametrization h F hF i hδ hδ0
    hδ1 hprod w hw e ε He hρ g hg0 hgval hgmem f hf hfc hx
  have h2 := frameClass_eq H₁ H₂
  rw [relativeEquivChains_embedding G hG _ hG0 hGm H₂.1, hc₁, hGcl hhm, one_mul] at h2
  have h6 : ((-(-1) ^ i.val * ε : ℤˣ) : ℤ) * ((-(-1) ^ i.val * ε : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine Eq.trans ?_ (congrArg (((-(-1) ^ i.val * ε : ℤˣ) : ℤ) • ·) h2).symm
  rw [smul_smul, h6, one_smul]

theorem exists_edge_halfSpace {τ : C(Simplex m, ThomSpace q k Y)} (h : IsTransverseSimplex τ)
    {n : ℕ} (F : ⦋n+k+1⦌ₛ ⟶ ⦋m⦌ₛ) (hF : n+k+1 = n+1+k)
    [ChartedSpace (Fin (n+1) → ℝ) ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F)))]
    [ChartedSpace (Fin n → ℝ) (zeroEdge τ F)]
    (hpar : ∀ e ∈ atlas (Fin (n+1) → ℝ) ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))),
      ∀ x ∈ e.source, IsFrameParametrization τ F hF x.1
        (e.lift_openEmbedding (isOpen_compl_zeroEdge τ F)) 1)
    {δ₀ δ : ℝ} (hδ : 0 < δ) (hδ0 : δ < δ₀) (hδ1 : δ < 1)
    (hprod : ∀ (i : Fin (n+k+2)) (x y : Simplex (n+k+1)), x.1 i < δ₀ → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) →
        τ (simplexFace F x) = τ (simplexFace F y))
    (z : ∀ i : Fin (n+k+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n)
    (hor : ∀ i, IsOrientedZeroChain τ (facetMorphism i ≫ F) n (z i))
    (mc : Chains ℤ (zeroEdge τ F) n)
    (hmc : mc = orientationSign (n+1) • ∑ i : Fin (n+k+2), (-1 : ℤ)^i.val •
      Chains.push ℤ (edgeInclusion τ F i) n (z i))
    (hmcyc : mc ∈ (singularComplex ℤ (zeroEdge τ F)).cycles n) (a : zeroEdge τ F)
    (ha : ∀ i j, a.1.1.1 i = 0 → a.1.1.1 j = 0 → i = j) :
    ∃ f : C(NNReal × (Fin n → ℝ), TopCat.of (zeroSet τ F)), ∃ hf : Topology.IsOpenEmbedding f,
      ∃ sg : C(Fin n → ℝ, zeroEdge τ F), ∃ hσi : Function.Injective sg,
      (∀ u, (sg u).1 = f (0, u)) ∧ ∃ hfA : ∀ t u, f (t, u) ∈ zeroEdge τ F → t = 0,
      sg 0 = a ∧ ∃ k₀ : ℤ, k₀ * k₀ = 1 ∧
        pointClass n mc hmcyc (sg 0) = k₀ • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
          ({sg 0}ᶜ : Set (zeroEdge τ F)) sg (mapsTo_compl_point sg hσi 0)).homologyMap n
            (localStandardClass n) ∧
        ManifoldCollar.interiorClass (W := TopCat.of (zeroSet τ F)) (A := zeroEdge τ F) n
            (f (1/4, 0)) (notMem_of_halfSpace (X := TopCat.of (zeroSet τ F)) f hfA) =
          (k₀ * collarSign n) • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n+1) → ℝ))
            ({f (1/4, 0)}ᶜ : Set (TopCat.of (zeroSet τ F))) (halfCoordinates f)
              (halfCoordinates_mapsTo (X := TopCat.of (zeroSet τ F)) f hf.injective)).homologyMap
                (n+1) (localStandardClass (n+1)) := by
  set ι := edgeInclusion τ F with hι
  have hιinj (i : Fin (n+k+2)) : Function.Injective (ι i) := edgeInclusion_injective τ F i
  set o := orientationSign (n+1) with ho
  have hn2 : orientationSign n * orientationSign n = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_orientationSign n) with h1 | h1 <;> rw [h1] <;> rfl
  have hc2 : collarSign n * collarSign n = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_collarSign n) with h1 | h1 <;> rw [h1] <;> rfl
  obtain ⟨i, w, hw⟩ := (mem_zeroEdge_iff τ F a.1).mp a.2
  have hai : a.1.1.1 i = 0 := by
    rw [← hw]
    exact facet_apply_self i w.1
  have hwpos (j : Fin (n+k+1)) : 0 < w.1.1 j := by
    refine lt_of_le_of_ne (w.1.2.1 j) fun h0 => Fin.succAbove_ne i j ?_
    have h1 : a.1.1.1 (i.succAbove j) = 0 := by
      rw [← hw]
      change (facet i w.1).1 (i.succAbove j) = 0
      rw [facet_apply_succAbove, ← h0]
    exact (ha i (i.succAbove j) hai h1).symm
  obtain ⟨e, ε, He⟩ := exists_frameParametrization h (facetMorphism i ≫ F)
    (rfl : n+k = n+k) w hwpos
  have h1 := hor i rfl w e ε hwpos He
  let V : Set (zeroSet τ (facetMorphism i ≫ F)) := ⋂ j, Set.ofPred fun v => 0 < v.1.1 j
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.isOpen_inter_preimage_symm <| isOpen_iInter_of_finite fun j => isOpen_lt
      continuous_const
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val))
  obtain ⟨ρ, hρ, g, hg, hg0, hgval, hgmem, hgm, hgcl⟩ :=
    exists_box_parametrization e w He.1 _ hO ⟨e.map_source He.1, by
      refine mem_iInter.mpr fun j => ?_
      change 0 < (e.symm (e w)).1.1 j
      rw [e.left_inv He.1]
      exact hwpos j⟩
  have hgpos (u : Fin n → ℝ) (j : Fin (n+k+1)) : 0 < (g u).1.1 j := by
    rw [hgval]
    exact mem_iInter.mp (hgmem u).1.2 j
  obtain ⟨f, hf, hfc⟩ := exists_faceHalfSpace (τ := τ) F hδ hδ0 hδ1 hprod i g hg
  let sg : C(Fin n → ℝ, zeroEdge τ F) := (ι i).comp g
  have hσi : Function.Injective sg := (hιinj i).comp hg.injective
  have hσf (u : Fin n → ℝ) : (sg u).1 = f (0, u) := by
    obtain ⟨s, hs, hfs⟩ := hfc 0 u
    have hs0 : (s : ℝ) = 0 := by
      rw [hs]
      change δ * (((0 : NNReal) : ℝ) / (1 + ((0 : NNReal) : ℝ))) = 0
      rw [NNReal.coe_zero, zero_div, mul_zero]
    refine Subtype.ext (Eq.trans ?_ hfs.symm)
    change facet i (g u).1 = faceCone i (g u).1 s
    refine Subtype.ext (funext fun j => ?_)
    rw [faceCone_apply, hs0, sub_zero, one_mul, zero_mul, add_zero]
  have hfA (a' : NNReal) (u : Fin n → ℝ) (ht : f (a', u) ∈ zeroEdge τ F) : a' = 0 := by
    obtain ⟨s, hs, hfs⟩ := hfc a' u
    obtain ⟨j, hj⟩ := ht
    change (f (a', u)).1.1 j = 0 at hj
    rw [hfs] at hj
    have hslt : (s : ℝ) < 1 := by
      rw [hs]
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (halfLineMap a').2.2
        hδ.le).trans_eq (mul_one δ)) hδ1
    cases j using Fin.succAboveCases i with
    | x =>
      rw [faceCone_apply_self, hs] at hj
      have h2 : ((halfLineMap a' : unitInterval) : ℝ) = 0 :=
        (mul_eq_zero.mp hj).resolve_left hδ.ne'
      have h3 : (a' : ℝ) / (1 + a') = 0 := h2
      have h4 : (1 : ℝ) + a' ≠ 0 := by
        have := a'.coe_nonneg
        positivity
      rcases div_eq_zero_iff.mp h3 with h5 | h5
      · exact NNReal.coe_eq_zero.mp h5
      · exact absurd h5 h4
    | p j =>
      rw [faceCone_apply_succAbove] at hj
      exact absurd ((mul_eq_zero.mp hj).resolve_left (sub_pos.mpr hslt).ne')
        (hgpos u j).ne'
  have hσ0 : sg 0 = a := by
    refine Subtype.ext ?_
    change zeroInclusion τ F (facetMorphism i) (g 0) = a.1
    rw [hg0]
    exact hw
  set c : ℤ := orientationSign n * (ε : ℤ) with hc
  have hε2 : (ε : ℤ) * (ε : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hcc : c * c = 1 := by
    rw [hc]
    linear_combination ((ε : ℤ) * (ε : ℤ)) * hn2 + hε2
  set k₀ : ℤ := o * (-1)^i.val * c with hk₀
  have hk2 : k₀ * k₀ = 1 := by
    have ho2 : o * o = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_orientationSign (n+1)) with h1 | h1 <;>
        rw [ho, h1] <;> rfl
    have hi2 : (-1 : ℤ)^i.val * (-1)^i.val = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hk₀]
    linear_combination ((-1 : ℤ)^i.val * (-1)^i.val * (c * c)) * ho2 + (c * c) * hi2 + hcc
  refine ⟨f, hf, sg, hσi, hσf, hfA, hσ0, k₀, hk2, ?_, ?_⟩
  · exact pointClass_edge F z o mc hmc hmcyc i a ha hai w g hg0 hσ0 hgm e He.1 c hcc
      h1 hgcl sg rfl hσi
  · have hx : f (1/4, 0) ∉ zeroEdge τ F :=
      notMem_of_halfSpace (X := TopCat.of (zeroSet τ F)) f hfA
    have h3 : k₀ * collarSign n = ((-(-1) ^ i.val * ε : ℤˣ) : ℤ) := by
      have h4 : o = orientationSign n * -collarSign n := orientationSign_succ n
      have h5 : ((-(-1) ^ i.val * ε : ℤˣ) : ℤ) = -(-1) ^ i.val * (ε : ℤ) := by
        push_cast
        ring
      rw [h5, hk₀, hc, h4]
      linear_combination (-((-1 : ℤ)^i.val) * (ε : ℤ) * (collarSign n * collarSign n)) * hn2 -
        ((-1 : ℤ)^i.val * (ε : ℤ)) * hc2
    rw [h3]
    exact interiorClass_edge h F hF hpar i hδ hδ0 hδ1 hprod w hwpos e ε He hρ g hg0 hgval
      (fun u => (hgmem u).2) f hf hfc hx _

theorem exists_zeroFilling {τ : C(Simplex m, ThomSpace q k Y)} (h : IsTransverseSimplex τ)
    {n : ℕ} (hr : r = n + k) (F : ⦋r+1⦌ₛ ⟶ ⦋m⦌ₛ)
    (z : ∀ i : Fin (r+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n)
    (hz : ∑ i : Fin (r+2), (-1 : ℤ)^i.val •
      Chains.push ℤ (zeroInclusion τ F (facetMorphism i)) n (z i) ∈
        (singularComplex ℤ (zeroSet τ F)).cycles n)
    (hor : ∀ i, IsOrientedZeroChain τ (facetMorphism i ≫ F) n (z i)) :
    ∃ y : Chains ℤ (zeroSet τ F) (n+1),
      Chains.boundary ℤ n y = ∑ i : Fin (r+2), (-1 : ℤ)^i.val •
        Chains.push ℤ (zeroInclusion τ F (facetMorphism i)) n (z i) ∧
      IsOrientedZeroChain τ F (n+1) y := by
  subst hr
  have hF : n+k+1 = n+1+k := by omega
  have : T2Space (TopCat.of (zeroSet τ F)) := inferInstanceAs (T2Space (zeroSet τ F))
  have : CompactSpace (TopCat.of (zeroSet τ F)) := inferInstanceAs (CompactSpace (zeroSet τ F))
  obtain ⟨cs, hpos, hpar⟩ := exists_interior_charted h F hF n.succ_pos
  let := cs
  obtain ⟨cse⟩ := h.exists_edge_chartedSpace F hF
  let := cse
  obtain ⟨K⟩ := h.exists_manifoldCollar F
  obtain ⟨δ₀, hδ₀, hprod⟩ := (h.comp F).product
  obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ δ < 1 :=
    ⟨min (δ₀/2) (1/2), lt_min (half_pos hδ₀) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  set o := orientationSign (n+1) with ho
  have ho2 : o * o = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_orientationSign (n+1)) with h1 | h1 <;>
      rw [ho, h1] <;> rfl
  set mc : Chains ℤ (zeroEdge τ F) n :=
    o • ∑ i : Fin (n+k+2), (-1 : ℤ)^i.val • Chains.push ℤ (edgeInclusion τ F i) n (z i) with hmc
  have hpush : Chains.push ℤ (Chains.inclusion (X := TopCat.of (zeroSet τ F)) (zeroEdge τ F)) n
      mc = o • ∑ i : Fin (n+k+2), (-1 : ℤ)^i.val •
        Chains.push ℤ (zeroInclusion τ F (facetMorphism i)) n (z i) := by
    rw [hmc, map_zsmul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, push_comp]
    rfl
  have hmcyc : mc ∈ (singularComplex ℤ (zeroEdge τ F)).cycles n := by
    refine mem_cycles_of_push (Chains.inclusion (X := TopCat.of (zeroSet τ F)) (zeroEdge τ F))
      Subtype.val_injective n mc ?_
    rw [hpush]
    exact Submodule.smul_mem _ o hz
  have hex := ManifoldCollar.exists_collaredFundamentalCycle_of_halfSpaces
    (W := TopCat.of (zeroSet τ F)) (A := zeroEdge τ F) K (isClosed_zeroEdge τ F) n hpos mc hmcyc
    _ (dense_zeroEdge_facets F hδ₀ hprod)
    (fun a ha => by
      obtain ⟨f, hf, sg, hσi, h1, hfA, h2, k, _, h3, h4⟩ :=
        exists_edge_halfSpace h F hF hpar hδ hδ0 hδ1 hprod z hor mc hmc hmcyc a ha
      exact ⟨f, hf, sg, hσi, h1, hfA, h2, k, h3, h4⟩)
  obtain ⟨D, hDe, hDc⟩ := hex
  refine ⟨o • D.chain, ?_, ?_⟩
  · have h1 : Chains.boundary ℤ n D.chain =
        Chains.push ℤ (Chains.inclusion (X := TopCat.of (zeroSet τ F)) (zeroEdge τ F)) n mc := by
      rw [← hDe]
      exact D.edge_eq
    refine (map_zsmul _ o D.chain).trans ?_
    rw [h1, hpush, smul_smul, ho2, one_smul]
  · refine isOrientedZeroChain_of_reference _ fun hr' x hx => ?_
    have hxA : x ∉ zeroEdge τ F := fun ⟨j, hj⟩ => (hx j).ne' hj
    obtain ⟨c₁, H₁, hc₁⟩ := exists_interior_reference hr' hpar x hxA
    refine ⟨c₁, 1, H₁, ?_⟩
    have h1 : (orientationSign (n+1) * ((1 : ℤˣ) : ℤ)) • (o • D.chain) = D.chain := by
      rw [Units.val_one, mul_one, ← ho, smul_smul, ho2, one_smul]
    rw [h1]
    exact ⟨(Chains.supportedComplex ℤ ({x}ᶜ : Set (TopCat.of (zeroSet τ F)))).projection_mem_cycles.mpr
      (ManifoldCollar.integralRelativeChainClass_cycle (W := TopCat.of (zeroSet τ F))
        D.chain D.edge D.edge_eq x hxA), (hDc x hxA).trans hc₁.symm⟩

end Novikov

end
