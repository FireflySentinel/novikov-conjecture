module

public import Novikov.WallSurgery.Tori.Normal.Grass
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

open Matrix Function Set

namespace Novikov.WallSurgery.Tori

variable {m : ℕ}

def orthProj (T : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  T * (T + Tᵀ - 1)⁻¹

theorem det_orthProj_ne_zero {T : Matrix (Fin m) (Fin m) ℝ} (h : T * T = T) :
    (T + Tᵀ - 1).det ≠ 0 := by
  set S := T + Tᵀ - 1 with hS
  have ht : Tᵀ * Tᵀ = Tᵀ := by rw [← transpose_mul, h]
  have Ss : Sᵀ = S := by rw [hS, transpose_sub, transpose_add, transpose_transpose,
    transpose_one, add_comm]
  intro d0
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr d0
  have sq : Sᵀ * S = 1 + (T - Tᵀ)ᵀ * (T - Tᵀ) := by
    rw [Ss, transpose_sub, transpose_transpose, hS]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, h, ht]
    abel
  have z : (Sᵀ * S) *ᵥ v = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero]
  rw [sq, add_mulVec, one_mulVec] at z
  have q := congrArg (v ⬝ᵥ ·) z
  change v ⬝ᵥ (v + ((T - Tᵀ)ᵀ * (T - Tᵀ)) *ᵥ v) = v ⬝ᵥ 0 at q
  rw [dotProduct_add, dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose] at q
  have a : 0 ≤ ((T - Tᵀ) *ᵥ v) ⬝ᵥ ((T - Tᵀ) *ᵥ v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have b : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact v0 (dotProduct_self_eq_zero.mp (le_antisymm (by linarith) b))

theorem orthProj_spec {T : Matrix (Fin m) (Fin m) ℝ} (h : T * T = T) :
    (orthProj T)ᵀ = orthProj T ∧ orthProj T * T = T ∧ T * orthProj T = orthProj T := by
  set S := T + Tᵀ - 1 with hS
  have u : IsUnit S.det := isUnit_iff_ne_zero.mpr (det_orthProj_ne_zero h)
  have ht : Tᵀ * Tᵀ = Tᵀ := by rw [← transpose_mul, h]
  have Ss : Sᵀ = S := by rw [hS, transpose_sub, transpose_add, transpose_transpose,
    transpose_one, add_comm]
  have TS : T * S = T * Tᵀ := by
    rw [hS, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, h]
    abel
  have ST : S * T = Tᵀ * T := by
    rw [hS, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, h]
    abel
  have STt : S * Tᵀ = T * Tᵀ := by
    have := congrArg transpose TS
    rwa [transpose_mul, transpose_mul, transpose_transpose, Ss] at this
  have left : S⁻¹ * S = 1 := nonsing_inv_mul S u
  have right : S * S⁻¹ = 1 := mul_nonsing_inv S u
  have swap : S⁻¹ * Tᵀ = T * S⁻¹ := by
    have e : Tᵀ * S = S * T := by
      have h1 := congrArg transpose ST
      rw [transpose_mul, transpose_mul, transpose_transpose, Ss] at h1
      exact h1.trans ST.symm
    have := congrArg (fun X => S⁻¹ * X * S⁻¹) e
    change S⁻¹ * (Tᵀ * S) * S⁻¹ = S⁻¹ * (S * T) * S⁻¹ at this
    rwa [← Matrix.mul_assoc S⁻¹ S, left, Matrix.one_mul, ← Matrix.mul_assoc S⁻¹ Tᵀ,
      Matrix.mul_assoc (S⁻¹ * Tᵀ), right, Matrix.mul_one] at this
  have sym : (orthProj T)ᵀ = orthProj T := by
    unfold orthProj
    rw [← hS, transpose_mul, transpose_nonsing_inv, Ss, swap]
  have T3 : T * S * S = T * Tᵀ * T := by
    rw [TS, Matrix.mul_assoc T Tᵀ S, Matrix.mul_assoc T Tᵀ T]
    congr 1
    have := congrArg transpose ST
    rwa [transpose_mul, transpose_mul, transpose_transpose, Ss] at this
  have S2T : S * S * T = T * Tᵀ * T := by
    rw [Matrix.mul_assoc, ST, ← Matrix.mul_assoc, STt]
  have comm : T * (S * S) = S * S * T := by rw [← Matrix.mul_assoc, T3, S2T]
  have u2 : IsUnit (S * S).det := by
    rw [det_mul]
    exact u.mul u
  have comm' : (S * S)⁻¹ * T = T * (S * S)⁻¹ := by
    have := congrArg (fun X => (S * S)⁻¹ * X * (S * S)⁻¹) comm
    change (S * S)⁻¹ * (T * (S * S)) * (S * S)⁻¹ = (S * S)⁻¹ * (S * S * T) * (S * S)⁻¹ at this
    rw [← Matrix.mul_assoc (S * S)⁻¹ T, Matrix.mul_assoc ((S * S)⁻¹ * T),
      mul_nonsing_inv _ u2, Matrix.mul_one, ← Matrix.mul_assoc (S * S)⁻¹ (S * S),
      nonsing_inv_mul _ u2, Matrix.one_mul] at this
    exact this
  have inv : S⁻¹ = S * (S * S)⁻¹ := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, right, Matrix.one_mul]
  have PT : orthProj T * T = T := by
    unfold orthProj
    rw [← hS, inv]
    have e : T * (S * (S * S)⁻¹) * T = T * S * T * (S * S)⁻¹ := by
      simp only [Matrix.mul_assoc]
      rw [comm']
    rw [e, TS, ← T3, Matrix.mul_assoc T S S, Matrix.mul_assoc T, mul_nonsing_inv _ u2,
      Matrix.mul_one]
  have TP : T * orthProj T = orthProj T := by
    unfold orthProj
    rw [← Matrix.mul_assoc, h]
  exact ⟨sym, PT, TP⟩

theorem orthProj_idem {T : Matrix (Fin m) (Fin m) ℝ} (h : T * T = T) :
    orthProj T * orthProj T = orthProj T := by
  have PT := (orthProj_spec h).2.1
  conv_lhs => arg 2; unfold orthProj
  rw [← Matrix.mul_assoc, PT]
  rfl

theorem trace_orthProj {T : Matrix (Fin m) (Fin m) ℝ} (h : T * T = T) :
    (orthProj T).trace = T.trace := by
  obtain ⟨-, PT, TP⟩ := orthProj_spec h
  conv_lhs => rw [← TP]
  rw [trace_mul_comm, PT]

theorem orthProj_congr {T T' : Matrix (Fin m) (Fin m) ℝ} (h : T * T = T) (h' : T' * T' = T')
    (a : T * T' = T') (b : T' * T = T) : orthProj T = orthProj T' := by
  obtain ⟨s, PT, TP⟩ := orthProj_spec h
  obtain ⟨s', PT', TP'⟩ := orthProj_spec h'
  have key : ∀ {A B : Matrix (Fin m) (Fin m) ℝ}, A * B = B → orthProj A * A = A →
      A * orthProj B = orthProj B → orthProj A * orthProj B = orthProj B := by
    intro A B _ pa ab
    conv_lhs => rw [← ab]
    rw [← Matrix.mul_assoc, pa, ab]
  have x : T * orthProj T' = orthProj T' := by
    conv_lhs => rw [← TP']
    rw [← Matrix.mul_assoc, a, TP']
  have y : T' * orthProj T = orthProj T := by
    conv_lhs => rw [← TP]
    rw [← Matrix.mul_assoc, b, TP]
  have e1 := key a PT x
  have e2 := key b PT' y
  have := congrArg transpose e2
  rw [transpose_mul, s, s'] at this
  exact this.symm.trans e1

theorem orthProj_of_symm {T : Matrix (Fin m) (Fin m) ℝ} (h : T * T = T) (s : Tᵀ = T) :
    orthProj T = T := by
  unfold orthProj
  rw [s]
  have e : (T + T - 1) * (T + T - 1) = 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, h]
    abel
  rw [inv_eq_right_inv e, Matrix.mul_sub, Matrix.mul_add, h, Matrix.mul_one, add_sub_cancel_right]

theorem continuous_orthProj_comp {X : Type*} [TopologicalSpace X]
    {T : X → Matrix (Fin m) (Fin m) ℝ} (hT : Continuous T) (h : ∀ x, T x * T x = T x) :
    Continuous fun x => orthProj (T x) := by
  have S : Continuous fun x => T x + (T x)ᵀ - 1 :=
    (hT.add hT.matrix_transpose).sub continuous_const
  have inv : Continuous fun x => (T x + (T x)ᵀ - 1)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (S.matrix_det.inv₀ fun x => det_orthProj_ne_zero (h x)).smul S.matrix_adjugate
  exact hT.matrix_mul inv

theorem continuous_conj_inverse {X : Type*} [TopologicalSpace X]
    {L Q : X → Matrix (Fin m) (Fin m) ℝ} (hL : Continuous L) (hQ : Continuous Q)
    (h : ∀ x, (L x).det ≠ 0) : Continuous fun x => L x * Q x * (L x)⁻¹ := by
  have inv : Continuous fun x => (L x)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hL.matrix_det.inv₀ h).smul hL.matrix_adjugate
  exact (hL.matrix_mul hQ).matrix_mul inv

end Novikov.WallSurgery.Tori
