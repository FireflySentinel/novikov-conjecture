module

public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingStable

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

def rotationExtension {ι κ : Type*} [Fintype κ] [DecidableEq ι] (E : Matrix ι κ ℝ)
    (g : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  E * g * Eᵀ + (1 - E * Eᵀ)

theorem rotationExtension_one {N K : ℕ} (E : Matrix (Fin N) (Fin K) ℝ) :
    rotationExtension E 1 = 1 := by
  unfold rotationExtension
  rw [Matrix.mul_one, add_sub_cancel]

theorem rotationExtension_comp {N K L : ℕ} (E : Matrix (Fin N) (Fin K) ℝ)
    (F : Matrix (Fin K) (Fin L) ℝ) (g : Matrix (Fin L) (Fin L) ℝ) :
    rotationExtension E (rotationExtension F g) = rotationExtension (E * F) g := by
  unfold rotationExtension
  rw [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  abel

theorem continuous_rotationExtension {X : Type*} [TopologicalSpace X] {N K : ℕ}
    (E : Matrix (Fin N) (Fin K) ℝ) {g : X → Matrix (Fin K) (Fin K) ℝ} (hg : Continuous g) :
    Continuous fun x => rotationExtension E (g x) :=
  ((continuous_const.matrix_mul hg).matrix_mul continuous_const).add continuous_const

theorem rotationExtension_orthogonal {N K : ℕ} (E : Matrix (Fin N) (Fin K) ℝ)
    (hE : Eᵀ * E = 1) (g : Matrix (Fin K) (Fin K) ℝ) (hg : gᵀ * g = 1) :
    (rotationExtension E g)ᵀ * rotationExtension E g = 1 := by
  unfold rotationExtension
  set P : Matrix (Fin N) (Fin N) ℝ := 1 - E * Eᵀ with hP
  have Ps : Pᵀ = P := by
    rw [hP, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  have PE : P * E = 0 := by
    rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one, sub_self]
  have EP : Eᵀ * P = 0 := by
    have := congrArg Matrix.transpose PE
    rwa [transpose_mul, Ps, transpose_zero] at this
  have Pi : P * P = P := by
    conv_lhs => arg 2; rw [hP]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, PE, Matrix.zero_mul, sub_zero]
  have t : (E * g * Eᵀ + P)ᵀ = E * gᵀ * Eᵀ + P := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, Ps, Matrix.mul_assoc]
  have first : E * gᵀ * Eᵀ * (E * g * Eᵀ) = E * Eᵀ := by
    rw [Matrix.mul_assoc (E * gᵀ), Matrix.mul_assoc E g, ← Matrix.mul_assoc Eᵀ, hE,
      Matrix.one_mul, Matrix.mul_assoc E, ← Matrix.mul_assoc gᵀ, hg, Matrix.one_mul]
  have second : E * gᵀ * Eᵀ * P = 0 := by
    rw [Matrix.mul_assoc, EP, Matrix.mul_zero]
  have third : P * (E * g * Eᵀ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, PE, Matrix.zero_mul, Matrix.zero_mul]
  rw [t, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, first, second, third, Pi, add_zero,
    zero_add, hP, add_sub_cancel]

theorem rotationExtension_submatrix {ι ι' κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq ι']
    (E : Matrix ι κ ℝ) (g : Matrix κ κ ℝ) (f : ι' ≃ ι) [Fintype ι] [Fintype ι'] :
    (rotationExtension E g).submatrix f f = rotationExtension (E.submatrix f id) g := by
  refine Matrix.ext fun i l => ?_
  have q : (1 : Matrix ι ι ℝ) (f i) (f l) = (1 : Matrix ι' ι' ℝ) i l := by
    rw [Matrix.one_apply, Matrix.one_apply]
    exact ite_congr (propext f.injective.eq_iff) (fun _ => rfl) fun _ => rfl
  change (E * g * Eᵀ) (f i) (f l) + ((1 : Matrix ι ι ℝ) (f i) (f l) - (E * Eᵀ) (f i) (f l)) =
    (E * g * Eᵀ) (f i) (f l) + ((1 : Matrix ι' ι' ℝ) i l - (E * Eᵀ) (f i) (f l))
  rw [q]

theorem rotationExtension_fromRows_right {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (g : Matrix β β ℝ) :
    rotationExtension (fromRows (0 : Matrix α β ℝ) (1 : Matrix β β ℝ)) g = fromBlocks 1 0 0 g := by
  unfold rotationExtension
  rw [transpose_fromRows, transpose_zero, transpose_one, fromRows_mul, fromRows_mul_fromCols,
    fromRows_mul_fromCols]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one]
  rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_add]
  simp only [neg_zero, add_zero, zero_add, add_neg_cancel]

theorem rotationExtension_fromRows_left {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (g : Matrix α α ℝ) :
    rotationExtension (fromRows (1 : Matrix α α ℝ) (0 : Matrix β α ℝ)) g = fromBlocks g 0 0 1 := by
  unfold rotationExtension
  rw [transpose_fromRows, transpose_zero, transpose_one, fromRows_mul, fromRows_mul_fromCols,
    fromRows_mul_fromCols]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one]
  rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_add]
  simp only [neg_zero, add_zero, zero_add, add_neg_cancel]

theorem orthonormal_submatrix {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq κ]
    (E : Matrix ι κ ℝ) (hE : Eᵀ * E = 1) (f : ι' ≃ ι) :
    (E.submatrix f id)ᵀ * E.submatrix f id = 1 := by
  rw [transpose_submatrix, submatrix_mul_equiv, hE, submatrix_id_id]

theorem exists_stabilized_embedding (m K J : ℕ) :
    ∃ E : Matrix (Fin (m + (K + J))) (Fin K) ℝ, Eᵀ * E = 1 ∧
      ∀ g : Matrix (Fin K) (Fin K) ℝ,
        castMatrix (Nat.add_assoc m K J) (stabMatrix (blockDiag m K g) J) =
          rotationExtension E g := by
  obtain ⟨E1, o1, b1⟩ : ∃ E1 : Matrix (Fin (m + K)) (Fin K) ℝ, E1ᵀ * E1 = 1 ∧
      ∀ g : Matrix (Fin K) (Fin K) ℝ, blockDiag m K g = rotationExtension E1 g := by
    refine ⟨(fromRows (0 : Matrix (Fin m) (Fin K) ℝ) 1).submatrix finSumFinEquiv.symm id,
      orthonormal_submatrix _ ?_ _, fun g => ?_⟩
    · rw [transpose_fromRows, fromCols_mul_fromRows, transpose_zero, Matrix.zero_mul,
        transpose_one, Matrix.one_mul, zero_add]
    · rw [← rotationExtension_submatrix, rotationExtension_fromRows_right]
      rfl
  obtain ⟨E2, o2, b2⟩ : ∃ E2 : Matrix (Fin (m + K + J)) (Fin (m + K)) ℝ, E2ᵀ * E2 = 1 ∧
      ∀ M : Matrix (Fin (m + K)) (Fin (m + K)) ℝ, stabMatrix M J = rotationExtension E2 M := by
    refine ⟨(fromRows (1 : Matrix (Fin (m + K)) (Fin (m + K)) ℝ)
      (0 : Matrix (Fin J) (Fin (m + K)) ℝ)).submatrix finSumFinEquiv.symm id,
      orthonormal_submatrix _ ?_ _, fun g => ?_⟩
    · rw [transpose_fromRows, fromCols_mul_fromRows, transpose_zero, Matrix.zero_mul,
        transpose_one, Matrix.one_mul, add_zero]
    · rw [← rotationExtension_submatrix, rotationExtension_fromRows_left]
      rfl
  refine ⟨(E2 * E1).submatrix (finCongr (Nat.add_assoc m K J)).symm id,
    orthonormal_submatrix _ ?_ _, fun g => ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E2ᵀ, o2, Matrix.one_mul, o1]
  · rw [b1, b2, rotationExtension_comp, ← rotationExtension_submatrix]
    rfl

theorem clutchHom_eq_of_homotopy {s N : ℕ} (hs : 0 < s)
    (D0 D1 : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (h0 : D0 (basePoint s hs) = 1) (h1 : D1 (basePoint s hs) = 1)
    (q0 q1 : Ω^ (Fin s) (HandleSphere (s + 1)) (basePoint s hs))
    (H : C(unitInterval × (Fin s → unitInterval), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (H0 : ∀ x, H (0, x) = D0 (q0 x)) (H1 : ∀ x, H (1, x) = D1 (q1 x))
    (Hb : ∀ τ, ∀ x ∈ Cube.boundary (Fin s), H (τ, x) = 1) :
    (Quotient.mk _ (clutchLoop hs D0 h0 q0) :
      HomotopyGroup.Pi (s + 1) (OrientedPlane (N + N) N) (basePlane N)) =
      Quotient.mk _ (clutchLoop hs D1 h1 q1) := by
  refine Quotient.sound ⟨?_⟩
  have init : Continuous fun y : Fin (s + 1) → unitInterval => Fin.init y :=
    continuous_pi fun i => continuous_apply i.castSucc
  have last : Continuous fun z : unitInterval × (Fin (s + 1) → unitInterval) =>
      Real.pi / 2 * (z.2 (Fin.last s) : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply (Fin.last s)).comp continuous_snd))
  refine
    { toFun := fun z => clutchPlane (H (z.1, Fin.init z.2))
        (Real.pi / 2 * (z.2 (Fin.last s) : ℝ))
      continuous_toFun := continuous_clutchPlane
        (H.continuous.comp (continuous_fst.prodMk (init.comp continuous_snd))) last
      map_zero_left := fun y => ?_
      map_one_left := fun y => ?_
      prop' := fun τ y hy => ?_ }
  · change clutchPlane (H (0, Fin.init y)) _ = clutchPlane (D0 (q0 (Fin.init y))) _
    rw [H0]
  · change clutchPlane (H (1, Fin.init y)) _ = clutchPlane (D1 (q1 (Fin.init y))) _
    rw [H1]
  · have base : (clutchLoop hs D0 h0 q0).1 y = basePlane N := (clutchLoop hs D0 h0 q0).2 y hy
    change clutchPlane (H (τ, Fin.init y)) (Real.pi / 2 * (y (Fin.last s) : ℝ)) =
      (clutchLoop hs D0 h0 q0).1 y
    rw [base]
    obtain ⟨i, hi⟩ := hy
    induction i using Fin.lastCases with
    | last =>
      rcases hi with hi | hi
      · rw [hi, Set.Icc.coe_zero, mul_zero, clutchPlane_zero]
      · rw [hi, Set.Icc.coe_one, mul_one, clutchPlane_half]
    | cast i => rw [Hb τ (Fin.init y) ⟨i, hi⟩, clutchPlane_one]

theorem planeClass_clutch_eq {s N j : ℕ} [Nonempty (Fin s)] (hs : 0 < s)
    (c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1)))
    (D0 D1 : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (h0 : D0 (basePoint s hs) = 1) (h1 : D1 (basePoint s hs) = 1)
    (q0 q1 : Ω^ (Fin s) (HandleSphere (s + 1)) (basePoint s hs))
    (H : C(unitInterval × (Fin s → unitInterval), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (H0 : ∀ x, H (0, x) = D0 (q0 x)) (H1 : ∀ x, H (1, x) = D1 (q1 x))
    (Hb : ∀ τ, ∀ x ∈ Cube.boundary (Fin s), H (τ, x) = 1) :
    planeClass c (Nat.le_add_left N N)
        ((cubeSphereModel s).descLoop (clutchLoop hs D0 h0 q0)) j =
      planeClass c (Nat.le_add_left N N)
        ((cubeSphereModel s).descLoop (clutchLoop hs D1 h1 q1)) j := by
  have value (D : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
      (h : D (basePoint s hs) = 1)
      (q : Ω^ (Fin s) (HandleSphere (s + 1)) (basePoint s hs)) :
      planeClass c (Nat.le_add_left N N)
        ((cubeSphereModel s).descLoop (clutchLoop hs D h q)) j =
      loopClass s (4 * (j + 1)) (planeTangentClass (q := N + N) (k := N) (d := N) rfl (c j))
        (Quotient.mk _ (clutchLoop hs D h q)) := by
    rw [← planeTangentClass_eq_planeClass c (show N + N = N + N from rfl)]
    exact (loopClass_mk s (4 * (j + 1)) _ _ (clutchLoop hs D h q)
      fun t => (cubeSphereModel s).descLoop_map _ t).symm
  rw [value, value, clutchHom_eq_of_homotopy hs D0 D1 h0 h1 q0 q1 H H0 H1 Hb]

end Novikov.HomotopySphere.EvenSurgery.Closing
