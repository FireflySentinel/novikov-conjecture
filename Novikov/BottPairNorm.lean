module

public import Novikov.BottNorm
public import Novikov.GradedPairing

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Classical Matrix Matrix.Norms.Operator

namespace Novikov.Cut

variable {G A X d : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]

local notation "B" => CutAlgebra α
local notation "T" => Matrix (X×X) (X×X) (Matrix d d B)

def baseCutSeminorm : RingSeminorm (Matrix ((X×X)×d) ((X×X)×d) B) :=
  pullbackSeminorm (dominationSeminorm (X := X) (D := Matrix d d B))
    (Matrix.compRingEquiv (X×X) d B).symm.toRingHom

omit [α.PreservesStar] in
@[simp] theorem baseCutSeminorm_apply (v : T) :
    (baseCutSeminorm (X := X) (d := d) (α := α)) (Matrix.compRingEquiv _ _ _ v) = domNorm v := by
  rw [baseCutSeminorm,pullbackSeminorm_apply]
  simp

theorem norm_star_matrix_le (v : Matrix d d B) :
    ‖star v‖ ≤ (Fintype.card d : ℝ)*‖v‖ := by
  apply row_bound_op (by positivity)
  intro i
  calc
    _ = ∑ j, ‖v j i‖ := by simp [Matrix.star_apply, norm_star]
    _ ≤ ∑ _ : d, ‖v‖ := Finset.sum_le_sum fun j _ => norm_entry_le_op v j i
    _ = _ := by simp [nsmul_eq_mul]

omit [α.PreservesStar] [Fintype X] [DecidableEq X] in
theorem norm_signed (deg : X → ZMod 2) (i : X×X) (v : Matrix d d B) :
    ‖signed deg i v‖ = ‖v‖ := by unfold signed; split <;> simp

def pairingConstant (α : IsometricAction ℂ G A) (Jc : Matrix d d ℂ) : ℝ :=
  (Fintype.card d : ℝ) * ‖scalarLift α Jc‖^2

omit [α.PreservesStar] in
theorem pairingConstant_nonneg (Jc : Matrix d d ℂ) : 0 ≤ pairingConstant α Jc := by
  unfold pairingConstant
  positivity

theorem pairSharp_domNorm (deg : X → ZMod 2) (Jc : Matrix d d ℂ) (v : T) :
    domNorm ((transferPairing α deg Jc) * star v * (transferPairing α deg Jc)) ≤
      pairingConstant α Jc * domNorm v := by
  let C := pairingConstant α Jc
  have hC : 0 ≤ C := pairingConstant_nonneg Jc
  refine (domNorm_le_swap (V := C • v) ?_).trans ?_
  · intro i j
    rw [Matrix.smul_apply,norm_smul,Real.norm_of_nonneg hC]
    change ‖(pair deg (scalarLift α Jc) * star v * pair deg (scalarLift α Jc)) i j‖ ≤ _
    rw [mul_pair_apply,pair_mul_apply,Matrix.star_apply]
    calc
      _ ≤ ‖signed deg i (scalarLift α Jc) * star (v j.swap i.swap)‖ *
          ‖signed deg j (scalarLift α Jc)‖ := norm_mul_le _ _
      _ ≤ (‖scalarLift α Jc‖ * ‖star (v j.swap i.swap)‖) * ‖scalarLift α Jc‖ := by
        rw [norm_signed]
        gcongr
        exact (norm_mul_le _ _).trans_eq (by rw [norm_signed])
      _ ≤ (‖scalarLift α Jc‖ * ((Fintype.card d : ℝ)*‖v j.swap i.swap‖)) * ‖scalarLift α Jc‖ := by
        gcongr
        exact norm_star_matrix_le _
      _ = _ := by unfold C pairingConstant; ring
  · simpa only [Real.norm_of_nonneg hC] using domNorm_smul_le C v

theorem baseCutSeminorm_sharp (deg : X → ZMod 2) (Jc : Matrix d d ℂ)
    (v : Matrix ((X×X)×d) ((X×X)×d) B) :
    (baseCutSeminorm (X := X) (d := d) (α := α))
      (sharp (Matrix.compRingEquiv _ _ _ (transferPairing α deg Jc)) v) ≤
    pairingConstant α Jc * (baseCutSeminorm (X := X) (d := d) (α := α)) v := by
  obtain ⟨w,rfl⟩ := (Matrix.compRingEquiv (X×X) d B).surjective v
  have he :
      sharp (Matrix.compRingEquiv _ _ _ (transferPairing α deg Jc)) (Matrix.compRingEquiv _ _ _ w) =
      Matrix.compRingEquiv _ _ _ ((transferPairing α deg Jc)*star w*(transferPairing α deg Jc)) := by
    unfold sharp
    rw [map_mul,map_mul,compRingEquiv_star]
  rw [he,baseCutSeminorm_apply,baseCutSeminorm_apply]
  exact pairSharp_domNorm deg Jc w

omit [α.PreservesStar] in
theorem baseCutSeminorm_diag (H : ((X×X)×d) → ℝ) (hH : ∀ i, |H i| ≤ 1) :
    (baseCutSeminorm (X := X) (d := d) (α := α)) (realDiagonal (R := B) H) ≤ 1 := by
  unfold baseCutSeminorm
  rw [pullbackSeminorm_apply,dominationSeminorm_apply]
  change domNorm ((Matrix.comp _ _ _ _ _).symm (realDiagonal H)) ≤ 1
  rw [realDiagonal,Matrix.comp_symm_diagonal]
  apply domNorm_diagonal_le
  intro i
  apply row_bound_op zero_le_one
  intro k
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.diagonal_apply_eq, Algebra.algebraMap_eq_smul_one, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one]
    exact hH _
  · intro j _ h
    simp [Matrix.diagonal_apply_ne _ h.symm]
  · simp


omit [α.PreservesStar] in
theorem baseCutSeminorm_entry (a : Matrix ((X×X)×d) ((X×X)×d) B) (i j : (X×X)×d) :
    ‖a i j‖ ≤ (baseCutSeminorm (X := X) (d := d) (α := α)) a := by
  obtain ⟨w,rfl⟩ := (Matrix.compRingEquiv (X×X) d B).surjective a
  rw [baseCutSeminorm_apply]
  exact (norm_entry_le_op (w i.1 j.1) i.2 j.2).trans (norm_entry_le_domNorm w i.1 j.1)

omit [α.PreservesStar] in
theorem baseCutSeminorm_continuous :
    Continuous ⇑(baseCutSeminorm (X := X) (d := d) (α := α)) := by
  have h : Continuous fun a : Matrix ((X×X)×d) ((X×X)×d) B =>
      (Matrix.compRingEquiv (X×X) d B).symm a := by
    apply continuous_matrix
    intro i j
    apply continuous_matrix
    intro k l
    change Continuous fun a : Matrix ((X×X)×d) ((X×X)×d) B => a (i,k) (j,l)
    fun_prop
  exact continuous_domNorm.comp h

omit [α.PreservesStar] in
theorem baseCutSeminorm_complex (c : ℂ) (a : Matrix ((X×X)×d) ((X×X)×d) B) :
    (baseCutSeminorm (X := X) (d := d) (α := α)) (c•a) ≤ ‖c‖*
      (baseCutSeminorm (X := X) (d := d) (α := α)) a := by
  obtain ⟨w,rfl⟩ := (Matrix.compRingEquiv (X×X) d B).surjective a
  rw [show c•(Matrix.compRingEquiv _ _ _ w)=Matrix.compRingEquiv _ _ _ (c•w) from rfl,
    baseCutSeminorm_apply,baseCutSeminorm_apply]
  exact domNorm_smul_le c w

omit [α.PreservesStar] in
theorem baseCutSeminorm_real (c : ℝ) (a : Matrix ((X×X)×d) ((X×X)×d) B) :
    (baseCutSeminorm (X := X) (d := d) (α := α)) (c•a) ≤ ‖c‖*
      (baseCutSeminorm (X := X) (d := d) (α := α)) a := by
  rw [real_smul_eq_complex_smul]
  simpa using baseCutSeminorm_complex (α := α) (X := X) (d := d) (c:ℂ) a

end Novikov.Cut
