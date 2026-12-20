module

public import NovikovDefinitions.Cut
public import Novikov.Truncation
public import Novikov.WittHomotopy

@[expose] public section

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.Operator Topology

namespace Novikov

variable {X B : Type*} [Fintype X] [DecidableEq X] [NormedRing B] [CompleteSpace B]

local notation "D" => Matrix (X × X) (X × X) B

theorem continuousAt_hT_domNorm {y : D} (hy : 4 * domNorm y < 1) :
    ContinuousAt (hT (A := D)) y := by
  obtain ⟨r,hr1,hr2⟩ := exists_between (show domNorm y < 1 / 4 by linarith)
  have hr0 : 0 ≤ r := (domNorm_nonneg y).trans hr1.le
  have hc : ContinuousOn (hT (A := D)) {z : D | domNorm z < r} := by
    refine continuousOn_tsum (u := fun n => (Fintype.card (X × X) : ℝ) * (4 * r) ^ n)
      (fun n => by fun_prop) ((summable_geometric_of_lt_one (by positivity)
        (by linarith : 4 * r < 1)).mul_left _) ?_
    intro n z hz
    apply (opNorm_le_card_domNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases n with
    | zero => simp
    | succ n =>
      apply (domNorm_tc_term_succ_le z n).trans
      rw [pow_succ]
      have h := domNorm_nonneg z
      change domNorm z < r at hz
      gcongr
      linarith
  exact hc.continuousAt ((isOpen_lt continuous_domNorm continuous_const).mem_nhds hr1)

theorem continuousAt_idemFix_domNorm {a : D} (h : 4 * domNorm (a - a * a) < 1) :
    ContinuousAt (idemFix (A := D)) a := by
  have h1 : ContinuousAt (fun b : D => hT (b - b * b)) a :=
    ContinuousAt.comp (f := fun b : D => b - b * b) (continuousAt_hT_domNorm h) (by fun_prop)
  exact continuousAt_id.add (((continuousAt_id.add continuousAt_id).sub continuousAt_const).mul h1)

theorem continuous_idemFix_domNorm {Z : Type*} [TopologicalSpace Z] {f : Z → D}
    (hf : Continuous f) (h : ∀ z, 4 * domNorm (f z - f z * f z) < 1) :
    Continuous fun z => idemFix (f z) :=
  continuous_iff_continuousAt.2 fun z => (continuousAt_idemFix_domNorm (h z)).comp hf.continuousAt

section Matrix

variable {ι d R : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  [NormedRing R] [StarRing R]

local notation "M" => Matrix ι ι (Matrix d d R)

omit [DecidableEq ι] [DecidableEq d] in
theorem compRingEquiv_star (a : M) :
    Matrix.compRingEquiv ι d R (star a) = (Matrix.compRingEquiv ι d R a)ᴴ := rfl

omit [DecidableEq ι] [DecidableEq d] [StarRing R] in
theorem continuous_compRingEquiv :
    Continuous (Matrix.compRingEquiv ι d R) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun a : M => a i.1 j.1 i.2 j.2)
  fun_prop

variable [CompleteSpace R] [NormedAlgebra ℝ R] [StarModule ℝ R] [ContinuousStar R]

theorem blockClass_constant {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (a : Z → M) (ha : Continuous a) (J : M) (hp : ∀ z, a z * a z = a z)
    (hJ : star J = J) (hJJ : J * J = 1) (ho : ∀ z, star (a z) * J = J * a z)
    (x y : Z) :
    blockClass (a x) J (hp x) hJ hJJ (ho x) = blockClass (a y) J (hp y) hJ hJJ (ho y) := by
  let f := Matrix.compRingEquiv ι d R
  exact projectionForm_class_constant (fun z => f (a z)) (continuous_compRingEquiv.comp ha) (f J)
    (fun z => by rw [← map_mul, hp z]) (congrArg f hJ) (by rw [← map_mul, hJJ, map_one])
    (fun z => (map_mul f _ _).symm.trans ((congrArg f (ho z)).trans (map_mul f _ _))) x y

local notation "P" => Matrix (X × X) (X × X) (Matrix d d R)

omit [CompleteSpace R] [NormedAlgebra ℝ R] [StarModule ℝ R] in
theorem block_idemFix_adjoint {a J : P} (ha : star a * J = J * a) :
    star (idemFix a) * J = J * idemFix a := by
  let _ : @ContinuousStar P (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar P (instTopologicalSpaceMatrix) inferInstance)
  exact star_idemFix_intertwine ha

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
theorem correctedClass_eq_blockClass (a J : P) (hd : 4 * domNorm (a - a * a) < 1)
    (hJ : star J = J) (hJJ : J * J = 1) (ho : star a * J = J * a) :
    correctedClass a J hd hJ hJJ ho =
      blockClass (idemFix a) J (idemFix_mul_self_of_domNorm hd) hJ hJJ (block_idemFix_adjoint ho) := by
  unfold correctedClass
  rw [dite_eq_left ⟨idemFix_mul_self_of_domNorm hd,block_idemFix_adjoint ho⟩]

theorem correctedClass_constant {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (a : Z → P) (ha : Continuous a) (J : P) (hd : ∀ z, 4 * domNorm (a z - a z * a z) < 1)
    (hJ : star J = J) (hJJ : J * J = 1) (ho : ∀ z, star (a z) * J = J * a z)
    (x y : Z) :
    correctedClass (a x) J (hd x) hJ hJJ (ho x) =
      correctedClass (a y) J (hd y) hJ hJJ (ho y) := by
  rw [correctedClass_eq_blockClass,correctedClass_eq_blockClass]
  exact blockClass_constant (fun z => idemFix (a z)) (continuous_idemFix_domNorm ha hd) J
    (fun z => idemFix_mul_self_of_domNorm (hd z)) hJ hJJ
    (fun z => block_idemFix_adjoint (ho z)) x y

end Matrix

end Novikov
