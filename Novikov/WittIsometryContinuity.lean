module

public import Novikov.WittContinuity
public import Novikov.WittPolar

@[expose] public section

noncomputable section

open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology

namespace Novikov

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {I ι : Type*} [Nonempty I] [Fintype ι] [DecidableEq ι]
  (S : I → StarSubalgebra ℝ R) (hD : Directed (· ≤ ·) S)
  (hDense : Dense (⋃ i, (S i : Set R))) (hClosed : ∀ i, IsClosed (S i : Set R))

def matrixStage (i : I) : StarSubalgebra ℝ (Matrix ι ι R) where
  __ := ((S i).toSubring.matrix (n := ι)).toSubsemiring
  algebraMap_mem' r := by
    intro j k
    change (algebraMap ℝ (Matrix ι ι R) r) j k ∈ S i
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_apply, Matrix.one_apply]
    split_ifs with h
    · exact (S i).smul_mem (one_mem (S i)) r
    · simp
  star_mem' h j k := (S i).star_mem' (h k j)

include hD hDense hClosed in
theorem exists_stage_projection_isometry_close (i : I) (p q J w : Matrix ι ι R)
    (hpm : ∀ j k, p j k ∈ S i) (hqm : ∀ j k, q j k ∈ S i) (hJm : ∀ j k, J j k ∈ S i)
    (hp : p * p = p) (hq : q * q = q) (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (hpJ : pᴴ * J = J * p) (hqJ : qᴴ * J = J * q) (hw : q * w * p = w)
    (hwp : relativeAdjoint J w * w = p) (hwq : w * relativeAdjoint J w = q)
    (ε : ℝ) (hε : 0<ε) :
    ∃ (j : I) (u v : Matrix ι ι R), S i ≤ S j ∧ (∀ a b, u a b ∈ S j) ∧ (∀ a b, v a b ∈ S j) ∧
      q * u * p = u ∧ p * v * q = v ∧ v * u = p ∧ u * v = q ∧ uᴴ * J = J * v ∧ ‖u-w‖<ε := by
  let : @ContinuousStar (Matrix ι ι R) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix ι ι R) instTopologicalSpaceMatrix inferInstance)
  let c := fun a : Matrix ι ι R => q * a * p
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hcw : c w = w := hw
  have hadj : Continuous (relativeAdjoint J) := by unfold relativeAdjoint; fun_prop
  have hcp : Continuous fun a => ‖p - relativeAdjoint J (c a) * c a‖ :=
    (continuous_const.sub ((hadj.comp hc).mul hc)).norm
  have hcq : Continuous fun a => ‖q - c a * relativeAdjoint J (c a)‖ :=
    (continuous_const.sub (hc.mul (hadj.comp hc))).norm
  have he₁ : ∀ᶠ a in 𝓝 w, ‖p - relativeAdjoint J (c a) * c a‖ < 1 := by
    have ht := hcp.continuousAt (x := w)
    rw [ContinuousAt, hcw, hwp, sub_self, norm_zero] at ht
    exact ht (Iio_mem_nhds zero_lt_one)
  have he₂ : ∀ᶠ a in 𝓝 w, ‖q - c a * relativeAdjoint J (c a)‖ < 1 := by
    have ht := hcq.continuousAt (x := w)
    rw [ContinuousAt, hcw, hwq, sub_self, norm_zero] at ht
    exact ht (Iio_mem_nhds zero_lt_one)
  have hcT : Tendsto c (𝓝 w) (𝓝 w) := by
    have h := hc.continuousAt (x:=w).tendsto
    rwa [hcw] at h
  have hclose : ∀ᶠ a in 𝓝 w, ‖polarCornerForward J p (c a)-w‖<ε := by
    have h := Metric.tendsto_nhds.mp ((polarCornerForward_tendsto hwp).comp hcT) ε hε
    simpa only [Function.comp_apply,dist_eq_norm] using h
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_nhds_iff.mp ((he₁.and he₂).and hclose)
  obtain ⟨l, a, ham, ha⟩ := exists_stage_matrix_approx S hD hDense w δ hδ
  obtain ⟨j, hij, hlj⟩ := hD i l
  let T : StarSubalgebra ℝ (Matrix ι ι R) := matrixStage S j
  have hT : IsClosed (T : Set (Matrix ι ι R)) := stage_matrix_closed S hClosed j
  let : @CompleteSpace T (@PseudoMetricSpace.toUniformSpace _
      (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ inferInstance))) :=
    hT.isComplete.completeSpace_coe
  let : @ContinuousStar T (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ inferInstance)))) inferInstance :=
    ⟨(continuous_star.comp continuous_subtype_val).subtype_mk fun x : T => T.star_mem' x.property⟩
  let P : T := ⟨p, fun j k => hij (hpm j k)⟩
  let Q : T := ⟨q, fun j k => hij (hqm j k)⟩
  let J' : T := ⟨J, fun j k => hij (hJm j k)⟩
  let A : T := ⟨a, fun j k => hlj (ham j k)⟩
  let W := Q*A*P
  have hwc : Q*W*P=W := by
    have hP : P*P=P := Subtype.ext hp
    have hQ : Q*Q=Q := Subtype.ext hq
    dsimp [W]
    rw [← mul_assoc, ← mul_assoc Q Q A, hQ, mul_assoc (Q*A) P P, hP]
  have ha' : a ∈ Metric.ball w δ := by simpa only [Metric.mem_ball, dist_comm _ w, dist_eq_norm] using ha
  obtain ⟨⟨ha₁,ha₂⟩,hcloseA⟩ := ht ha'
  have hnp : ‖P-relativeAdjoint J' W * W‖ < 1 := ha₁
  have hnq : ‖Q-W * relativeAdjoint J' W‖ < 1 := ha₂
  let u := polarCornerForward J' P W
  let v := polarCornerBackward J' P W
  obtain ⟨hu,hv,hvu,huv,huJ⟩ := polar_corner_isometry_explicit J' P Q W (Subtype.ext hJ)
    (Subtype.ext hJJ) (Subtype.ext hp) (Subtype.ext hq) (Subtype.ext hpJ) (Subtype.ext hqJ) hwc hnp hnq
  have huval : u.val=polarCornerForward J p (c a) :=
    polarCornerForward_subtype T J' P W hnp
  exact ⟨j,u.val,v.val,hij,u.property,v.property,congrArg Subtype.val hu,congrArg Subtype.val hv,
    congrArg Subtype.val hvu,congrArg Subtype.val huv,congrArg Subtype.val huJ,by rw [huval]; exact hcloseA⟩

include hD hDense hClosed in
theorem exists_stage_projection_isometry (i : I) (p q J w : Matrix ι ι R)
    (hpm : ∀ j k, p j k ∈ S i) (hqm : ∀ j k, q j k ∈ S i) (hJm : ∀ j k, J j k ∈ S i)
    (hp : p * p = p) (hq : q * q = q) (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (hpJ : pᴴ * J = J * p) (hqJ : qᴴ * J = J * q) (hw : q * w * p = w)
    (hwp : relativeAdjoint J w * w = p) (hwq : w * relativeAdjoint J w = q) :
    ∃ (j : I) (u v : Matrix ι ι R), S i ≤ S j ∧ (∀ a b, u a b ∈ S j) ∧ (∀ a b, v a b ∈ S j) ∧
      q * u * p = u ∧ p * v * q = v ∧ v * u = p ∧ u * v = q ∧ uᴴ * J = J * v := by
  obtain ⟨j,u,v,hij,huMem,hvMem,hu,hv,hvu,huv,huJ,_⟩ := exists_stage_projection_isometry_close S hD hDense hClosed i
    p q J w hpm hqm hJm hp hq hJ hJJ hpJ hqJ hw hwp hwq 1 zero_lt_one
  exact ⟨j,u,v,hij,huMem,hvMem,hu,hv,hvu,huv,huJ⟩

end Novikov
