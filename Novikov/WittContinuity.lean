module

public import Novikov.WittHomotopy
public import Novikov.Correction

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

include hD in
omit [CompleteSpace R] [ContinuousStar R] in
theorem exists_stage_ge_finset (F : Finset I) : ∃ i, ∀ j ∈ F, S j ≤ S i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I, by simp⟩
  | insert i F hi ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hik, hjk⟩ := hD i j
    refine ⟨k, ?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hik
    · exact (hj l hl).trans hjk

include hD hDense in
omit [CompleteSpace R] [ContinuousStar R] in
theorem exists_stage_matrix_approx (p : Matrix ι ι R) (ε : ℝ) (hε : 0 < ε) :
    ∃ (i : I) (q : Matrix ι ι R), (∀ j k, q j k ∈ S i) ∧ ‖p - q‖ < ε := by
  classical
  let C : ℝ := Fintype.card ι * (Fintype.card ι : ℝ)
  let δ := ε / (C + 1)
  have hC : 0 ≤ C := by positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  have he (j k : ι) : ∃ a i, a ∈ S i ∧ ‖p j k - a‖ < δ := by
    obtain ⟨a, ha, hd⟩ := hDense.exists_dist_lt (p j k) hδ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact ⟨a, i, hi, by simpa only [dist_eq_norm] using hd⟩
  choose q ind hq hd using he
  let F : Finset I := Finset.univ.image (fun x : ι × ι => ind x.1 x.2)
  obtain ⟨i, hi⟩ := exists_stage_ge_finset S hD F
  let Q : Matrix ι ι R := Matrix.of q
  refine ⟨i, Q, fun j k => hi (ind j k) (Finset.mem_image.mpr ⟨(j,k), Finset.mem_univ _, rfl⟩) (hq j k), ?_⟩
  calc
    ‖p - Q‖ ≤ ∑ j, ∑ k, ‖(p - Q) j k‖ := Bost.Ell1.matrix_norm_le_sum _
    _ ≤ ∑ _j : ι, ∑ _k : ι, δ := by exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => (hd j k).le
    _ = C * δ := by simp [C, Finset.sum_const, nsmul_eq_mul]; ring
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

include hClosed in
omit [CompleteSpace R] [ContinuousStar R] [Nonempty I] in
theorem stage_matrix_closed (i : I) : IsClosed ((S i).toSubring.matrix (n := ι) : Set (Matrix ι ι R)) := by
  have h : ((S i).toSubring.matrix (n := ι) : Set (Matrix ι ι R)) =
      ⋂ j, ⋂ k, (fun M : Matrix ι ι R => M j k) ⁻¹' (S i : Set R) := by
    ext M
    change (∀ j k, M j k ∈ S i) ↔ M ∈ _
    simp
  rw [h]
  exact isClosed_iInter fun j => isClosed_iInter fun k => (hClosed i).preimage (continuous_apply_apply j k)

def hermitianSymmetrize (J a : Matrix ι ι R) : Matrix ι ι R := (1/2 : ℝ) • (a + J * aᴴ * J)

omit [CompleteSpace R] [ContinuousStar R] in
theorem hermitianSymmetrize_orthogonal (J a : Matrix ι ι R) (hJ : Jᴴ = J) (hJJ : J * J = 1) :
    (hermitianSymmetrize J a)ᴴ * J = J * hermitianSymmetrize J a := by
  simp only [hermitianSymmetrize, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose, hJ, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
  rw [Matrix.mul_assoc J (a * J) J, Matrix.mul_assoc a J J, hJJ, Matrix.mul_one]
  rw [← Matrix.mul_assoc J (J * aᴴ) J, ← Matrix.mul_assoc J J aᴴ, hJJ, Matrix.one_mul, add_comm]

omit [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] in
theorem hermitianSymmetrize_fixed (J p : Matrix ι ι R) (hJJ : J * J = 1) (hpJ : pᴴ * J = J * p) :
    hermitianSymmetrize J p = p := by
  rw [hermitianSymmetrize, Matrix.mul_assoc, hpJ, ← Matrix.mul_assoc, hJJ, Matrix.one_mul, ← two_smul ℝ p,
    smul_smul]
  norm_num

include hD hDense hClosed in
theorem exists_stage_projection_approx (p J : Matrix ι ι R) (hp : p * p = p)
    (hJ : Jᴴ = J) (hJJ : J * J = 1) (hpJ : pᴴ * J = J * p)
    (hJs : ∀ i j k, J j k ∈ S i) :
    ∃ (i : I) (q : Matrix ι ι R), (∀ j k, q j k ∈ S i) ∧
      q * q = q ∧ qᴴ * J = J * q ∧ ‖p - q‖ < 1 := by
  have hs : Continuous (hermitianSymmetrize J) := by unfold hermitianSymmetrize; fun_prop
  have hsp := hermitianSymmetrize_fixed J p hJJ hpJ
  let : @ContinuousStar (Matrix ι ι R) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix ι ι R) instTopologicalSpaceMatrix inferInstance)
  have hfix : ContinuousAt idemFix (hermitianSymmetrize J p) :=
    continuousAt_idemFix (by rw [hsp, hp, sub_self, norm_zero, mul_zero]; norm_num)
  have hnear : ∀ᶠ a in 𝓝 p, ‖p - idemFix (hermitianSymmetrize J a)‖ < 1 := by
    have h := hfix.comp (hs.continuousAt : ContinuousAt (hermitianSymmetrize J) p)
    change Tendsto (fun a => idemFix (hermitianSymmetrize J a)) (𝓝 p) (𝓝 (idemFix (hermitianSymmetrize J p))) at h
    rw [hsp, idemFix_of_idem hp] at h
    filter_upwards [Metric.tendsto_nhds.mp h 1 zero_lt_one] with a ha
    simpa only [dist_comm _ p, dist_eq_norm] using ha
  have herr : ∀ᶠ a in 𝓝 p, 4 * ‖hermitianSymmetrize J a - hermitianSymmetrize J a * hermitianSymmetrize J a‖ < 1 := by
    have h : Continuous (fun a => 4 * ‖hermitianSymmetrize J a - hermitianSymmetrize J a * hermitianSymmetrize J a‖) :=
      continuous_const.mul ((hs.sub (hs.mul hs)).norm)
    have hT := h.continuousAt (x := p)
    rw [ContinuousAt, hsp, hp, sub_self, norm_zero, mul_zero] at hT
    exact hT (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hnear.and herr)
  obtain ⟨i, a, hai, ha⟩ := exists_stage_matrix_approx S hD hDense p ε hε
  have ha' : a ∈ Metric.ball p ε := by simpa only [Metric.mem_ball, dist_comm _ p, dist_eq_norm] using ha
  obtain ⟨hn, he⟩ := hball ha'
  let b := hermitianSymmetrize J a
  let T : Subring (Matrix ι ι R) := (S i).toSubring.matrix
  have hJm : J ∈ T := hJs i
  have ham : a ∈ T := hai
  have hb : b ∈ T := by
    have hs : aᴴ ∈ T := fun j k => (S i).star_mem' (hai k j)
    have ht : a + J * aᴴ * J ∈ T := T.add_mem ham (T.mul_mem (T.mul_mem hJm hs) hJm)
    exact fun j k => (S i).smul_mem (ht j k) _
  have hq := idemFix_mem (stage_matrix_closed S hClosed i) hb
  exact ⟨i, idemFix b, hq, idemFix_mul_self he,
    star_idemFix_intertwine (hermitianSymmetrize_orthogonal J a hJ hJJ), hn⟩

def stageInclusion (i : I) : S i →⋆ₙ+* R := NonUnitalStarRingHom.ofClass (S i).subtype

include hD hDense hClosed in
theorem Witt.exists_stage_generator_lift (b : HermitianForm R) :
    ∃ (i : I) (x : Witt (S i)), Witt.map (stageInclusion S i) x = Witt.of b := by
  obtain ⟨p, hp, hpJ, ⟨hi⟩⟩ := b.data.exists_freeProjection
  let J : Matrix (Fin b.size ⊕ Fin b.size) (Fin b.size ⊕ Fin b.size) R := freeHyperbolicPairing
  have hJ : Jᴴ = J := freeHyperbolicPairing_star
  have hJJ : J * J = 1 := freeHyperbolicPairing_sq
  have hJs (i : I) (j k : Fin b.size ⊕ Fin b.size) : J j k ∈ S i := by
    dsimp [J, freeHyperbolicPairing]
    rcases j with j | j <;> rcases k with k | k <;> simp [Matrix.one_apply] <;> split_ifs <;> simp
  obtain ⟨i, q, hqmem, hq, hqJ, hn⟩ := exists_stage_projection_approx S hD hDense hClosed p J hp hJ hJJ hpJ hJs
  let f := stageInclusion S i
  let Q : Matrix (Fin b.size ⊕ Fin b.size) (Fin b.size ⊕ Fin b.size) (S i) := fun j k => ⟨q j k, hqmem j k⟩
  let JS : Matrix (Fin b.size ⊕ Fin b.size) (Fin b.size ⊕ Fin b.size) (S i) := freeHyperbolicPairing
  have hmapQ : Q.map f = q := rfl
  have hmapJ : JS.map f = J := map_freeHyperbolicPairing f rfl
  have hinj : Function.Injective (fun M : Matrix (Fin b.size ⊕ Fin b.size) (Fin b.size ⊕ Fin b.size) (S i) => M.map f) := by
    intro a b h
    apply Matrix.ext
    intro j k
    apply Subtype.ext
    exact congrArg (fun (M : Matrix _ _ R) => M j k) h
  have hQ : Q * Q = Q := hinj (by
    change (Q * Q).map f = Q.map f
    rw [Matrix.map_mul, hmapQ, hq])
  have hQJ : Qᴴ * JS = JS * Q := hinj (by
    change (Qᴴ * JS).map f = (JS * Q).map f
    simp only [Matrix.map_mul, HermitianFormData.map_conjTranspose, hmapQ, hmapJ, hqJ])
  let a := HermitianFormData.projectionForm Q JS hQ freeHyperbolicPairing_star freeHyperbolicPairing_sq hQJ
  refine ⟨i, Witt.ofData a, ?_⟩
  rw [Witt.map_ofData]
  have hmap : a.map f = HermitianFormData.projectionForm q J hq hJ hJJ hqJ := by
    apply HermitianFormData.ext' <;> simp only [a, HermitianFormData.map, HermitianFormData.projectionForm,
      Matrix.map_mul, hmapQ, hmapJ]
  rw [hmap, ← projectionForm_eq_of_close p q J hp hq hJ hJJ hpJ hqJ hn]
  rw [← Witt.ofData_fin b]
  exact (Witt.ofData_isometry _ _ hi).symm

def stageTransition {i j : I} (h : S i ≤ S j) : S i →⋆ₙ+* S j where
  toFun x := ⟨x.val, h x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

omit [CompleteSpace R] [ContinuousStar R] [Nonempty I] in
@[simp] theorem stageInclusion_comp {i j : I} (h : S i ≤ S j) :
    (stageInclusion S j).comp (stageTransition S h) = stageInclusion S i := by ext; rfl

include hD hDense hClosed in
theorem Witt.exists_stage_lift (x : Witt R) : ∃ (i : I) (y : Witt (S i)), Witt.map (stageInclusion S i) y = x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (HermitianForm.relations R) x
  let q := QuotientAddGroup.mk' (HermitianForm.relations R)
  change ∃ (i : I) (y : Witt (S i)), Witt.map (stageInclusion S i) y = q z
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨Classical.arbitrary I, 0, by simp only [map_zero]⟩
  | of a => exact Witt.exists_stage_generator_lift S hD hDense hClosed a
  | neg a ha =>
    obtain ⟨i, w, hw⟩ := ha
    exact ⟨i, -w, by rw [map_neg, map_neg, hw]⟩
  | add a b ha hb =>
    obtain ⟨i, u, hu⟩ := ha
    obtain ⟨j, v, hv⟩ := hb
    obtain ⟨k, hik, hjk⟩ := hD i j
    refine ⟨k, Witt.map (stageTransition S hik) u + Witt.map (stageTransition S hjk) v, ?_⟩
    rw [map_add, map_add, ← AddMonoidHom.comp_apply, ← Witt.map_comp, stageInclusion_comp, hu,
      ← AddMonoidHom.comp_apply, ← Witt.map_comp, stageInclusion_comp, hv]

open scoped TensorProduct in
include hD hDense hClosed in
theorem RationalWitt.exists_stage_lift (x : RationalWitt R) :
    ∃ (i : I) (y : RationalWitt (S i)), RationalWitt.map (stageInclusion S i) y = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    obtain ⟨i, b, hb⟩ := Witt.exists_stage_lift S hD hDense hClosed a
    exact ⟨i, r ⊗ₜ[ℤ] b, by rw [RationalWitt.map_tmul, hb]⟩
  | add a b ha hb =>
    obtain ⟨i, u, hu⟩ := ha
    obtain ⟨j, v, hv⟩ := hb
    obtain ⟨k, hik, hjk⟩ := hD i j
    refine ⟨k, RationalWitt.map (stageTransition S hik) u + RationalWitt.map (stageTransition S hjk) v, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← RationalWitt.map_comp, stageInclusion_comp, hu,
      ← LinearMap.comp_apply, ← RationalWitt.map_comp, stageInclusion_comp, hv]

include hD hDense hClosed in
theorem RationalWitt.exists_stage_kernel_lift {B : Type*} [Ring B] [StarRing B]
    (f : R →⋆ₙ+* B) (x : RationalWitt R) (hx : RationalWitt.map f x = 0) :
    ∃ (i : I) (y : RationalWitt (S i)), RationalWitt.map (f.comp (stageInclusion S i)) y = 0 ∧
      RationalWitt.map (stageInclusion S i) y = x := by
  obtain ⟨i,y,hy⟩ := RationalWitt.exists_stage_lift S hD hDense hClosed x
  exact ⟨i,y, by rw [RationalWitt.map_comp, LinearMap.comp_apply, hy, hx],hy⟩

end Novikov
