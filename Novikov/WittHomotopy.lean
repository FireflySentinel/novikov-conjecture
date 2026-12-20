module

public import NovikovDefinitions.SamplePairing
public import Novikov.BanachInverseSqrt
public import Novikov.WittProjection
public import Novikov.Ell1

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Novikov

open Bost.KK.RealCStar

section Banach

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    [StarRing D] [StarModule ℝ D] [ContinuousStar D]

omit [CompleteSpace D] [ContinuousStar D] in
theorem star_sqrtSeq_intertwines {x J : D} (hx : star x * J = J * x) :
    ∀ n, star (sqrtSeq x n) * J = J * sqrtSeq x n
  | 0 => by simp [sqrtSeq]
  | n + 1 => by
      simp only [sqrtSeq, star_smul, star_trivial, star_add, star_mul,
        smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
      rw [hx, mul_assoc (star (sqrtSeq x n)), star_sqrtSeq_intertwines hx n,
        ← mul_assoc (star (sqrtSeq x n)), star_sqrtSeq_intertwines hx n, mul_assoc]

theorem star_sqrtLim_intertwines {x J : D} (hn : ‖x‖ ≤ 1) (hx : star x * J = J * x) :
    star (sqrtLim x) * J = J * sqrtLim x :=
  (isClosed_eq (f := fun y : D => star y * J) (g := fun y : D => J * y) (by fun_prop)
    (by fun_prop)).mem_of_tendsto (tendsto_sqrtSeq hn)
    (Eventually.of_forall (star_sqrtSeq_intertwines hx))

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] [ContinuousStar D] in
theorem star_inverse_intertwines {x J : D} (hu : IsUnit x) (hx : star x * J = J * x) :
    star (Ring.inverse x) * J = J * Ring.inverse x := by
  rw [← Ring.inverse_star]
  calc
    Ring.inverse (star x) * J = Ring.inverse (star x) * (J * x * Ring.inverse x) := by
      rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    _ = Ring.inverse (star x) * (star x * J * Ring.inverse x) := by rw [hx]
    _ = J * Ring.inverse x := by rw [← mul_assoc (Ring.inverse (star x)), ← mul_assoc, Ring.inverse_mul_cancel _ hu.star, one_mul]

theorem star_inverseSqrt_intertwines {x J : D} (hn : ‖x‖ < 1) (hx : star x * J = J * x) :
    star (inverseSqrtOneSub x) * J = J * inverseSqrtOneSub x := by
  have hS : star (1 - sqrtLim x) * J = J * (1 - sqrtLim x) := by
    simp only [star_sub, sub_mul, one_mul, mul_sub, mul_one, star_one,
      star_sqrtLim_intertwines hn.le hx]
  have hU : star (Ring.inverse (1 - x)) * J = J * Ring.inverse (1 - x) :=
    star_inverse_intertwines (isUnit_one_sub_of_norm_lt_one hn) (by simp [sub_mul, mul_sub, hx])
  unfold inverseSqrtOneSub
  rw [star_mul, mul_assoc, hS, ← mul_assoc, hU, mul_assoc]
  have hc : Commute (1 - sqrtLim x) (Ring.inverse (1 - x)) := by
    apply commute_inverse_of_unit _ (isUnit_one_sub_of_norm_lt_one hn)
    rw [← one_sub_sqrtLim_mul_self hn.le]
    exact (Commute.refl _).mul_right (Commute.refl _)
  rw [hc.eq]

theorem close_projection_unitary {p q J : D} (hp : p * p = p) (hq : q * q = q)
    (hpJ : star p * J = J * p) (hqJ : star q * J = J * q)
    (hn : ‖p - q‖ < 1) :
    ∃ u v : D, u * v = 1 ∧ v * u = 1 ∧ u * p = q * u ∧ star u * J * u = J := by
  let w := q * p + (1 - q) * (1 - p)
  let z := p * q + (1 - p) * (1 - q)
  let d := (p - q) * (p - q)
  have hd : ‖d‖ < 1 := by
    apply (norm_mul_le _ _).trans_lt
    nlinarith [norm_nonneg (p - q)]
  have hpl (a : D) : p * (p * a) = p * a := by rw [← mul_assoc, hp]
  have hql (a : D) : q * (q * a) = q * a := by rw [← mul_assoc, hq]
  have hdp : Commute p d := by
    change p * ((p - q) * (p - q)) = (p - q) * (p - q) * p
    noncomm_ring; simp only [hpl, hql, hp, hq]; abel
  have hdq : Commute q d := by
    change q * ((p - q) * (p - q)) = (p - q) * (p - q) * q
    noncomm_ring; simp only [hpl, hql, hp, hq]; abel
  have hwz : w * z = 1 - d := by
    dsimp [w, z, d]
    noncomm_ring; simp only [hpl, hp, hq]; abel
  have hzw : z * w = 1 - d := by
    dsimp [w, z, d]
    noncomm_ring; simp only [hql, hp, hq]; abel
  have hwd : Commute w d :=
    ((hdq.mul_left hdp).add_left (((Commute.one_left d).sub_left hdq).mul_left
      ((Commute.one_left d).sub_left hdp)))
  have hzd : Commute z d :=
    ((hdp.mul_left hdq).add_left (((Commute.one_left d).sub_left hdp).mul_left
      ((Commute.one_left d).sub_left hdq)))
  have hwp : w * p = q * w := by
    dsimp [w]
    noncomm_ring; simp only [hql, hp, hq]; abel
  have hdJ : star d * J = J * d := by
    have he : star (p - q) * J = J * (p - q) := by simp [star_sub, sub_mul, mul_sub, hpJ, hqJ]
    dsimp [d]
    rw [star_mul, mul_assoc, he, ← mul_assoc, he, mul_assoc]
  have hwJ : star w * J = J * z := by
    dsimp [w, z]
    simp only [star_add, star_mul, star_sub, star_one, add_mul, mul_add]
    rw [mul_assoc, hqJ, ← mul_assoc, hpJ, mul_assoc]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    simp only [mul_assoc, hqJ]
    simp only [← mul_assoc (star p) J, hpJ, mul_assoc]
  let t := inverseSqrtOneSub d
  have htp : Commute p t := commute_inverseSqrtOneSub hd hdp
  have htw : Commute w t := commute_inverseSqrtOneSub hd hwd
  have htz : Commute z t := commute_inverseSqrtOneSub hd hzd
  have htJ : star t * J = J * t := star_inverseSqrt_intertwines hd hdJ
  have htt : t * t * (1 - d) = 1 := inverseSqrtOneSub_mul_self d hd
  refine ⟨w * t, z * t, ?_, ?_, ?_, ?_⟩
  · calc
      w * t * (z * t) = t * w * (t * z) := by rw [htw.eq, htz.eq]
      _ = t * (w * t) * z := by noncomm_ring
      _ = t * (t * w) * z := by rw [htw.eq]
      _ = t * t * (w * z) := by noncomm_ring
      _ = 1 := by rw [hwz, htt]
  · calc
      z * t * (w * t) = t * z * (t * w) := by rw [htz.eq, htw.eq]
      _ = t * (z * t) * w := by noncomm_ring
      _ = t * (t * z) * w := by rw [htz.eq]
      _ = t * t * (z * w) := by noncomm_ring
      _ = 1 := by rw [hzw, htt]
  · rw [mul_assoc, htp.symm.eq, ← mul_assoc, hwp, mul_assoc]
  · calc
      star (w * t) * J * (w * t) = star t * (star w * J) * (w * t) := by rw [star_mul, mul_assoc (star t) (star w) J]
      _ = star t * (J * z) * (w * t) := by rw [hwJ]
      _ = (star t * J) * z * (w * t) := by rw [mul_assoc (star t) J z]
      _ = J * t * z * (w * t) := by rw [htJ]
      _ = J * t * z * (t * w) := by rw [htw.eq]
      _ = J * t * (z * t) * w := by noncomm_ring
      _ = J * t * (t * z) * w := by rw [htz.eq]
      _ = J * (t * t * (z * w)) := by noncomm_ring
      _ = J := by rw [hzw, htt, mul_one]

end Banach

section FreeHyperbolicAmbient

open Matrix
open scoped Matrix

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Algebra ℝ R] [StarModule ℝ R] [Fintype ι] in
@[simp] theorem freeHyperbolicPairing_star :
    (freeHyperbolicPairing (ι := ι) (R := R))ᴴ = freeHyperbolicPairing := by
  simp [freeHyperbolicPairing, Matrix.fromBlocks_conjTranspose]

omit [StarRing R] [Algebra ℝ R] [StarModule ℝ R] in
@[simp] theorem freeHyperbolicPairing_sq :
    (freeHyperbolicPairing (ι := ι) (R := R)) * freeHyperbolicPairing = 1 := by
  simp [freeHyperbolicPairing, fromBlocks_multiply]

theorem HermitianFormData.exists_freeProjection (a : HermitianFormData R ι) :
    ∃ (p : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (hp : p * p = p)
      (horth : pᴴ * freeHyperbolicPairing = freeHyperbolicPairing * p),
      Nonempty (a.Isometry (projectionForm p freeHyperbolicPairing hp freeHyperbolicPairing_star
        freeHyperbolicPairing_sq horth)) := by
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) R := freeHyperbolicPairing
  let f := fromRows a.projection ((1/2 : ℝ) • a.gram)
  let v := a.inverse * fᴴ * J
  have hfp : f * a.projection = f := by
    simp [f, fromRows_mul, a.projection_sq, a.gram_projection]
  have hpv : a.projection * v = v := by
    dsimp [v]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a.projection_inverse]
  have hfJ : fᴴ * J * f = a.gram := by
    have hJf : J * f = fromRows ((1/2 : ℝ) • a.gram) a.projection := by
      simp [f, J, freeHyperbolicPairing, fromBlocks_mul_fromRows]
    rw [Matrix.mul_assoc, hJf]
    dsimp [f]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      a.gram_selfAdjoint, a.projection_star_gram, a.gram_projection, ← add_smul]
    norm_num
  have hvf : v * f = a.projection := by
    dsimp [v]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc fᴴ J f, hfJ, a.inverse_gram]
  let p := f * v
  have hp : p * p = p := by
    dsimp [p]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc v f v, hvf, hpv]
  have hpJ : pᴴ * J = J * p := by
    have hvJ : vᴴ = J * f * a.inverse := by
      dsimp [v]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, a.inverse_selfAdjoint,
        show Jᴴ = J from freeHyperbolicPairing_star, ← Matrix.mul_assoc]
    dsimp [p]
    rw [conjTranspose_mul, hvJ]
    dsimp [v]
    simp only [Matrix.mul_assoc]
  refine ⟨p, hp, hpJ, ⟨⟨f, v, ?_, ?_, hvf, rfl, ?_⟩⟩⟩
  ·
    change p * f * a.projection = f
    dsimp [p]
    rw [Matrix.mul_assoc f v f, hvf, hfp, hfp]
  ·
    change a.projection * v * p = v
    dsimp [p]
    rw [hpv, ← Matrix.mul_assoc, hvf, hpv]
  ·
    change fᴴ * (J * p) * f = a.gram
    have hpf : p * f = f := by dsimp [p]; rw [Matrix.mul_assoc, hvf, hfp]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hpf, ← Matrix.mul_assoc, hfJ]

end FreeHyperbolicAmbient

section MatrixBanach

open Matrix
open scoped Matrix Matrix.Norms.Operator

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem projectionForm_eq_of_close (p q J : Matrix ι ι R) (hp : p * p = p) (hq : q * q = q)
    (hJ : Jᴴ = J) (hJJ : J * J = 1) (hpJ : pᴴ * J = J * p) (hqJ : qᴴ * J = J * q)
    (hn : ‖p-q‖ < 1) :
    Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) =
      Witt.ofData (HermitianFormData.projectionForm q J hq hJ hJJ hqJ) := by
  let : @ContinuousStar (Matrix ι ι R) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix ι ι R) (instTopologicalSpaceMatrix) inferInstance)
  obtain ⟨u, v, huv, hvu, hu, huJ⟩ := close_projection_unitary hp hq hpJ hqJ hn
  change uᴴ * J * u = J at huJ
  have hv : v = J * uᴴ * J := by
    calc
      v = J * J * v := by rw [hJJ, one_mul]
      _ = J * (uᴴ * J * u) * v := by rw [huJ]
      _ = J * uᴴ * J * (u * v) := by simp only [mul_assoc]
      _ = J * uᴴ * J := by rw [huv, Matrix.mul_one]
  have hpstar : J * pᴴ = p * J := by
    calc
      J * pᴴ = J * pᴴ * (J * J) := by rw [hJJ, Matrix.mul_one]
      _ = J * (pᴴ * J) * J := by simp only [mul_assoc]
      _ = J * (J * p) * J := by rw [hpJ]
      _ = p * J := by rw [← mul_assoc J J p, hJJ, Matrix.one_mul]
  apply Witt.ofData_isometry
  refine HermitianFormData.projectionIsometry p J q J hp hJ hJJ hpJ hq hJ hJJ hqJ
    (u * p) (p * v) ?_ ?_ ?_ ?_ ?_
  · rw [mul_assoc, hp]
  · rw [← mul_assoc, hp]
  · calc
      p * v * (u * p) = p * (v * u) * p := by simp only [mul_assoc]
      _ = p := by rw [hvu, Matrix.mul_one, hp]
  · calc
      u * p * (p * v) = (u * p) * v := by rw [mul_assoc, ← mul_assoc p p v, hp, ← mul_assoc]
      _ = q := by rw [hu, mul_assoc, huv, Matrix.mul_one]
  · rw [hv, conjTranspose_mul]
    calc
      p * (J * uᴴ * J) = (p * J) * uᴴ * J := by simp only [mul_assoc]
      _ = J * (pᴴ * uᴴ) * J := by rw [← hpstar, mul_assoc J pᴴ uᴴ]

theorem projectionForm_class_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p : X → Matrix ι ι R) (hpcont : Continuous p) (J : Matrix ι ι R)
    (hp : ∀ x, p x * p x = p x) (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (hpJ : ∀ x, (p x)ᴴ * J = J * p x) (x y : X) :
    Witt.ofData (HermitianFormData.projectionForm (p x) J (hp x) hJ hJJ (hpJ x)) =
      Witt.ofData (HermitianFormData.projectionForm (p y) J (hp y) hJ hJJ (hpJ y)) := by
  let f := fun x => Witt.ofData (HermitianFormData.projectionForm (p x) J (hp x) hJ hJJ (hpJ x))
  have hl : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    have hnear : ∀ᶠ z in 𝓝 x, dist (p z) (p x) < 1 :=
      Metric.tendsto_nhds.mp (hpcont.continuousAt : ContinuousAt p x) 1 zero_lt_one
    filter_upwards [hnear] with z hz
    exact projectionForm_eq_of_close (p z) (p x) J (hp z) (hp x) hJ hJJ (hpJ z) (hpJ x)
      (by simpa only [dist_eq_norm] using hz)
  exact hl.apply_eq_of_preconnectedSpace x y

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] [Fintype ι] in
theorem map_freeHyperbolicPairing {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]
    (f : B →⋆ₙ+* R) (hf : f 1 = 1) :
    (freeHyperbolicPairing (ι := ι) (R := B)).map f = freeHyperbolicPairing := by
  simp [freeHyperbolicPairing, fromBlocks_map, Matrix.map_zero, Matrix.map_one, hf]

theorem Witt.map_eq_of_homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]
    (f : X → B →⋆ₙ+* R) (h1 : ∀ x, f x 1 = 1)
    (hc : ∀ b, Continuous fun x => f x b) (x y : X) : Witt.map (f x) = Witt.map (f y) := by
  apply Witt.hom_ext
  intro b
  obtain ⟨p, hp, hpJ, ⟨hi⟩⟩ := b.data.exists_freeProjection
  let q := fun z => p.map (f z)
  have hq (z : X) : q z * q z = q z := by
    simpa only [q, Matrix.map_mul] using congrArg (fun M => M.map (f z)) hp
  have hqJ (z : X) : (q z)ᴴ * freeHyperbolicPairing = freeHyperbolicPairing * q z := by
    simpa only [q, Matrix.map_mul, HermitianFormData.map_conjTranspose, map_freeHyperbolicPairing (f z) (h1 z)] using
      congrArg (fun M => M.map (f z)) hpJ
  have hmap (z : X) :
      (HermitianFormData.projectionForm p freeHyperbolicPairing hp freeHyperbolicPairing_star
        freeHyperbolicPairing_sq hpJ).map (f z) =
      HermitianFormData.projectionForm (q z) freeHyperbolicPairing (hq z) freeHyperbolicPairing_star
        freeHyperbolicPairing_sq (hqJ z) := by
    apply HermitianFormData.ext' <;> simp only [HermitianFormData.map, HermitianFormData.projectionForm,
      Matrix.map_mul, map_freeHyperbolicPairing (f z) (h1 z), q]
  have hclass (z : X) : Witt.of (b.map (f z)) =
      Witt.ofData (HermitianFormData.projectionForm (q z) freeHyperbolicPairing (hq z)
        freeHyperbolicPairing_star freeHyperbolicPairing_sq (hqJ z)) := by
    rw [← Witt.ofData_fin (b.map (f z))]
    change Witt.ofData (b.data.map (f z)) = _
    rw [← hmap]
    exact Witt.ofData_isometry _ _ (hi.map (f z))
  simp only [Witt.map_of, hclass]
  exact projectionForm_class_constant q (continuous_matrix fun i j => hc (p i j)) _ hq
    freeHyperbolicPairing_star freeHyperbolicPairing_sq hqJ x y

end MatrixBanach

end Novikov
