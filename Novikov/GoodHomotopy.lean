module

public import Novikov.GoodSimplex
public import Novikov.SectionTransversality
public import Novikov.ProjectionSmoothing
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

noncomputable section

open Set Function Filter Module Matrix MeasureTheory OAI.Topology.SingularHomology
open scoped ContDiff Topology

namespace Novikov

section Section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem isSelfAdjoint_inverseRoot {X : V →L[ℝ] V} (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (inverseRoot (V →L[ℝ] V) X) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  rw [IsSelfAdjoint, inverseRoot_eq_tsum, tsum_star]
  refine tsum_congr fun n => ?_
  rw [star_smul, star_pow, hX.star_eq, star_trivial]

theorem isSelfAdjoint_idempotize {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (idempotize A) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hB : IsSelfAdjoint ((2 : ℝ) • A - 1) :=
    ((IsSelfAdjoint.all (2 : ℝ)).smul hA).sub (IsSelfAdjoint.one _)
  have hX : IsSelfAdjoint (reflectionDefect A) := by
    refine IsSelfAdjoint.sub ?_ (IsSelfAdjoint.one _)
    exact (IsSelfAdjoint.commute_iff hB hB).mp (Commute.refl _)
  have hBX : Commute ((2 : ℝ) • A - 1) (reflectionDefect A) := by
    unfold reflectionDefect
    exact ((Commute.refl _).mul_right (Commute.refl _)).sub_right (Commute.one_right _)
  have h := (IsSelfAdjoint.commute_iff hB (isSelfAdjoint_inverseRoot hX)).mp
    (commute_inverseRoot hBX)
  exact (IsSelfAdjoint.all (1 / 2 : ℝ)).smul ((IsSelfAdjoint.one _).add h)

theorem exists_transverse_section (U : Set E) (hU : IsOpen U) (P : E → V →L[ℝ] V) (v : E → V)
    (hP : ContinuousOn P U) (hv : ContinuousOn v U) (hPP : ∀ x ∈ U, P x * P x = P x)
    (hPs : ∀ x ∈ U, IsSelfAdjoint (P x)) (hPn : ∀ x ∈ U, ‖P x‖ ≤ 1)
    (hPv : ∀ x ∈ U, P x (v x) = v x) (hvn : ∀ x ∈ U, ‖v x‖ ≤ 1)
    (C₁ C₂ W : Set E) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hW : IsOpen W)
    (hC : C₁ ⊆ interior C₂) (hCW : C₂ ⊆ W)
    (hPW : ContDiffOn ℝ ∞ P (W ∩ U)) (hvW : ContDiffOn ℝ ∞ v (W ∩ U))
    (hreg : ∀ x ∈ C₁ ∩ U, P x (v x) = 0 → ∀ y, P x y = y →
      ∃ h, fderiv ℝ (fun z => P z (v z)) x h = y) {η : ℝ} (hη : 0 < η) :
    ∃ (Q : E → V →L[ℝ] V) (w : E → V), ContDiffOn ℝ ∞ Q U ∧ ContDiffOn ℝ ∞ w U ∧
      (∀ x ∈ U, Q x * Q x = Q x) ∧ (∀ x ∈ U, IsSelfAdjoint (Q x)) ∧
      (∀ x ∈ U, ‖Q x - P x‖ < η) ∧ (∀ x ∈ U, ‖w x - v x‖ < η) ∧
      EqOn Q P (C₂ ∩ U) ∧ EqOn w v (C₁ ∩ U) ∧
      ∀ x ∈ U, Q x (w x) = 0 → ∀ y, Q x y = y →
        ∃ h, fderiv ℝ (fun z => Q z (w z)) x h = y := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨δ, hδ, hmargin⟩ := exists_idempotize_margin (𝔸 := V →L[ℝ] V) hη
  obtain ⟨P₁, v₁, hP₁, hv₁, -, -, hPc, hvc, -, hPe, hve⟩ :=
    exists_smooth_projectionSection U hU P v hP hv hPP hPn hPv hvn C₂ W hC₂ hW hCW hPW hvW
      (ε := min δ (min (η / 2) 1)) (lt_min hδ (lt_min (half_pos hη) one_pos))
      ((min_le_right _ _).trans (min_le_right _ _))
  let A : E → V →L[ℝ] V := fun x => (1 / 2 : ℝ) • (P₁ x + star (P₁ x))
  have hA (x : E) : IsSelfAdjoint (A x) :=
    (IsSelfAdjoint.all (1 / 2 : ℝ)).smul (IsSelfAdjoint.add_star_self _)
  have hAP (x) (hx : x ∈ U) : ‖A x - P x‖ < δ := by
    have h₁ : ‖P₁ x - P x‖ < δ := (hPc x hx).trans_le (min_le_left _ _)
    have h₂ : ‖star (P₁ x) - P x‖ < δ := by
      rw [← (hPs x hx).star_eq, ← star_sub, norm_star]
      exact h₁
    have h₃ : A x - P x = (1 / 2 : ℝ) • ((P₁ x - P x) + (star (P₁ x) - P x)) := by
      change (1 / 2 : ℝ) • (P₁ x + star (P₁ x)) - P x = _
      module
    rw [h₃, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h₄ := norm_add_le (P₁ x - P x) (star (P₁ x) - P x)
    linarith
  have hm (x) (hx : x ∈ U) := hmargin (P x) (A x) (hPP x hx) (hPn x hx) (hAP x hx)
  let Q : E → V →L[ℝ] V := fun x => idempotize (A x)
  have hsA : ContDiffOn ℝ ∞ (fun x => star (P₁ x)) U := by
    let L : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
      { toFun := star
        map_add' := star_add
        map_smul' := fun c X => by rw [star_smul, star_trivial, RingHom.id_apply] }
    exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hP₁
  have hQ : ContDiffOn ℝ ∞ Q U :=
    contDiffOn_idempotize.comp ((hP₁.add hsA).const_smul _) fun x hx => (hm x hx).1
  have hQQ (x) (hx : x ∈ U) : Q x * Q x = Q x := idempotize_mul_self (hm x hx).1
  have hQP (x) (hx : x ∈ U) : ‖Q x - P x‖ < η := (hm x hx).2
  have hQeq : EqOn Q P (C₂ ∩ U) := fun x hx => by
    have h : A x = P x := by
      change (1 / 2 : ℝ) • (P₁ x + star (P₁ x)) = P x
      rw [hPe hx, (hPs x hx.2).star_eq]
      module
    change idempotize (A x) = P x
    rw [h]
    exact idempotize_of_idem (hPP x hx.2)
  obtain ⟨ρ, hρs, hρc, hρr⟩ := hC₁.isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hρ0 (x : E) : 0 ≤ ρ x := (hρr ⟨x, rfl⟩).1
  have hρ1 (x : E) : ρ x ≤ 1 := (hρr ⟨x, rfl⟩).2
  have hρz {x : E} (hx : x ∈ C₁) : ρ x = 0 := by
    by_contra h
    have h' : x ∈ C₁ᶜ := hρs ▸ mem_support.mpr h
    exact h' hx
  have hρmem {x : E} (hx : ρ x = 0) : x ∈ C₁ := by
    by_contra h
    have h' : x ∈ support ρ := by rwa [hρs]
    exact h' hx
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  have hreg' : ∀ x ∈ U, ρ x = 0 → Q x (v₁ x) = 0 → ∀ y, Q x y = y →
      ∃ h, fderiv ℝ (fun z => Q z (v₁ z)) x h = y := by
    intro x hx h0 hz y hy
    have hx₁ := hρmem h0
    have hx₂ : x ∈ C₂ := interior_subset (hC hx₁)
    have he : (fun z => Q z (v₁ z)) =ᶠ[𝓝 x] fun z => P z (v z) := by
      filter_upwards [isOpen_interior.mem_nhds (hC hx₁), hU.mem_nhds hx] with z hz hzU
      have hz₂ : z ∈ C₂ ∩ U := ⟨interior_subset (s := C₂) hz, hzU⟩
      rw [hQeq hz₂, hve hz₂]
    rw [he.fderiv_eq]
    rw [hQeq ⟨hx₂, hx⟩] at hz hy
    rw [hve ⟨hx₂, hx⟩] at hz
    exact hreg x ⟨hx₁, hx⟩ hz y hy
  have hae := ae_regular_weightedProjectionSection μ U hU Q v₁ ρ hQ hv₁ hρc.contDiffOn
    (fun x _ => hρ0 x) hQQ hreg'
  obtain ⟨s, hs, hsn⟩ : ∃ s : V, (∀ x ∈ U, Q x (v₁ x + ρ x • s) = 0 → ∀ y, Q x y = y →
      ∃ h, fderiv ℝ (fun z => Q z (v₁ z + ρ z • s)) x h = y) ∧ ‖s‖ < η / 2 := by
    by_contra h
    push Not at h
    have h₁ : μ (Metric.ball (0 : V) (η / 2)) = 0 := by
      refine measure_mono_null (fun s hs => ?_) (ae_iff.mp hae)
      exact fun hreg => absurd (mem_ball_zero_iff.mp hs) (not_lt.mpr (h s hreg))
    exact (Metric.measure_ball_pos μ (0 : V) (half_pos hη)).ne' h₁
  refine ⟨Q, fun x => v₁ x + ρ x • s, hQ, hv₁.add (hρc.contDiffOn.smul contDiffOn_const), hQQ,
    fun x _ => isSelfAdjoint_idempotize (hA x), hQP, fun x hx => ?_, hQeq, fun x hx => ?_, hs⟩
  · have h₁ : ‖v₁ x - v x‖ < η / 2 :=
      (hvc x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h₂ : ‖ρ x • s‖ ≤ ‖s‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hρ0 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 x)
    have h₃ := norm_add_le (v₁ x - v x) (ρ x • s)
    rw [show v₁ x + ρ x • s - v x = v₁ x - v x + ρ x • s by abel]
    linarith
  · change v₁ x + ρ x • s = v x
    rw [hρz hx.1, zero_smul, add_zero]
    exact hve ⟨interior_subset (hC hx.1), hx.2⟩

end Section

section Transport

variable {q k : ℕ}

local notation "Vq" => EuclideanSpace ℝ (Fin q)
local notation "Vk" => EuclideanSpace ℝ (Fin k)

def polarGram (Q : Vq →L[ℝ] Vq) (A : Matrix (Fin q) (Fin k) ℝ) : Vk →L[ℝ] Vk :=
  (ContinuousLinearMap.adjoint (Q.comp (frameMap A))).comp (Q.comp (frameMap A)) - 1

def polarMap (Q : Vq →L[ℝ] Vq) (A : Matrix (Fin q) (Fin k) ℝ) : Vk →L[ℝ] Vq :=
  (Q.comp (frameMap A)).comp (inverseRoot (Vk →L[ℝ] Vk) (polarGram Q A))

def transportMatrix (Q : Vq →L[ℝ] Vq) (A : Matrix (Fin q) (Fin k) ℝ) :
    Matrix (Fin q) (Fin k) ℝ :=
  (Matrix.toEuclideanLin (𝕜 := ℝ)).symm (polarMap Q A).toLinearMap

theorem frameMap_transportMatrix (Q : Vq →L[ℝ] Vq) (A : Matrix (Fin q) (Fin k) ℝ) :
    frameMap (transportMatrix Q A) = polarMap Q A := by
  refine ContinuousLinearMap.ext fun c => ?_
  change Matrix.toEuclideanLin (transportMatrix Q A) c = polarMap Q A c
  rw [transportMatrix, LinearEquiv.apply_symm_apply]
  rfl

theorem frameMap_injective : Injective (frameMap : Matrix (Fin q) (Fin k) ℝ → Vk →L[ℝ] Vq) :=
  fun _ _ h => (Matrix.toEuclideanLin (𝕜 := ℝ)).injective
    (LinearMap.toContinuousLinearMap.injective h)

theorem transportMatrix_mul (Q : Vq →L[ℝ] Vq) (A : Matrix (Fin q) (Fin k) ℝ)
    {g : Matrix (Fin k) (Fin k) ℝ} (hg : g.transpose * g = 1) :
    transportMatrix Q (A * g) = transportMatrix Q A * g := by
  refine frameMap_injective ?_
  rw [frameMap_mul, frameMap_transportMatrix, frameMap_transportMatrix]
  have hg' : g * g.transpose = 1 := mul_eq_one_comm.mp hg
  have h₁ : (frameMap g.transpose).comp (frameMap g) = 1 := by
    rw [← frameMap_mul, hg, frameMap_one]
    rfl
  have h₂ : (frameMap g).comp (frameMap g.transpose) = 1 := by
    rw [← frameMap_mul, hg', frameMap_one]
    rfl
  let u : (Vk →L[ℝ] Vk)ˣ := ⟨frameMap g.transpose, frameMap g, h₁, h₂⟩
  let iso : Vk ≃L[ℝ] Vk := ContinuousLinearEquiv.equivOfInverse (frameMap g.transpose)
    (frameMap g) (fun c => DFunLike.congr_fun h₂ c) fun c => DFunLike.congr_fun h₁ c
  let e : (Vk →L[ℝ] Vk) ≃L[ℝ] (Vk →L[ℝ] Vk) := iso.arrowCongr iso
  have he (X : Vk →L[ℝ] Vk) :
      e X = (u : Vk →L[ℝ] Vk) * X * ((u⁻¹ : (Vk →L[ℝ] Vk)ˣ) : Vk →L[ℝ] Vk) := rfl
  have hroot (X : Vk →L[ℝ] Vk) :
      inverseRoot (Vk →L[ℝ] Vk) (e X) = e (inverseRoot (Vk →L[ℝ] Vk) X) := by
    rw [inverseRoot_eq_tsum, inverseRoot_eq_tsum, e.map_tsum]
    refine tsum_congr fun n => ?_
    rw [map_smul, he (X ^ n), he X, Units.conj_pow]
  have hgram : polarGram Q (A * g) = e (polarGram Q A) := by
    have hQA : Q.comp (frameMap (A * g)) = (Q.comp (frameMap A)).comp (frameMap g) := by
      rw [frameMap_mul]
      rfl
    have h₃ : e 1 = 1 := by
      rw [he, mul_one, Units.mul_inv]
    unfold polarGram
    rw [map_sub, h₃, hQA, ContinuousLinearMap.adjoint_comp, adjoint_frameMap, he]
    rfl
  unfold polarMap
  rw [hgram, hroot, he, frameMap_mul]
  have h₄ : (frameMap g).comp ((u : Vk →L[ℝ] Vk) * inverseRoot (Vk →L[ℝ] Vk) (polarGram Q A) *
      ((u⁻¹ : (Vk →L[ℝ] Vk)ˣ) : Vk →L[ℝ] Vk)) =
      (inverseRoot (Vk →L[ℝ] Vk) (polarGram Q A)).comp (frameMap g) := by
    change (frameMap g) * (frameMap g.transpose *
      inverseRoot (Vk →L[ℝ] Vk) (polarGram Q A) * frameMap g) = _ * frameMap g
    rw [← mul_assoc, ← mul_assoc, show frameMap g * frameMap g.transpose = 1 from h₂, one_mul]
  change (Q.comp (frameMap A)).comp ((frameMap g).comp _) = _
  rw [h₄]
  rfl

theorem transportMatrix_frame {Q : Vq →L[ℝ] Vq} (hQ : Q * Q = Q) (hQs : IsSelfAdjoint Q)
    {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1)
    (h : ‖Q - frameProjection A‖ < 1) :
    (transportMatrix Q A).transpose * transportMatrix Q A = 1 ∧
      frameProjection (transportMatrix Q A) = Q := by
  set m := Q.comp (frameMap A) with hm
  set X := polarGram Q A with hX
  set r := inverseRoot (Vk →L[ℝ] Vk) X with hr
  have hXm : X = (ContinuousLinearMap.adjoint m).comp m - 1 := rfl
  have hQa : ContinuousLinearMap.adjoint Q = Q := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hQs.star_eq]
  have hXn : ‖X‖ < 1 := by
    have h₁ : X = (frameMap A.transpose).comp
        ((Q - frameProjection A).comp (frameMap A)) := by
      have h₂ : (ContinuousLinearMap.adjoint m).comp m =
          (frameMap A.transpose).comp (Q.comp (frameMap A)) := by
        rw [hm, ContinuousLinearMap.adjoint_comp, adjoint_frameMap, hQa]
        change (frameMap A.transpose).comp ((Q * Q).comp (frameMap A)) = _
        rw [hQ]
      have h₃ : (frameMap A.transpose).comp ((frameProjection A).comp (frameMap A)) = 1 := by
        unfold frameProjection
        rw [ContinuousLinearMap.comp_assoc, ← frameMap_mul A.transpose A, hA, frameMap_one,
          ContinuousLinearMap.comp_id, ← frameMap_mul, hA, frameMap_one]
        rfl
      rw [hXm, h₂, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h₃]
    have h₄ : ‖frameMap A‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by rw [norm_frameMap hA, one_mul]
    have h₅ : ‖frameMap A.transpose‖ ≤ 1 := by
      rw [← adjoint_frameMap, ContinuousLinearMap.adjoint.norm_map]
      exact h₄
    rw [h₁]
    refine lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) h
    have h₆ : ‖(Q - frameProjection A).comp (frameMap A)‖ ≤ ‖Q - frameProjection A‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) h₄)
    exact (mul_le_mul h₅ h₆ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hXs : IsSelfAdjoint X := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', hXm, map_sub, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id]
  have hrs : ContinuousLinearMap.adjoint r = r := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (isSelfAdjoint_inverseRoot hXs).star_eq
  have hc : Commute (1 + X) r :=
    commute_inverseRoot ((Commute.one_left X).add_left (Commute.refl X))
  have hsq : r * r * (1 + X) = 1 := inverseRoot_sq_mul hXn
  have hiso : r * (1 + X) * r = 1 := by
    rw [mul_assoc, hc.eq, ← mul_assoc, hsq]
  have hgram : (ContinuousLinearMap.adjoint (m.comp r)).comp (m.comp r) = 1 := by
    rw [ContinuousLinearMap.adjoint_comp, hrs]
    have h₁ : (ContinuousLinearMap.adjoint m).comp m = 1 + X := by
      rw [hXm, add_sub_cancel]
    change r.comp (((ContinuousLinearMap.adjoint m).comp m).comp r) = 1
    rw [h₁]
    exact hiso
  have hT : frameMap (transportMatrix Q A) = m.comp r := frameMap_transportMatrix Q A
  have hframe : (transportMatrix Q A).transpose * transportMatrix Q A = 1 := by
    refine frameMap_injective ?_
    rw [frameMap_mul, ← adjoint_frameMap, hT, hgram, frameMap_one]
    rfl
  refine ⟨hframe, ?_⟩
  set P := frameProjection (transportMatrix Q A) with hPdef
  have hQP : Q * P = P := by
    have h₁ : Q.comp (frameMap (transportMatrix Q A)) = frameMap (transportMatrix Q A) := by
      rw [hT, hm]
      change ((Q * Q).comp (frameMap A)).comp r = (Q.comp (frameMap A)).comp r
      rw [hQ]
    change Q.comp ((frameMap (transportMatrix Q A)).comp
      (frameMap (transportMatrix Q A).transpose)) = _
    rw [← ContinuousLinearMap.comp_assoc, h₁]
    rfl
  have hPs : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', hPdef]
    unfold frameProjection
    rw [ContinuousLinearMap.adjoint_comp, adjoint_frameMap, adjoint_frameMap,
      transpose_transpose]
  have hPQ : P * Q = P := by
    have h₁ := congrArg star hQP
    rwa [star_mul, hPs.star_eq, hQs.star_eq] at h₁
  have hQr : finrank ℝ (LinearMap.range Q.toLinearMap) = k := by
    have hF := frameProjection_mul_self hA
    have hF' := finrank_range_frameProjection hA
    refine le_antisymm ?_ ?_
    · exact hF' ▸ finrank_range_le_of_norm_sub_lt_one hQ h
    · exact hF' ▸ finrank_range_le_of_norm_sub_lt_one hF (by rwa [norm_sub_rev])
  have hrange : LinearMap.range P.toLinearMap = LinearMap.range Q.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨P y, DFunLike.congr_fun hQP y⟩
    · rw [hQr]
      exact finrank_range_frameProjection hframe
  refine ContinuousLinearMap.ext fun y => ?_
  have h₁ : Q y ∈ LinearMap.range P.toLinearMap := hrange ▸ ⟨y, rfl⟩
  obtain ⟨u, hu⟩ := h₁
  have h₂ : P (Q y) = Q y := by
    change P u = Q y at hu
    rw [← hu]
    exact DFunLike.congr_fun (frameProjection_mul_self hframe) u
  have h₃ : P (Q y) = P y := DFunLike.congr_fun hPQ y
  exact h₃.symm.trans h₂

theorem transportMatrix_self {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1) :
    transportMatrix (frameProjection A) A = A := by
  refine frameMap_injective ?_
  rw [frameMap_transportMatrix]
  have h₁ : (frameProjection A).comp (frameMap A) = frameMap A :=
    ContinuousLinearMap.ext fun c => frameProjection_frameMap hA c
  have h₂ : polarGram (frameProjection A) A = 0 := by
    unfold polarGram
    rw [h₁, adjoint_frameMap, ← frameMap_mul, hA, frameMap_one]
    exact sub_self _
  unfold polarMap
  rw [h₁, h₂, inverseRoot_zero]
  rfl

open Classical in
def transportFrame (Q : Vq →L[ℝ] Vq) (A : Frame q k) : Frame q k :=
  if h : (transportMatrix Q A.1).transpose * transportMatrix Q A.1 = 1 then ⟨_, h⟩ else A

def transportPlane (Q : Vq →L[ℝ] Vq) : OrientedPlane q k → OrientedPlane q k :=
  Quotient.map (transportFrame Q) fun A B (h : ∃ g ∈ specialOrthogonalGroup (Fin k) ℝ,
      B.1 = A.1 * g) => by
    obtain ⟨g, hg, h⟩ := h
    have hg' := mem_specialOrthogonalGroup_iff.mp hg
    have hgg := (mem_orthogonalGroup_iff' (Fin k) ℝ).mp hg'.1
    have hgg' := (mem_orthogonalGroup_iff (Fin k) ℝ).mp hg'.1
    have hT : transportMatrix Q B.1 = transportMatrix Q A.1 * g := by
      rw [h, transportMatrix_mul Q A.1 hgg]
    have hiff : (transportMatrix Q B.1).transpose * transportMatrix Q B.1 = 1 ↔
        (transportMatrix Q A.1).transpose * transportMatrix Q A.1 = 1 := by
      set N := (transportMatrix Q A.1).transpose * transportMatrix Q A.1 with hN
      have h₀ : (transportMatrix Q B.1).transpose * transportMatrix Q B.1 =
          g.transpose * N * g := by
        rw [hT, transpose_mul, hN]
        simp only [Matrix.mul_assoc]
      rw [h₀]
      refine ⟨fun h₁ => ?_, fun h₁ => by rw [h₁, Matrix.mul_one, hgg]⟩
      calc N = g * (g.transpose * N * g) * g.transpose := by
            simp only [Matrix.mul_assoc]
            rw [hgg', Matrix.mul_one, ← Matrix.mul_assoc, hgg', Matrix.one_mul]
        _ = 1 := by rw [h₁, Matrix.mul_one, hgg']
    refine ⟨g, hg, ?_⟩
    unfold transportFrame
    by_cases hA : (transportMatrix Q A.1).transpose * transportMatrix Q A.1 = 1
    · rw [dite_eq_left hA, dite_eq_left (hiff.mpr hA)]
      exact hT
    · rw [dite_eq_right hA, dite_eq_right fun hB => hA (hiff.mp hB)]
      exact h

theorem transportFrame_coe {Q : Vq →L[ℝ] Vq} (hQ : Q * Q = Q) (hQs : IsSelfAdjoint Q)
    {A : Frame q k} (h : ‖Q - frameProjection A.1‖ < 1) :
    (transportFrame Q A).1 = transportMatrix Q A.1 := by
  unfold transportFrame
  rw [dite_eq_left (transportMatrix_frame hQ hQs A.2 h).1]

theorem projection_transportPlane {Q : Vq →L[ℝ] Vq} (hQ : Q * Q = Q) (hQs : IsSelfAdjoint Q)
    {g : OrientedPlane q k} (h : ‖Q - g.projection‖ < 1) :
    (transportPlane Q g).projection = Q := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep g
  change ‖Q - frameProjection A.1‖ < 1 at h
  change frameProjection (transportFrame Q A).1 = Q
  rw [transportFrame_coe hQ hQs h]
  exact (transportMatrix_frame hQ hQs A.2 h).2

theorem transportPlane_self (g : OrientedPlane q k) : transportPlane g.projection g = g := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep g
  change Quotient.mk (frameSetoid q k) (transportFrame (frameProjection A.1) A) =
    Quotient.mk _ A
  refine congrArg _ (Subtype.ext ?_)
  rw [transportFrame_coe (frameProjection_mul_self A.2)
    (by
      rw [ContinuousLinearMap.isSelfAdjoint_iff']
      unfold frameProjection
      rw [ContinuousLinearMap.adjoint_comp, adjoint_frameMap, adjoint_frameMap,
        transpose_transpose])
    (by rw [sub_self, norm_zero]; exact one_pos)]
  exact transportMatrix_self A.2

theorem transportPlane_mk (Q : Vq →L[ℝ] Vq) (A : Frame q k) :
    transportPlane Q (Quotient.mk _ A) = Quotient.mk _ (transportFrame Q A) := rfl

attribute [local irreducible] transportFrame transportPlane in
theorem continuous_transportPlane {Z : Type*} [TopologicalSpace Z] {Q : Z → Vq →L[ℝ] Vq}
    {g : Z → OrientedPlane q k} (hQ : Continuous Q) (hg : Continuous g)
    (hQQ : ∀ z, Q z * Q z = Q z) (hQs : ∀ z, IsSelfAdjoint (Q z))
    (h : ∀ z, ‖Q z - (g z).projection‖ < 1) :
    Continuous fun z => transportPlane (Q z) (g z) := by
  let p : Z × Frame q k → Z × OrientedPlane q k := Prod.map id (Quotient.mk (frameSetoid q k))
  have hp : IsOpenQuotientMap p := IsOpenQuotientMap.id.prodMap isOpenQuotientMap_orientedPlane
  have hproj : Continuous (OrientedPlane.projection : OrientedPlane q k → _) := by
    have hq : Topology.IsQuotientMap (Quotient.mk (frameSetoid q k)) := isQuotientMap_quot_mk
    exact hq.continuous_iff.mpr (continuous_frameProjection.comp continuous_subtype_val)
  let S : Set (Z × OrientedPlane q k) := {w | ‖Q w.1 - w.2.projection‖ < 1}
  have hS : IsOpen S :=
    isOpen_lt ((hQ.comp continuous_fst).sub (hproj.comp continuous_snd)).norm continuous_const
  have hF : ContinuousOn (fun w : Z × OrientedPlane q k => transportPlane (Q w.1) w.2) S := by
    refine (hp.isQuotientMap.continuousOn_isOpen_iff hS).mpr
      (continuousOn_iff_continuous_domRestrict.mpr ?_)
    change Continuous fun w : p ⁻¹' S => transportPlane (Q w.1.1) (Quotient.mk _ w.1.2)
    simp only [transportPlane_mk]
    have hA : Continuous fun w : p ⁻¹' S => w.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hQA : Continuous fun w : p ⁻¹' S => Q w.1.1 :=
      hQ.comp (continuous_fst.comp continuous_subtype_val)
    have hnorm (w : p ⁻¹' S) : ‖Q w.1.1 - frameProjection w.1.2.1‖ < 1 := w.2
    have hm : Continuous fun w : p ⁻¹' S => (Q w.1.1).comp (frameMap w.1.2.1) :=
      hQA.clm_comp (continuous_frameMap.comp hA)
    have hX : Continuous fun w : p ⁻¹' S => polarGram (Q w.1.1) w.1.2.1 :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vk) (F := Vq)).continuous.comp hm
        |>.clm_comp hm).sub continuous_const
    have hXn (w : p ⁻¹' S) : ‖polarGram (Q w.1.1) w.1.2.1‖ < 1 := by
      have hA' := w.1.2.2
      have hQa : ContinuousLinearMap.adjoint (Q w.1.1) = Q w.1.1 := by
        rw [← ContinuousLinearMap.star_eq_adjoint, (hQs _).star_eq]
      have h₁ : polarGram (Q w.1.1) w.1.2.1 = (frameMap w.1.2.1.transpose).comp
          ((Q w.1.1 - frameProjection w.1.2.1).comp (frameMap w.1.2.1)) := by
        have h₂ : (ContinuousLinearMap.adjoint ((Q w.1.1).comp (frameMap w.1.2.1))).comp
            ((Q w.1.1).comp (frameMap w.1.2.1)) =
            (frameMap w.1.2.1.transpose).comp ((Q w.1.1).comp (frameMap w.1.2.1)) := by
          rw [ContinuousLinearMap.adjoint_comp, adjoint_frameMap, hQa]
          change (frameMap w.1.2.1.transpose).comp
            ((Q w.1.1 * Q w.1.1).comp (frameMap w.1.2.1)) = _
          rw [hQQ]
        have h₃ : (frameMap w.1.2.1.transpose).comp
            ((frameProjection w.1.2.1).comp (frameMap w.1.2.1)) = 1 := by
          unfold frameProjection
          rw [ContinuousLinearMap.comp_assoc, ← frameMap_mul w.1.2.1.transpose w.1.2.1, hA',
            frameMap_one, ContinuousLinearMap.comp_id, ← frameMap_mul, hA', frameMap_one]
          rfl
        unfold polarGram
        rw [h₂, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h₃]
      have h₄ : ‖frameMap w.1.2.1‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by
          rw [norm_frameMap hA', one_mul]
      have h₅ : ‖frameMap w.1.2.1.transpose‖ ≤ 1 := by
        rw [← adjoint_frameMap, ContinuousLinearMap.adjoint.norm_map]
        exact h₄
      rw [h₁]
      refine lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (hnorm w)
      have h₆ : ‖(Q w.1.1 - frameProjection w.1.2.1).comp (frameMap w.1.2.1)‖ ≤
          ‖Q w.1.1 - frameProjection w.1.2.1‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) h₄)
      exact (mul_le_mul h₅ h₆ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hroot : Continuous fun w : p ⁻¹' S =>
        inverseRoot (Vk →L[ℝ] Vk) (polarGram (Q w.1.1) w.1.2.1) :=
      (contDiffOn_inverseRoot _).continuousOn.comp_continuous hX fun w =>
        mem_ball_zero_iff.mpr (hXn w)
    have hT : Continuous fun w : p ⁻¹' S => transportMatrix (Q w.1.1) w.1.2.1 := by
      have hl : Continuous fun f : Vk →L[ℝ] Vq =>
          (Matrix.toEuclideanLin (𝕜 := ℝ)).symm f.toLinearMap :=
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin q) (n := Fin k)).symm.toLinearMap ∘ₗ
          (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Vk)
            (F' := Vq)).symm.toLinearMap).continuous_of_finiteDimensional
      exact hl.comp (hm.clm_comp hroot)
    have hfr : Continuous fun w : p ⁻¹' S => transportFrame (Q w.1.1) w.1.2 := by
      have hco (w : p ⁻¹' S) := transportFrame_coe (hQQ w.1.1) (hQs w.1.1) (hnorm w)
      exact (hT.congr fun w => (hco w).symm).subtype_mk _ |>.congr fun w => rfl
    exact continuous_quotient_mk'.comp hfr
  exact hF.comp_continuous (continuous_id.prodMk hg) h

end Transport

end Novikov
