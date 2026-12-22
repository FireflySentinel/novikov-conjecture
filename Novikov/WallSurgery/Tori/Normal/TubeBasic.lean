module

public import Novikov.WallSurgery.Tori.Normal.Embedding
public import Novikov.WallSurgery.Tori.Tools
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

abbrev TubeAmb (k n K : ℕ) := (EuclideanSpace ℝ (Fin k) × (Fin n → ℂ)) × Fibre K

abbrev TubeLift (k n K : ℕ) := (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K

def angleCLM {n : ℕ} (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (2 * π)⁻¹ • Complex.imCLM.comp
    ((ContinuousLinearMap.mul ℝ ℂ (conj (z i))).comp (ContinuousLinearMap.proj i))

theorem angleCLM_apply {n : ℕ} (z w : Fin n → ℂ) (i : Fin n) :
    angleCLM z w i = (2 * π)⁻¹ * (conj (z i) * w i).im := rfl

def angleD (k K : ℕ) {n : ℕ} (z : Fin n → ℂ) : TubeAmb k n K →L[ℝ] TubeLift k n K :=
  ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prodMap (angleCLM z)).prodMap
    (ContinuousLinearMap.id ℝ (Fibre K))

def liftFn (k K : ℕ) {n : ℕ} (z₀ : Fin n → ℂ) (θ₀ : Fin n → ℝ) (q : TubeAmb k n K) :
    TubeLift k n K :=
  ((q.1.1, fun i => θ₀ i + Complex.arg (conj (z₀ i) * q.1.2 i) / (2 * π)), q.2)

def liftDomain (k K : ℕ) {n : ℕ} (z₀ : Fin n → ℂ) : Set (TubeAmb k n K) :=
  {q | ∀ i, conj (z₀ i) * q.1.2 i ∈ Complex.slitPlane}

theorem isOpen_liftDomain (k K : ℕ) {n : ℕ} (z₀ : Fin n → ℂ) : IsOpen (liftDomain k K z₀) := by
  have h : liftDomain k K z₀ = ⋂ i, (fun q : TubeAmb k n K => conj (z₀ i) * q.1.2 i) ⁻¹'
      Complex.slitPlane := by
    ext q
    simp [liftDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun i => Complex.isOpen_slitPlane.preimage (by fun_prop)

theorem mem_liftDomain_self (k K : ℕ) {n : ℕ} {z₀ : Fin n → ℂ} (h : ∀ i, ‖z₀ i‖ = 1)
    {q : TubeAmb k n K} (hq : q.1.2 = z₀) : q ∈ liftDomain k K z₀ := fun i => by
  rw [hq, Complex.conj_mul', h i]
  norm_num

theorem contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have e : Complex.arg = fun w => Complex.imCLM (Complex.log w) :=
    funext fun w => (Complex.log_im w).symm
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp z
    ((Complex.contDiffAt_log hz).restrict_scalars ℝ)

theorem contDiffOn_liftFn (k K : ℕ) {n : ℕ} (z₀ : Fin n → ℂ) (θ₀ : Fin n → ℝ) :
    ContDiffOn ℝ ∞ (liftFn k K z₀ θ₀) (liftDomain k K z₀) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.prodMk (ContDiffAt.prodMk ?_ (contDiffAt_pi.2 fun i => ?_)) contDiffAt_snd
  · exact contDiffAt_fst.comp q contDiffAt_fst
  · have h : ContDiffAt ℝ ∞ (fun q : TubeAmb k n K => conj (z₀ i) * q.1.2 i) q :=
      contDiffAt_const.mul ((contDiffAt_pi.1 (contDiffAt_snd.comp q contDiffAt_fst)) i)
    exact contDiffAt_const.add (((contDiffAt_arg (hq i)).comp q h).div_const _)

theorem fderiv_liftFn (k K : ℕ) {n : ℕ} {z₀ : Fin n → ℂ} (θ₀ : Fin n → ℝ) (h₀ : ∀ i, ‖z₀ i‖ = 1)
    {q : TubeAmb k n K} (hq : q ∈ liftDomain k K z₀) (h₁ : ∀ i, ‖q.1.2 i‖ = 1) :
    fderiv ℝ (liftFn k K z₀ θ₀) q = angleD k K q.1.2 := by
  have harg : ∀ i, HasFDerivAt
      (fun q : TubeAmb k n K => θ₀ i + Complex.arg (conj (z₀ i) * q.1.2 i) / (2 * π))
      (((ContinuousLinearMap.proj i).comp (angleCLM q.1.2)).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
          (ContinuousLinearMap.fst ℝ _ (Fibre K)))) q := by
    intro i
    set A : TubeAmb k n K →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ (conj (z₀ i))).comp
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp (ContinuousLinearMap.fst ℝ _ (Fibre K))))
      with hA
    have hA' : HasFDerivAt (fun q : TubeAmb k n K => conj (z₀ i) * q.1.2 i) A q := A.hasFDerivAt
    have hl := (Complex.hasStrictDerivAt_log (hq i)).hasDerivAt.complexToReal_fderiv
    have h := ((Complex.imCLM.hasFDerivAt.comp q (hl.comp q hA')).const_smul (2 * π)⁻¹).const_add
      (θ₀ i)
    have e : (fun q : TubeAmb k n K => θ₀ i + Complex.arg (conj (z₀ i) * q.1.2 i) / (2 * π)) =
        fun x => θ₀ i + ((2 * π)⁻¹ •
          (⇑Complex.imCLM ∘ Complex.log ∘ fun q : TubeAmb k n K => conj (z₀ i) * q.1.2 i)) x := by
      funext x
      change _ = θ₀ i + (2 * π)⁻¹ * (Complex.log _).im
      rw [Complex.log_im, inv_mul_eq_div]
    rw [e]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change (2 * π)⁻¹ * ((conj (z₀ i) * q.1.2 i)⁻¹ * (conj (z₀ i) * v.1.2 i)).im =
      (2 * π)⁻¹ * (conj (q.1.2 i) * v.1.2 i).im
    have hz : conj (z₀ i) ≠ 0 := by
      rw [ne_eq, map_eq_zero, ← norm_eq_zero, h₀ i]
      exact one_ne_zero
    have hi : (q.1.2 i)⁻¹ = conj (q.1.2 i) := Complex.inv_eq_conj (h₁ i)
    refine congrArg (fun t : ℂ => (2 * π)⁻¹ * t.im) ?_
    rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hz, one_mul, hi]
  have h : HasFDerivAt (liftFn k K z₀ θ₀)
      ((((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
          (ContinuousLinearMap.fst ℝ _ (Fibre K))).prod
        (ContinuousLinearMap.pi fun i => ((ContinuousLinearMap.proj i).comp (angleCLM q.1.2)).comp
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
            (ContinuousLinearMap.fst ℝ _ (Fibre K))))).prod
        (ContinuousLinearMap.snd ℝ _ (Fibre K))) q :=
    HasFDerivAt.prodMk (HasFDerivAt.prodMk
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
        (ContinuousLinearMap.fst ℝ _ (Fibre K))).hasFDerivAt
      (hasFDerivAt_pi.2 harg)) hasFDerivAt_snd
  rw [h.fderiv]
  rfl

def circleAngle (z : ℂ) (h : ‖z‖ = 1) : AddCircle (1 : ℝ) :=
  (AddCircle.homeomorphCircle one_ne_zero).symm (⟨z, mem_sphere_zero_iff_norm.2 h⟩ : Circle)

theorem toCircle_circleAngle (z : ℂ) (h : ‖z‖ = 1) :
    (AddCircle.toCircle (circleAngle z h) : ℂ) = z := by
  have e := (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply
    (⟨z, mem_sphere_zero_iff_norm.2 h⟩ : Circle)
  rw [AddCircle.homeomorphCircle_apply] at e
  exact congrArg ((↑) : Circle → ℂ) e

theorem circleAngle_eq_iff {z : ℂ} {h : ‖z‖ = 1} {t : AddCircle (1 : ℝ)} :
    circleAngle z h = t ↔ z = AddCircle.toCircle t := by
  constructor
  · rintro rfl
    rw [toCircle_circleAngle]
  · intro e
    refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
    rw [toCircle_circleAngle, e]

theorem circleAngle_eq_coe {z₀ z : ℂ} (h₀ : ‖z₀‖ = 1) (h : ‖z‖ = 1) {θ₀ : ℝ}
    (hθ : (θ₀ : AddCircle (1 : ℝ)) = circleAngle z₀ h₀) :
    circleAngle z h = ((θ₀ + Complex.arg (conj z₀ * z) / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  refine circleAngle_eq_iff.2 ?_
  have hn : ‖conj z₀ * z‖ = 1 := by rw [norm_mul, RCLike.norm_conj, h₀, h, one_mul]
  have he : (AddCircle.toCircle
      ((Complex.arg (conj z₀ * z) / (2 * π) : ℝ) : AddCircle (1 : ℝ)) : ℂ) = conj z₀ * z := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
      mul_div_cancel₀ _ Real.two_pi_pos.ne']
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (conj z₀ * z), hn]
    rw [Complex.ofReal_one, one_mul]
  rw [AddCircle.coe_add, AddCircle.toCircle_add, Circle.coe_mul, hθ, toCircle_circleAngle, he,
    ← mul_assoc, Complex.mul_conj', h₀]
  norm_num

def tubeProj (k n K : ℕ) (w : TubeLift k n K) :
    (EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K :=
  ((w.1.1, torusMk w.1.2), w.2)

theorem isLocalHomeomorph_tubeProj (k n K : ℕ) : IsLocalHomeomorph (tubeProj k n K) := by
  refine IsLocalHomeomorph.mk _ fun w => ?_
  set a : Fin n → ℝ := fun i => w.1.2 i - 1 / 2 with ha
  refine ⟨((OpenPartialHomeomorph.refl _).prod (torusChart a)).prod
    (OpenPartialHomeomorph.refl _), ?_, fun _ _ => rfl⟩
  refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
  refine fun i _ => ⟨?_, ?_⟩ <;> simp only [ha] <;> linarith

def shrinkRad {K : ℕ} (c : ℝ) (v : Fibre K) : Fibre K := (√(1 + c * ‖v‖ ^ 2))⁻¹ • v

def growRad {K : ℕ} (c : ℝ) (w : Fibre K) : Fibre K := (√(1 - c * ‖w‖ ^ 2))⁻¹ • w

theorem norm_shrinkRad_sq {K : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fibre K) :
    ‖shrinkRad c v‖ ^ 2 = ‖v‖ ^ 2 / (1 + c * ‖v‖ ^ 2) := by
  have h : 0 < 1 + c * ‖v‖ ^ 2 := by positivity
  rw [shrinkRad, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt h.le, inv_mul_eq_div]

theorem mul_norm_shrinkRad_lt {K : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fibre K) :
    c * ‖shrinkRad c v‖ ^ 2 < 1 := by
  have h : 0 < 1 + c * ‖v‖ ^ 2 := by positivity
  rw [norm_shrinkRad_sq hc, mul_div_assoc', div_lt_one h]
  linarith

theorem growRad_shrinkRad {K : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fibre K) :
    growRad c (shrinkRad c v) = v := by
  have h : 0 < 1 + c * ‖v‖ ^ 2 := by positivity
  have e : 1 - c * ‖shrinkRad c v‖ ^ 2 = (1 + c * ‖v‖ ^ 2)⁻¹ := by
    rw [norm_shrinkRad_sq hc]
    field_simp
    ring
  rw [growRad, e, Real.sqrt_inv, inv_inv, shrinkRad, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem shrinkRad_growRad {K : ℕ} {c : ℝ} {w : Fibre K} (h : c * ‖w‖ ^ 2 < 1) :
    shrinkRad c (growRad c w) = w := by
  have h' : 0 < 1 - c * ‖w‖ ^ 2 := by linarith
  have en : ‖growRad c w‖ ^ 2 = ‖w‖ ^ 2 / (1 - c * ‖w‖ ^ 2) := by
    rw [growRad, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      inv_pow, Real.sq_sqrt h'.le, inv_mul_eq_div]
  have e : 1 + c * ‖growRad c w‖ ^ 2 = (1 - c * ‖w‖ ^ 2)⁻¹ := by
    rw [en]
    field_simp
    ring
  rw [shrinkRad, e, Real.sqrt_inv, inv_inv, growRad, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h').ne', one_smul]

theorem contDiffAt_shrinkRad {K : ℕ} {p : ℝ × Fibre K} (hp : 0 ≤ p.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Fibre K => shrinkRad p.1 p.2) p := by
  have h : 0 < 1 + p.1 * ‖p.2‖ ^ 2 := by positivity
  have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × Fibre K => 1 + p.1 * ‖p.2‖ ^ 2) p :=
    contDiffAt_const.add (contDiffAt_fst.mul (contDiffAt_snd.norm_sq ℝ))
  exact ((h₁.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul contDiffAt_snd

theorem contDiffAt_growRad {K : ℕ} {c : ℝ} {w : Fibre K} (h : c * ‖w‖ ^ 2 < 1) :
    ContDiffAt ℝ ∞ (growRad c) w := by
  have h' : 0 < 1 - c * ‖w‖ ^ 2 := by linarith
  have h₁ : ContDiffAt ℝ ∞ (fun w : Fibre K => 1 - c * ‖w‖ ^ 2) w :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ))
  exact ((h₁.sqrt h'.ne').inv (Real.sqrt_pos.2 h').ne').smul contDiffAt_id

theorem injective_fderiv_shrinkRad {K : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fibre K) :
    Injective (fderiv ℝ (shrinkRad (K := K) c) v) := by
  have hs : ContDiffAt ℝ ∞ (shrinkRad (K := K) c) v :=
    (contDiffAt_shrinkRad (p := (c, v)) hc).comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hg := contDiffAt_growRad (mul_norm_shrinkRad_lt hc v)
  have h := fderiv_comp v (hg.differentiableAt (by simp)) (hs.differentiableAt (by simp))
  rw [show growRad c ∘ shrinkRad (K := K) c = id from funext (growRad_shrinkRad hc),
    fderiv_id] at h
  intro a b hab
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  change a = fderiv ℝ (growRad c) (shrinkRad c v) (fderiv ℝ (shrinkRad c) v a) at ha
  change b = fderiv ℝ (growRad c) (shrinkRad c v) (fderiv ℝ (shrinkRad c) v b) at hb
  rw [ha, hb, hab]

end Novikov.WallSurgery.Tori
