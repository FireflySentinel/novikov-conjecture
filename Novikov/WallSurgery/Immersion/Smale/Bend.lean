module

public import Novikov.WallSurgery.Immersion.Smale.Compression
public import Novikov.WallSurgery.Immersion.Smale.Families
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n : ℕ}

section Diffeomorphism

variable {Θ Θ' : 𝔼 n → 𝔼 n}

theorem fderiv_leftInverse (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : ContDiff ℝ ∞ Θ')
    (h : ∀ q, Θ' (Θ q) = q) (q v : 𝔼 n) : fderiv ℝ Θ' (Θ q) (fderiv ℝ Θ q v) = v := by
  have he : Θ' ∘ Θ = id := funext h
  have hc := fderiv_comp q ((hΘ'.differentiable (by simp)) (Θ q)) ((hΘ.differentiable (by simp)) q)
  rw [he, fderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

def DiskImm.postcompose (h : DiskImm k n) (Θ : 𝔼 n → 𝔼 n) (hΘ : ContDiff ℝ ∞ Θ)
    (hi : ∀ q, Injective (fderiv ℝ Θ q)) : DiskImm k n :=
  ⟨fun x => Θ (h x), Θ ∘ h.ext, hΘ.comp h.contDiff_ext, fun x => congrArg Θ (h.ext_apply x),
    fun x hx => by
      rw [fderiv_comp x (hΘ.differentiable (by simp) _)
        (h.contDiff_ext.differentiable (by simp) x), ContinuousLinearMap.coe_comp]
      exact (hi _).comp (h.injective_fderiv_ext hx)⟩

theorem DiskImm.deriv_postcompose (h : DiskImm k n) (hΘ : ContDiff ℝ ∞ Θ)
    (hi : ∀ q, Injective (fderiv ℝ Θ q)) (x : Disk k) :
    (h.postcompose Θ hΘ hi).deriv x = fderiv ℝ Θ (h x) ∘L h.deriv x := by
  rw [(h.postcompose Θ hΘ hi).deriv_eq_fderiv (hΘ.comp h.contDiff_ext)
    (fun y => congrArg Θ (h.ext_apply y)),
    fderiv_comp _ (hΘ.differentiable (by simp) _) (h.contDiff_ext.differentiable (by simp) _),
    h.ext_apply]
  rfl

theorem DiskImm.continuous_postcompose {Z : Type*} [TopologicalSpace Z] {g : Z → DiskImm k n}
    (hg : Continuous g) (hΘ : ContDiff ℝ ∞ Θ) (hi : ∀ q, Injective (fderiv ℝ Θ q)) :
    Continuous fun z => (g z).postcompose Θ hΘ hi := by
  refine continuous_diskImm (F := fun z => Θ ∘ (g z).ext)
    ((smoothFamily_ext hg).map (t := univ) (fun _ _ => hΘ.contDiffAt) fun _ => mapsTo_univ _ _)
    (fun z => hΘ.comp (g z).contDiff_ext) fun z x => ?_
  exact congrArg Θ ((g z).ext_apply x)

theorem DiskImm.continuous_apply' : Continuous fun q : DiskImm k n × Disk k => q.1 q.2 := by
  have h : (fun q : DiskImm k n × Disk k => q.1 q.2) = fun q =>
      continuousMultilinearCurryFin0 ℝ (𝔼 k) (𝔼 n) (iteratedFDeriv ℝ 0 q.1.ext q.2) := by
    funext q
    exact (q.1.ext_apply q.2).symm
  rw [h]
  exact (continuousMultilinearCurryFin0 ℝ (𝔼 k) (𝔼 n)).continuous.comp
    (DiskImm.continuous_jet_eval 0)

def frameTwist (f₀ : DiskImm k n) (hΘ : ContDiff ℝ ∞ Θ) :
    C(C(Disk k, 𝔼 k →L[ℝ] 𝔼 n), C(Disk k, 𝔼 k →L[ℝ] 𝔼 n)) where
  toFun φ := ⟨fun x => fderiv ℝ Θ (f₀ x) ∘L φ x,
    (((hΘ.continuous_fderiv (by simp)).comp
      (DiskImm.continuous_apply'.comp (Continuous.prodMk_right f₀))).clm_comp φ.continuous)⟩
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (((hΘ.continuous_fderiv (by simp)).comp
      (DiskImm.continuous_apply'.comp (continuous_const.prodMk continuous_snd))).clm_comp
        continuous_eval)

theorem compresses_derivativeMap_of_diffeomorph (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : ContDiff ℝ ∞ Θ')
    (h1 : ∀ q, Θ' (Θ q) = q) (h2 : ∀ q, Θ (Θ' q) = q) {f₀ f₁ : DiskImm k n}
    (hb : ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      Θ (f₀ x) = f₁ x ∧ fderiv ℝ Θ (f₀ x) ∘L f₀.deriv x = f₁.deriv x)
    (hc : Compresses (derivativeMap f₀)) : Compresses (derivativeMap f₁) := by
  have hi : ∀ q, Injective (fderiv ℝ Θ q) := fun q u v huv => by
    rw [← fderiv_leftInverse hΘ hΘ' h1 q u, huv, fderiv_leftInverse hΘ hΘ' h1 q v]
  have hi' : ∀ q, Injective (fderiv ℝ Θ' q) := fun q u v huv => by
    rw [← fderiv_leftInverse hΘ' hΘ h2 q u, huv, fderiv_leftInverse hΘ' hΘ h2 q v]
  have hcancel : ∀ q (L : 𝔼 k →L[ℝ] 𝔼 n),
      fderiv ℝ Θ' (Θ q) ∘L (fderiv ℝ Θ q ∘L L) = L := fun q L => by
    ext1 v
    exact fderiv_leftInverse hΘ hΘ' h1 q (L v)
  have hcancel' : ∀ q (L : 𝔼 k →L[ℝ] 𝔼 n),
      fderiv ℝ Θ q ∘L (fderiv ℝ Θ' (Θ q) ∘L L) = L := fun q L => by
    ext1 v
    have h := fderiv_leftInverse hΘ' hΘ h2 (Θ q) (L v)
    rwa [h1] at h
  have hb' : ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      Θ' (f₁ x) = f₀ x ∧ fderiv ℝ Θ' (f₁ x) ∘L f₁.deriv x = f₀.deriv x := by
    intro x hx
    obtain ⟨hv, hd⟩ := hb x hx
    refine ⟨by rw [← hv, h1], ?_⟩
    rw [← hv, ← hd, hcancel]
  have hmap : ∀ h : RelativeImm f₀, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      h.1.postcompose Θ hΘ hi x = f₁ x ∧ (h.1.postcompose Θ hΘ hi).deriv x = f₁.deriv x := by
    intro h x hx
    obtain ⟨hv, hd⟩ := h.2 x hx
    refine ⟨(congrArg Θ hv).trans (hb x hx).1, ?_⟩
    rw [DiskImm.deriv_postcompose, hv, hd]
    exact (hb x hx).2
  have hmap' : ∀ h : RelativeImm f₁, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      h.1.postcompose Θ' hΘ' hi' x = f₀ x ∧
        (h.1.postcompose Θ' hΘ' hi').deriv x = f₀.deriv x := by
    intro h x hx
    obtain ⟨hv, hd⟩ := h.2 x hx
    refine ⟨(congrArg Θ' hv).trans (hb' x hx).1, ?_⟩
    rw [DiskImm.deriv_postcompose, hv, hd]
    exact (hb' x hx).2
  let e : RelativeImm f₀ ≃ₜ RelativeImm f₁ :=
    { toFun := fun h => ⟨h.1.postcompose Θ hΘ hi, hmap h⟩
      invFun := fun h => ⟨h.1.postcompose Θ' hΘ' hi', hmap' h⟩
      left_inv := fun h => Subtype.ext (DiskImm.eq_of_apply fun x => h1 _)
      right_inv := fun h => Subtype.ext (DiskImm.eq_of_apply fun x => h2 _)
      continuous_toFun :=
        (DiskImm.continuous_postcompose continuous_subtype_val hΘ hi).subtype_mk _
      continuous_invFun :=
        (DiskImm.continuous_postcompose continuous_subtype_val hΘ' hi').subtype_mk _ }
  have htw : ∀ φ : RelativeFrame f₀, (∀ x, Injective (frameTwist f₀ hΘ φ.1 x)) ∧
      ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → frameTwist f₀ hΘ φ.1 x = f₁.deriv x := by
    intro φ
    refine ⟨fun x => (hi _).comp (φ.2.1 x), fun x hx => ?_⟩
    change fderiv ℝ Θ (f₀ x) ∘L φ.1 x = f₁.deriv x
    rw [φ.2.2 x hx]
    exact (hb x hx).2
  let back : C(C(Disk k, 𝔼 k →L[ℝ] 𝔼 n), C(Disk k, 𝔼 k →L[ℝ] 𝔼 n)) :=
    frameTwist (f₀.postcompose Θ hΘ hi) hΘ'
  have htw' : ∀ φ : RelativeFrame f₁, (∀ x, Injective (back φ.1 x)) ∧
      ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → back φ.1 x = f₀.deriv x := by
    intro φ
    refine ⟨fun x => (hi' _).comp (φ.2.1 x), fun x hx => ?_⟩
    change fderiv ℝ Θ' (Θ (f₀ x)) ∘L φ.1 x = f₀.deriv x
    rw [φ.2.2 x hx, ← (hb x hx).2, hcancel]
  let e' : RelativeFrame f₀ ≃ₜ RelativeFrame f₁ :=
    { toFun := fun φ => ⟨frameTwist f₀ hΘ φ.1, htw φ⟩
      invFun := fun φ => ⟨back φ.1, htw' φ⟩
      left_inv := fun φ => Subtype.ext (ContinuousMap.ext fun x => hcancel _ (φ.1 x))
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun x => hcancel' _ (φ.1 x))
      continuous_toFun :=
        ((frameTwist f₀ hΘ).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (back.continuous.comp continuous_subtype_val).subtype_mk _ }
  let f' : C(RelativeImm f₁, RelativeFrame f₁) :=
    ContinuousMap.comp (e' : C(_, _))
      (ContinuousMap.comp (derivativeMap f₀) (e.symm : C(_, _)))
  have hf' : Compresses f' := hc.congr_homeomorph e e' fun h => by
    change e' (derivativeMap f₀ (e.symm (e h))) = e' (derivativeMap f₀ h)
    rw [e.symm_apply_apply]
  refine hf'.of_homotopic ?_
  let P : I × RelativeImm f₁ → Disk k → 𝔼 n := fun q x =>
    (q.1 : ℝ) • (e.symm q.2).1 x + (1 - (q.1 : ℝ)) • f₀ x
  let D : I × RelativeImm f₁ → Disk k → 𝔼 k →L[ℝ] 𝔼 n := fun q x =>
    fderiv ℝ Θ (P q x) ∘L (e.symm q.2).1.deriv x
  have hD : Continuous fun q : (I × RelativeImm f₁) × Disk k => D q.1 q.2 := by
    have hs : Continuous fun q : (I × RelativeImm f₁) × Disk k => ((e.symm q.1.2).1, q.2) :=
      ((continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_snd.comp continuous_fst)))).prodMk continuous_snd
    have ht : Continuous fun q : (I × RelativeImm f₁) × Disk k => (q.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hP : Continuous fun q : (I × RelativeImm f₁) × Disk k => P q.1 q.2 :=
      (ht.smul (DiskImm.continuous_apply'.comp hs)).add ((continuous_const.sub ht).smul
        (DiskImm.continuous_apply'.comp (continuous_const.prodMk continuous_snd)))
    exact ((hΘ.continuous_fderiv (by simp)).comp hP).clm_comp (DiskImm.continuous_deriv.comp hs)
  have hDm : ∀ q, (∀ x, Injective (D q x)) ∧
      ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → D q x = f₁.deriv x := by
    intro q
    refine ⟨fun x => (hi _).comp ((e.symm q.2).1.injective_deriv x), fun x hx => ?_⟩
    obtain ⟨hv, hd⟩ := (e.symm q.2).2 x hx
    have hP : P q x = f₀ x := by
      simp only [P, hv, ← add_smul, add_sub_cancel, one_smul]
    change fderiv ℝ Θ (P q x) ∘L (e.symm q.2).1.deriv x = f₁.deriv x
    rw [hP, hd]
    exact (hb x hx).2
  let K : C(I × RelativeImm f₁, RelativeFrame f₁) :=
    ⟨fun q => ⟨⟨D q, hD.comp (Continuous.prodMk_right q)⟩, hDm q⟩,
      (ContinuousMap.continuous_of_continuous_uncurry
        (fun q => (⟨D q, hD.comp (Continuous.prodMk_right q)⟩ : C(Disk k, 𝔼 k →L[ℝ] 𝔼 n)))
        hD).subtype_mk _⟩
  refine ⟨⟨K, fun h => ?_, fun h => ?_⟩⟩
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    have hP : P (0, h) x = f₀ x := by
      simp only [P, Set.Icc.coe_zero, zero_smul, zero_add, sub_zero, one_smul]
    change fderiv ℝ Θ (P (0, h) x) ∘L (e.symm h).1.deriv x =
      fderiv ℝ Θ (f₀ x) ∘L (e.symm h).1.deriv x
    rw [hP]
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    have hP : P (1, h) x = (e.symm h).1 x := by
      simp only [P, Set.Icc.coe_one, one_smul, sub_self, zero_smul, add_zero]
    have he : (e.symm h).1.postcompose Θ hΘ hi = h.1 := by
      have := e.apply_symm_apply h
      exact congrArg Subtype.val this
    change fderiv ℝ Θ (P (1, h) x) ∘L (e.symm h).1.deriv x = h.1.deriv x
    rw [hP, ← DiskImm.deriv_postcompose _ hΘ hi, he]

end Diffeomorphism

section Twist

variable (g : 𝔼 k →ₗᵢ[ℝ] 𝔼 n) (e : 𝔼 n)

def headProjection : 𝔼 n →L[ℝ] 𝔼 n :=
  g.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint g.toContinuousLinearMap

theorem headProjection_apply_range (y : 𝔼 k) : headProjection g (g y) = g y := by
  have h : ContinuousLinearMap.adjoint g.toContinuousLinearMap (g y) = y := by
    refine ext_inner_right ℝ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact g.inner_map_map y z
  change g (ContinuousLinearMap.adjoint g.toContinuousLinearMap (g y)) = g y
  rw [h]

theorem headProjection_of_orthogonal (he : ∀ y, inner ℝ e (g y) = (0 : ℝ)) :
    headProjection g e = 0 := by
  have h : ContinuousLinearMap.adjoint g.toContinuousLinearMap e = 0 := by
    refine ext_inner_right ℝ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact he z
  change g (ContinuousLinearMap.adjoint g.toContinuousLinearMap e) = 0
  rw [h, map_zero]

theorem inner_headProjection (he : ∀ y, inner ℝ e (g y) = (0 : ℝ)) (q : 𝔼 n) :
    inner ℝ e (headProjection g q) = (0 : ℝ) :=
  he _

def twistAngle (s : ℝ) : ℝ := Real.pi / 2 * (1 - Real.smoothTransition ((s - 1 / 16) / (3 / 16)))

theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

theorem twistAngle_of_le {s : ℝ} (hs : s ≤ 1 / 16) : twistAngle s = Real.pi / 2 := by
  rw [twistAngle, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), sub_zero, mul_one]

theorem twistAngle_of_ge {s : ℝ} (hs : 1 / 4 ≤ s) : twistAngle s = 0 := by
  rw [twistAngle, Real.smoothTransition.one_of_one_le
    ((one_le_div (by norm_num)).2 (by linarith)), sub_self, mul_zero]

def twistArg (q : 𝔼 n) : ℝ := (‖headProjection g q‖ - 1) ^ 2 + (inner ℝ e q) ^ 2

def twistRadius (c : ℝ) (q : 𝔼 n) : ℝ :=
  1 + (‖headProjection g q‖ - 1) * Real.cos (c * twistAngle (twistArg g e q)) +
    inner ℝ e q * Real.sin (c * twistAngle (twistArg g e q))

def twistHeight (c : ℝ) (q : 𝔼 n) : ℝ :=
  -(‖headProjection g q‖ - 1) * Real.sin (c * twistAngle (twistArg g e q)) +
    inner ℝ e q * Real.cos (c * twistAngle (twistArg g e q))

def twist (c : ℝ) (q : 𝔼 n) : 𝔼 n :=
  q + (twistRadius g e c q / ‖headProjection g q‖ - 1) • headProjection g q +
    (twistHeight g e c q - inner ℝ e q) • e

theorem twist_of_far (c : ℝ) {q : 𝔼 n} (h : 1 / 4 ≤ twistArg g e q) : twist g e c q = q := by
  have h1 : twistRadius g e c q = ‖headProjection g q‖ := by
    rw [twistRadius, twistAngle_of_ge h, mul_zero, Real.cos_zero, Real.sin_zero, mul_one,
      mul_zero, add_zero, add_sub_cancel]
  have h2 : twistHeight g e c q = inner ℝ e q := by
    rw [twistHeight, twistAngle_of_ge h, mul_zero, Real.cos_zero, Real.sin_zero, mul_zero,
      mul_one, zero_add]
  rw [twist, h1, h2, sub_self, zero_smul, add_zero]
  by_cases h0 : headProjection g q = 0
  · rw [h0, smul_zero, add_zero]
  · rw [div_self (norm_ne_zero_iff.2 h0), sub_self, zero_smul, add_zero]

theorem contDiff_twist (c : ℝ) : ContDiff ℝ ∞ (twist g e c) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hc : Continuous (twistArg g e) :=
    (((headProjection g).continuous.norm.sub continuous_const).pow 2).add
      ((continuous_const.inner continuous_id).pow 2)
  by_cases h0 : headProjection g q = 0
  · have h1 : 1 / 2 < twistArg g e q := by
      rw [twistArg, h0, norm_zero]
      nlinarith [sq_nonneg (inner ℝ e q)]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually_const_lt h1] with p hp
    exact twist_of_far g e c (le_of_lt (lt_trans (by norm_num) hp))
  have hr : ContDiffAt ℝ ∞ (fun q => ‖headProjection g q‖) q :=
    (headProjection g).contDiff.contDiffAt.norm ℝ h0
  have hz : ContDiffAt ℝ ∞ (fun q : 𝔼 n => inner ℝ e q) q :=
    contDiffAt_const.inner ℝ contDiffAt_id
  have hm : ContDiffAt ℝ ∞ (fun q => ‖headProjection g q‖ - 1) q := hr.sub contDiffAt_const
  have hθ : ContDiffAt ℝ ∞ (fun q => c * twistAngle (twistArg g e q)) q :=
    contDiffAt_const.mul (contDiff_twistAngle.contDiffAt.comp q ((hm.pow 2).add (hz.pow 2)))
  have hR : ContDiffAt ℝ ∞ (twistRadius g e c) q :=
    (contDiffAt_const.add (hm.mul hθ.cos)).add (hz.mul hθ.sin)
  have hH : ContDiffAt ℝ ∞ (twistHeight g e c) q := (hm.neg.mul hθ.sin).add (hz.mul hθ.cos)
  exact (contDiffAt_id.add (((hR.div hr (norm_ne_zero_iff.2 h0)).sub contDiffAt_const).smul
    (headProjection g).contDiff.contDiffAt)).add ((hH.sub hz).smul contDiffAt_const)

theorem twist_neg_twist (he : ∀ y, inner ℝ e (g y) = (0 : ℝ)) (he1 : ‖e‖ = 1) (c : ℝ)
    (q : 𝔼 n) : twist g e (-c) (twist g e c q) = q := by
  by_cases hfar : 1 / 4 ≤ twistArg g e q
  · rw [twist_of_far g e c hfar, twist_of_far g e _ hfar]
  set r := ‖headProjection g q‖ with hr
  set z := inner ℝ e q with hz
  set θ := c * twistAngle (twistArg g e q) with hθ
  set R := twistRadius g e c q with hR
  set H := twistHeight g e c q with hH
  have harg : (r - 1) ^ 2 + z ^ 2 < 1 / 4 := not_le.1 hfar
  have hRv : R = 1 + (r - 1) * Real.cos θ + z * Real.sin θ := rfl
  have hHv : H = -(r - 1) * Real.sin θ + z * Real.cos θ := rfl
  have hsc := Real.sin_sq_add_cos_sq θ
  have hsum : (R - 1) ^ 2 + H ^ 2 = (r - 1) ^ 2 + z ^ 2 := by
    rw [hRv, hHv]
    linear_combination ((r - 1) ^ 2 + z ^ 2) * hsc
  have hr0 : 0 < r := by nlinarith [sq_nonneg z]
  have hR0 : 0 < R := by nlinarith [sq_nonneg H]
  have hee : inner ℝ e e = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he1, one_pow]
  have hPP : headProjection g (headProjection g q) = headProjection g q :=
    headProjection_apply_range g _
  have hPt : headProjection g (twist g e c q) = (R / r) • headProjection g q := by
    rw [twist, map_add, map_add, map_smul, map_smul, hPP, headProjection_of_orthogonal g e he,
      smul_zero, add_zero, ← hR, ← hr]
    module
  have hrt : ‖headProjection g (twist g e c q)‖ = R := by
    rw [hPt, norm_smul, Real.norm_of_nonneg (div_nonneg hR0.le hr0.le), ← hr,
      div_mul_cancel₀ _ hr0.ne']
  have hzt : inner ℝ e (twist g e c q) = H := by
    rw [twist, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_headProjection g e he, mul_zero, add_zero, hee, mul_one, ← hz, ← hH]
    ring
  have hat : twistArg g e (twist g e c q) = twistArg g e q := by
    change (‖headProjection g (twist g e c q)‖ - 1) ^ 2 + (inner ℝ e (twist g e c q)) ^ 2 =
      (r - 1) ^ 2 + z ^ 2
    rw [hrt, hzt, hsum]
  have hneg : -c * twistAngle (twistArg g e q) = -θ := by rw [hθ, neg_mul]
  have hR' : twistRadius g e (-c) (twist g e c q) = r := by
    rw [twistRadius, hat, hrt, hzt, hneg, Real.cos_neg, Real.sin_neg, hRv, hHv]
    linear_combination (r - 1) * hsc
  have hH' : twistHeight g e (-c) (twist g e c q) = z := by
    rw [twistHeight, hat, hrt, hzt, hneg, Real.cos_neg, Real.sin_neg, hRv, hHv]
    linear_combination z * hsc
  have hdef : twist g e c q = q + (R / r - 1) • headProjection g q + (H - z) • e := rfl
  conv_lhs => rw [twist, hR', hH', hrt, hPt, hzt]
  have hc : (r / R - 1) * (R / r) = -(R / r - 1) := by
    have h1 : r / R * (R / r) = 1 := by field_simp
    rw [sub_mul, h1, one_mul]
    ring
  rw [hdef, smul_smul, hc]
  module

def bent (y : 𝔼 k) : 𝔼 n :=
  g ((2 / (1 + ‖y‖ ^ 2)) • y) + ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) • e

theorem twist_jet (he : ∀ y, inner ℝ e (g y) = (0 : ℝ)) {x : 𝔼 k}
    (hx : x ∈ sphere (0 : 𝔼 k) 1) :
    twist g e 1 (g x) = bent g e x ∧
      fderiv ℝ (twist g e 1) (g x) ∘L g.toContinuousLinearMap = fderiv ℝ (bent g e) x := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx1
  have hnear : ∀ᶠ y in 𝓝 x, twist g e 1 (g y) = g (‖y‖⁻¹ • y) + (1 - ‖y‖) • e := by
    have h1 : ∀ᶠ y in 𝓝 x, (‖y‖ - 1) ^ 2 < 1 / 16 := by
      refine ((continuous_norm.sub continuous_const).pow 2).continuousAt.eventually_lt_const ?_
      rw [Pi.pow_apply, Pi.sub_apply, hx1]
      norm_num
    filter_upwards [h1, isOpen_compl_singleton.mem_nhds hx0] with y hy hy0
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
    have hP : headProjection g (g y) = g y := headProjection_apply_range g y
    have hz : inner ℝ e (g y) = (0 : ℝ) := he y
    have hr : ‖headProjection g (g y)‖ = ‖y‖ := by rw [hP, g.norm_map]
    have ha : twistArg g e (g y) = (‖y‖ - 1) ^ 2 := by
      rw [twistArg, hr, hz]
      ring
    have hθ : twistAngle (twistArg g e (g y)) = Real.pi / 2 := by
      rw [ha]
      exact twistAngle_of_le hy.le
    have hR : twistRadius g e 1 (g y) = 1 := by
      rw [twistRadius, hθ, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, hz]
      ring
    have hH : twistHeight g e 1 (g y) = 1 - ‖y‖ := by
      rw [twistHeight, hθ, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, hz, hr]
      ring
    rw [twist, hR, hH, hr, hz, sub_zero, hP, map_smul, one_div, sub_smul, one_smul]
    abel
  have hval : twist g e 1 (g x) = bent g e x := by
    rw [hnear.self_of_nhds, bent, hx1]
    norm_num
  refine ⟨hval, ?_⟩
  have hnorm : HasFDerivAt (fun y : 𝔼 k => ‖y‖) (innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hx0))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext w
    simp [hx1]
  have hinv : HasFDerivAt (fun y : 𝔼 k => ‖y‖⁻¹) (-innerSL ℝ x) x := by
    refine ((hasDerivAt_inv (norm_ne_zero_iff.2 hx0)).comp_hasFDerivAt x hnorm).congr_fderiv ?_
    simp [hx1]
  have h1 : HasFDerivAt (fun y => g (‖y‖⁻¹ • y) + (1 - ‖y‖) • e)
      (g.toContinuousLinearMap ∘L (‖x‖⁻¹ • ContinuousLinearMap.id ℝ (𝔼 k) +
        (-innerSL ℝ x).smulRight x) + (-innerSL ℝ x).smulRight e) x :=
    (g.toContinuousLinearMap.hasFDerivAt.comp x (hinv.smul (hasFDerivAt_id x))).add
      ((hnorm.const_sub 1).smul_const e)
  have hsq : HasFDerivAt (fun y : 𝔼 k => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hden : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hi : HasFDerivAt (fun y : 𝔼 k => (1 + ‖y‖ ^ 2)⁻¹)
      ((-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x :=
    (hasDerivAt_inv hden).comp_hasFDerivAt x (hsq.const_add 1)
  have h2 : HasFDerivAt (bent g e)
      (g.toContinuousLinearMap ∘L ((2 * (1 + ‖x‖ ^ 2)⁻¹) • ContinuousLinearMap.id ℝ (𝔼 k) +
          ((2 : ℝ) • (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)).smulRight x) +
        ((1 - ‖x‖ ^ 2) • ((-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) +
          (1 + ‖x‖ ^ 2)⁻¹ • -(2 • innerSL ℝ x)).smulRight e) x :=
    (g.toContinuousLinearMap.hasFDerivAt.comp x
      ((hi.const_mul 2).smul (hasFDerivAt_id x))).add (((hsq.const_sub 1).mul hi).smul_const e)
  have h3 : HasFDerivAt (fun y => twist g e 1 (g y))
      (fderiv ℝ (twist g e 1) (g x) ∘L g.toContinuousLinearMap) x :=
    ((contDiff_twist g e 1).differentiable (by simp) (g x)).hasFDerivAt.comp x
      g.toContinuousLinearMap.hasFDerivAt
  rw [(h3.congr_of_eventuallyEq (hnear.mono fun y hy => hy.symm)).unique h1, h2.fderiv]
  ext1 v
  have h4 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  simp only [hx1, h4, _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    _root_.neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    map_add, map_smul, inv_one, one_smul]
  module

end Twist

end Novikov.WallSurgery.Smale
