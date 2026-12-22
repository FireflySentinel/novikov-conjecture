module

public import Novikov.WallSurgery.Immersion.Smale.Phi

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ} (hK : k + 1 ≤ n)

theorem height_southPoint : height k (southPoint k : 𝔼 (k + 1)) ≤ 0 := by
  change height k (southPole k) ≤ 0
  rw [height_southPole]
  norm_num

def includeFrame : C(LowerFrame hK, BasedFrame (inclusion hK)) :=
  ⟨fun φ => ⟨φ.1, φ.2.1, φ.2.2 _ height_southPoint⟩, continuous_subtype_val.subtype_mk _⟩

def includeData : C(LowerData hK, BasedData (inclusion hK)) :=
  ⟨fun b => ⟨b.1, (b.2 _ height_southPoint).1, framing_of_lower hK b _ height_southPoint⟩,
    continuous_subtype_val.subtype_mk _⟩

def meridianHeight (τ h : ℝ) : ℝ := (1 - τ) * h + τ * (2 * max h 0 - 1)

theorem meridianHeight_mem {τ h : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hh : |h| ≤ 1) :
    |meridianHeight τ h| ≤ 1 := by
  have h1 := abs_le.1 hh
  have h2 : 0 ≤ max h 0 := le_max_right _ _
  have h3 : max h 0 ≤ 1 := max_le h1.2 zero_le_one
  have h4 : -1 ≤ 2 * max h 0 - 1 := by linarith
  have h5 : 2 * max h 0 - 1 ≤ 1 := by linarith
  have h6 : 0 ≤ 1 - τ := by linarith [hτ.2]
  rw [meridianHeight, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1.1 h6, mul_le_mul_of_nonneg_left h4 hτ.1]
  · nlinarith [mul_le_mul_of_nonneg_left h1.2 h6, mul_le_mul_of_nonneg_left h5 hτ.1]

def meridianPoint (τ : ℝ) (q : 𝔼 (k + 1)) : 𝔼 (k + 1) :=
  assemble ((Real.sqrt (1 - meridianHeight τ (height k q) ^ 2) / ‖head k q‖) • head k q)
    (meridianHeight τ (height k q))

theorem abs_height_of_head_eq_zero {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (h : head k q = 0) :
    height k q = 1 ∨ height k q = -1 := by
  have h1 := norm_sq_head_height q
  rw [hq, h, norm_zero] at h1
  have h2 : height k q ^ 2 = 1 := by
    have : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [this, zero_add, one_pow] at h1
    exact h1.symm
  exact sq_eq_one_iff.1 h2

theorem meridianHeight_one (τ : ℝ) : meridianHeight τ 1 = 1 := by
  rw [meridianHeight, max_eq_left zero_le_one]
  ring

theorem meridianHeight_neg_one (τ : ℝ) : meridianHeight τ (-1) = -1 := by
  rw [meridianHeight, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
  ring

theorem norm_meridianPoint {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) :
    ‖meridianPoint τ q‖ = 1 := by
  have hh : |height k q| ≤ 1 := by
    have := abs_height_le q
    rwa [hq] at this
  have hf := meridianHeight_mem hτ hh
  have hf2 : meridianHeight τ (height k q) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hf
  have h : ‖meridianPoint τ q‖ ^ 2 = 1 := by
    rw [meridianPoint, norm_sq_assemble]
    by_cases h0 : head k q = 0
    · rw [h0, smul_zero, norm_zero]
      rcases abs_height_of_head_eq_zero hq h0 with h1 | h1 <;> rw [h1]
      · rw [meridianHeight_one]
        norm_num
      · rw [meridianHeight_neg_one]
        norm_num
    have hn : ‖head k q‖ ≠ 0 := norm_ne_zero_iff.2 h0
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ hn, Real.sq_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (meridianPoint τ q)]

def meridian (τ : I) (q : Sphere (k + 1)) : Sphere (k + 1) :=
  ⟨meridianPoint τ q, mem_sphere_zero_iff_norm.2
    (norm_meridianPoint τ.2 (mem_sphere_zero_iff_norm.1 q.2))⟩

theorem continuous_meridian : Continuous fun a : I × Sphere (k + 1) => meridian a.1 a.2 := by
  refine Continuous.subtype_mk ?_ _
  have hq : Continuous fun a : I × Sphere (k + 1) => (a.2 : 𝔼 (k + 1)) :=
    continuous_subtype_val.comp continuous_snd
  have hf : Continuous fun a : I × Sphere (k + 1) =>
      meridianHeight a.1 (height k (a.2 : 𝔼 (k + 1))) := by
    have ht : Continuous fun a : I × Sphere (k + 1) => (a.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hh : Continuous fun a : I × Sphere (k + 1) => height k (a.2 : 𝔼 (k + 1)) :=
      contDiff_height.continuous.comp hq
    exact ((continuous_const.sub ht).mul hh).add
      (ht.mul ((continuous_const.mul (hh.max continuous_const)).sub continuous_const))
  have hhd : Continuous fun a : I × Sphere (k + 1) => head k (a.2 : 𝔼 (k + 1)) :=
    contDiff_head.continuous.comp hq
  have hsq : Continuous fun a : I × Sphere (k + 1) =>
      Real.sqrt (1 - meridianHeight a.1 (height k (a.2 : 𝔼 (k + 1))) ^ 2) :=
    (continuous_const.sub (hf.pow 2)).sqrt
  have hv : Continuous fun a : I × Sphere (k + 1) =>
      (Real.sqrt (1 - meridianHeight a.1 (height k (a.2 : 𝔼 (k + 1))) ^ 2) /
        ‖head k (a.2 : 𝔼 (k + 1))‖) • head k (a.2 : 𝔼 (k + 1)) := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    by_cases h0 : head k (a.2 : 𝔼 (k + 1)) = 0
    · have hz : Real.sqrt (1 - meridianHeight a.1 (height k (a.2 : 𝔼 (k + 1))) ^ 2) = 0 := by
        rcases abs_height_of_head_eq_zero (mem_sphere_zero_iff_norm.1 a.2.2) h0 with h | h <;>
          rw [h]
        · rw [meridianHeight_one, one_pow, sub_self, Real.sqrt_zero]
        · rw [meridianHeight_neg_one, neg_one_sq, sub_self, Real.sqrt_zero]
      rw [ContinuousAt, h0, smul_zero]
      refine squeeze_zero_norm (fun b => ?_) (hz ▸ hsq.tendsto a)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      by_cases hb : ‖head k (b.2 : 𝔼 (k + 1))‖ = 0
      · rw [hb, mul_zero]
        exact Real.sqrt_nonneg _
      rw [div_mul_cancel₀ _ hb]
    exact (hsq.continuousAt.div hhd.continuousAt.norm (norm_ne_zero_iff.2 h0)).smul
      hhd.continuousAt
  refine continuous_iff_continuousAt.2 fun a => ?_
  have : Continuous fun b : 𝔼 k × ℝ => assemble b.1 b.2 :=
    continuous_iff_continuousAt.2 fun b =>
      (contDiff_assemble (v := Prod.fst) (t := Prod.snd) contDiffAt_fst
        contDiffAt_snd).continuousAt
  exact (this.comp (hv.prodMk hf)).continuousAt

theorem meridian_zero (q : Sphere (k + 1)) : meridian 0 q = q := by
  have hq : ‖(q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  refine Subtype.ext ?_
  have hf : meridianHeight ((0 : I) : ℝ) (height k (q : 𝔼 (k + 1))) =
      height k (q : 𝔼 (k + 1)) := by
    rw [meridianHeight, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  change meridianPoint ((0 : I) : ℝ) (q : 𝔼 (k + 1)) = q
  have hv : (Real.sqrt (1 - height k (q : 𝔼 (k + 1)) ^ 2) / ‖head k (q : 𝔼 (k + 1))‖) •
      head k (q : 𝔼 (k + 1)) = head k (q : 𝔼 (k + 1)) := by
    by_cases h0 : head k (q : 𝔼 (k + 1)) = 0
    · rw [h0, smul_zero]
    have h1 : 1 - height k (q : 𝔼 (k + 1)) ^ 2 = ‖head k (q : 𝔼 (k + 1))‖ ^ 2 := by
      have := norm_sq_head_height (q : 𝔼 (k + 1))
      rw [hq] at this
      linarith
    rw [h1, Real.sqrt_sq (norm_nonneg _), div_self (norm_ne_zero_iff.2 h0), one_smul]
  rw [meridianPoint, hf, hv, assemble_head_height]

theorem height_meridian_nonpos (τ : I) (q : Sphere (k + 1))
    (hq : height k (q : 𝔼 (k + 1)) ≤ 0) : height k (meridian τ q : 𝔼 (k + 1)) ≤ 0 := by
  change height k (meridianPoint _ _) ≤ 0
  rw [meridianPoint, height_assemble, meridianHeight, max_eq_right hq]
  have h1 : (1 - (τ : ℝ)) * height k (q : 𝔼 (k + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [τ.2.2]) hq
  linarith [τ.2.1]

theorem meridian_one (q : Sphere (k + 1)) (hq : height k (q : 𝔼 (k + 1)) ≤ 0) :
    meridian 1 q = southPoint k := by
  refine Subtype.ext ?_
  have hf : meridianHeight ((1 : I) : ℝ) (height k (q : 𝔼 (k + 1))) = -1 := by
    rw [meridianHeight, max_eq_right hq, Set.Icc.coe_one, sub_self, zero_mul, zero_add]
    ring
  change meridianPoint ((1 : I) : ℝ) (q : 𝔼 (k + 1)) = southPole k
  rw [meridianPoint, hf, neg_one_sq, sub_self, Real.sqrt_zero, zero_div, zero_smul, southPole]

attribute [local irreducible] meridianPoint in
theorem compresses_includeFrame : Compresses (includeFrame (k := k) hK) := by
  refine compresses_of_collar fun m u v hv => ?_
  let e : I × (Fin m → I) → C(Sphere (k + 1), Sphere (k + 1)) := fun a =>
    ⟨fun q => meridian (a.1 * collarWeight a.2) q, continuous_meridian.comp
      (f := fun q : Sphere (k + 1) => (a.1 * collarWeight a.2, q)) (by fun_prop)⟩
  have he : Continuous e := by
    refine ContinuousMap.continuous_of_continuous_uncurry e ?_
    have h : Continuous fun p : (I × (Fin m → I)) × Sphere (k + 1) =>
        (p.1.1 * collarWeight p.1.2, p.2) :=
      ((continuous_fst.comp continuous_fst).mul
        (continuous_collarWeight.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    exact continuous_meridian.comp h
  have hfc : Continuous fun a : I × (Fin m → I) => (v a.2).1.comp (e a) :=
    ContinuousMap.continuous_comp'.comp
      (he.prodMk (continuous_subtype_val.comp (v.continuous.comp continuous_snd)))
  let G : I × (Fin m → I) → BasedFrame (inclusion hK) := fun a =>
    ⟨(v a.2).1.comp (e a), fun q => (v a.2).2.1 _, by
      change (v a.2).1 (meridian (a.1 * collarWeight a.2) (southPoint k)) = _
      have h : meridian (a.1 * collarWeight a.2) (southPoint k) = southPoint k := by
        refine Subtype.ext ?_
        change meridianPoint _ (southPole k) = southPole k
        rw [meridianPoint, head_southPole, height_southPole, meridianHeight_neg_one, smul_zero,
          southPole]
      rw [h]
      exact (v a.2).2.2⟩
  have hG : Continuous G := hfc.subtype_mk _
  have hcoll : ∀ z : Fin m → I, ∀ h : 1 / 2 ≤ ‖centered z‖, ∀ q : Sphere (k + 1),
      height k (q : 𝔼 (k + 1)) ≤ 0 → (v z).1 q = frame₀ hK := by
    intro z h q hq
    have hb : stretch (1 / 2, z) ∈ Cube.boundary (Fin m) :=
      stretch_mem_boundary le_rfl (by linarith)
    rw [hv z h hb]
    exact (u ⟨_, hb⟩).2.2 q hq
  have hm : ∀ z, ∀ q : Sphere (k + 1), height k (q : 𝔼 (k + 1)) ≤ 0 →
      (G (1, z)).1 q = frame₀ hK := by
    intro z q hq
    change (v z).1 (meridian (1 * collarWeight z) q) = _
    rw [one_mul]
    by_cases h : ‖centered z‖ ≤ 1 / 2
    · rw [collarWeight_of_le h, meridian_one q hq]
      exact (v z).2.2
    exact hcoll z (not_le.1 h).le _ (height_meridian_nonpos _ q hq)
  let w : C(Fin m → I, LowerFrame hK) :=
    ⟨fun z => ⟨(G (1, z)).1, (G (1, z)).2.1, hm z⟩,
      (continuous_subtype_val.comp (hG.comp (Continuous.prodMk_right 1))).subtype_mk _⟩
  have h0 : ∀ z, (G (0, z)) = v z := fun z => by
    refine Subtype.ext (ContinuousMap.ext fun q => ?_)
    change (v z).1 (meridian (0 * collarWeight z) q) = (v z).1 q
    rw [zero_mul, meridian_zero]
  have hb : ∀ z ∈ Cube.boundary (Fin m), ∀ t, G (t, z) = v z := by
    intro z hz t
    refine Subtype.ext (ContinuousMap.ext fun q => ?_)
    change (v z).1 (meridian (t * collarWeight z) q) = (v z).1 q
    rw [collarWeight_of_mem hz, mul_zero, meridian_zero]
  refine ⟨w, fun z => ?_, ?_⟩
  · have h1 : 1 / 2 ≤ ‖centered (z : Fin m → I)‖ := by
      rw [norm_centered_of_mem z.2]
      norm_num
    have hs : stretch (1 / 2, (z : Fin m → I)) ∈ Cube.boundary (Fin m) :=
      stretch_mem_boundary le_rfl (by linarith)
    have hsz : (⟨_, hs⟩ : Cube.boundary (Fin m)) = z :=
      Subtype.ext (stretch_of_mem z.2 (by norm_num))
    refine Subtype.ext ?_
    change (G (1, (z : Fin m → I))).1 = (u z).1
    rw [hb _ z.2, hv _ h1 hs, hsz]
    rfl
  refine HomotopicRel.symm ⟨⟨⟨G, hG⟩, h0, fun z => rfl⟩, fun t z hz => ?_⟩
  exact hb z hz t

def pinchCutoff (a : ℝ) (q : 𝔼 (k + 1)) : ℝ :=
  Real.smoothTransition ((-height k q - (1 - 2 * a)) / a)

theorem contDiff_pinchCutoff (a : ℝ) : ContDiff ℝ ∞ (pinchCutoff (k := k) a) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_height.neg.sub contDiff_const).div_const _)

theorem pinchCutoff_of_le {a : ℝ} (ha : 0 < a) {q : 𝔼 (k + 1)} (h : height k q ≤ -1 + a) :
    pinchCutoff a q = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith))

theorem pinchCutoff_of_ge {a : ℝ} (ha : 0 < a) {q : 𝔼 (k + 1)} (h : -1 + 2 * a ≤ height k q) :
    pinchCutoff a q = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)

def pinchValue (a τ : ℝ) (g : Sphere (k + 1) → 𝔼 n) (q : Sphere (k + 1)) : 𝔼 n :=
  g q + (τ * pinchCutoff a (q : 𝔼 (k + 1))) • (frame₀ hK q - g q)

theorem radial_pinchValue (a τ : ℝ) (g : Sphere (k + 1) → 𝔼 n) {y : 𝔼 (k + 1)} (hy : y ≠ 0) :
    radial (pinchValue hK a τ g) y = radial g y +
      (τ * pinchCutoff a (retraction y)) • (frame₀ hK (retraction y) - radial g y) := by
  have hm : retraction y ∈ sphere (0 : 𝔼 (k + 1)) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_retraction hy)
  rw [← radial_retraction _ hy, ← radial_retraction g hy, radial_apply _ ⟨_, hm⟩,
    radial_apply g ⟨_, hm⟩]
  rfl

theorem radial_pinchValue_eventuallyEq (a τ : ℝ) (g : Sphere (k + 1) → 𝔼 n) {y : 𝔼 (k + 1)}
    (hy : y ≠ 0) : radial (pinchValue hK a τ g) =ᶠ[𝓝 y] fun y => radial g y +
      (τ * pinchCutoff a (retraction y)) • (frame₀ hK (retraction y) - radial g y) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
  exact radial_pinchValue hK a τ g hz

theorem contDiffOn_pinchValue (a τ : ℝ) {g : Sphere (k + 1) → 𝔼 n}
    (hg : ContDiffOn ℝ ∞ (radial g) {0}ᶜ) :
    ContDiffOn ℝ ∞ (radial (pinchValue hK a τ g)) {0}ᶜ := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_
    (radial_pinchValue_eventuallyEq hK a τ g hy))
  have h1 : ContDiffAt ℝ ∞ (radial g) y := hg.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  have h2 := contDiffAt_retraction hy
  exact h1.add ((contDiffAt_const.mul ((contDiff_pinchCutoff a).contDiffAt.comp y h2)).smul
    (((frame₀ hK).contDiff.contDiffAt.comp y h2).sub h1))

theorem framing_pinch (b : BoundaryData (k + 1) n) (a τ : ℝ) {q : 𝔼 (k + 1)}
    (hq : q ∈ sphere (0 : 𝔼 (k + 1)) 1) (w : 𝔼 (k + 1)) :
    (fderiv ℝ (radial (pinchValue hK a τ b.g)) q +
      (innerSL ℝ q).smulRight (radial (pinchValue hK a τ b.g') q)) w =
      (1 - τ * pinchCutoff a q) • framing b q w + (τ * pinchCutoff a q) • frame₀ hK w +
        (τ * fderiv ℝ (pinchCutoff (k := k) a) q (w - inner ℝ q w • q)) •
          (frame₀ hK q - radial b.g q) := by
  have hq0 : q ≠ 0 := Sphere.ne_zero ⟨q, hq⟩
  have hg : DifferentiableAt ℝ (radial b.g) q := differentiableAt_radial_g b hq0
  have hr : HasFDerivAt retraction (fderiv ℝ retraction q) q :=
    ((contDiffAt_retraction hq0).differentiableAt (by simp)).hasFDerivAt
  have hrq : retraction q = q := retraction_of_mem hq
  have hl : HasFDerivAt (pinchCutoff (k := k) a)
      (fderiv ℝ (pinchCutoff (k := k) a) q) (retraction q) := by
    rw [hrq]
    exact ((contDiff_pinchCutoff a).differentiable (by simp) q).hasFDerivAt
  have hlr := (hl.comp q hr).const_mul τ
  have hfr := (frame₀ hK).hasFDerivAt.comp q hr
  have h := hg.hasFDerivAt.add (hlr.smul (hfr.sub hg.hasFDerivAt))
  have h' := h.congr_of_eventuallyEq (radial_pinchValue_eventuallyEq hK a τ b.g hq0)
  have hg' : radial (pinchValue hK a τ b.g') q = radial b.g' q +
      (τ * pinchCutoff a q) • (frame₀ hK q - radial b.g' q) := by
    rw [radial_pinchValue hK a τ b.g' hq0, hrq]
  have hD : fderiv ℝ retraction q w = w - inner ℝ q w • q := fderiv_retraction hq w
  rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h'.fderiv, hg']
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    hrq, hD, framing_apply, map_sub, map_smul, Pi.sub_apply, smul_eq_mul]
  module

theorem abs_height_tangent_le {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (w : 𝔼 (k + 1)) :
    |height k (w - inner ℝ q w • q)| ≤ Real.sqrt (1 - height k q ^ 2) * ‖w‖ := by
  set e : 𝔼 (k + 1) := EuclideanSpace.single (Fin.last k) 1 with he
  have hh : ∀ v : 𝔼 (k + 1), height k v = inner ℝ e v := fun v => by
    rw [he, EuclideanSpace.inner_single_left]
    simp [height]
  have hqq : inner ℝ q q = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hee : ‖e‖ = 1 := by simp [he]
  set t := w - inner ℝ q w • q with ht
  have h0 : inner ℝ q t = (0 : ℝ) := inner_sub_inner_smul hq w
  have htw : ‖t‖ ≤ ‖w‖ := by
    have h1 : inner ℝ t (inner ℝ q w • q) = (0 : ℝ) := by
      rw [inner_smul_right, real_inner_comm q t, h0, mul_zero]
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
    rw [ht, sub_add_cancel] at h2
    rw [ht]
    nlinarith [norm_nonneg (w - inner ℝ q w • q), norm_nonneg w,
      mul_self_nonneg ‖inner ℝ q w • q‖]
  have h1 : height k t = inner ℝ (e - height k q • q) t := by
    rw [inner_sub_left, real_inner_smul_left, h0, mul_zero, sub_zero, hh]
  have h2 : ‖e - height k q • q‖ = Real.sqrt (1 - height k q ^ 2) := by
    have h3 : ‖e - height k q • q‖ ^ 2 = 1 - height k q ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, ← hh, hee, norm_smul, hq, mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [← h3, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, ← h2]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left htw (norm_nonneg _))

theorem exists_bound_fderiv_pinchCutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ q : 𝔼 (k + 1), ‖q‖ = 1 → ∀ w,
      |fderiv ℝ (pinchCutoff (k := k) a) q (w - inner ℝ q w • q)| ≤
        C / a * Real.sqrt (1 - height k q ^ 2) * ‖w‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  refine ⟨C, hC0, fun a ha q hq w => ?_⟩
  have h1 : HasFDerivAt (fun y : 𝔼 (k + 1) => (-height k y - (1 - 2 * a)) / a)
      (a⁻¹ • -(fderiv ℝ (height k) q)) q := by
    have h := (((contDiff_height.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) q).hasFDerivAt.neg
      |>.sub_const (1 - 2 * a)).const_mul a⁻¹
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp only [div_eq_inv_mul, Pi.neg_apply])
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((-height k q - (1 - 2 * a)) / a)).hasDerivAt.comp_hasFDerivAt q h1
  have h3 : HasFDerivAt (pinchCutoff (k := k) a)
      (deriv Real.smoothTransition ((-height k q - (1 - 2 * a)) / a) •
        (a⁻¹ • -(fderiv ℝ (height k) q))) q := h2
  have hlin : ∀ v, fderiv ℝ (height k) q v = height k v := by
    intro v
    let L : 𝔼 (k + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last k)
    have h : (height k : 𝔼 (k + 1) → ℝ) = L := rfl
    rw [h, L.fderiv]
  rw [h3.fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply, hlin, smul_eq_mul]
  rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos ha]
  refine (mul_le_mul (hC _) (mul_le_mul_of_nonneg_left (abs_height_tangent_le hq w)
    (inv_nonneg.2 ha.le)) (by positivity) hC0).trans_eq ?_
  ring

theorem exists_pinch_radius {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {b : Z → BoundaryData (k + 1) n} (hb : Continuous b)
    (hv : ∀ z, (b z).g (southPoint k) = frame₀ hK (southPole k))
    (hf : ∀ z, framing (b z) (southPole k) = frame₀ hK) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 16 ∧ ∀ z, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ sphere (0 : 𝔼 (k + 1)) 1,
      Injective (fderiv ℝ (radial (pinchValue hK a τ (b z).g)) q +
        (innerSL ℝ q).smulRight (radial (pinchValue hK a τ (b z).g') q)) := by
  obtain ⟨c, hc0, hc⟩ := exists_le_framing hb
  have hsm := smoothFamily_framing hb
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_pinchCutoff (k := k)
  set ε : ℝ := c / (2 * (1 + 8 * C)) with hε
  have hε0 : 0 < ε := by positivity
  have hx : southPole k ∈ sphere (0 : 𝔼 (k + 1)) 1 := (southPoint k).2
  have hnear : ∀ᶠ p in 𝓝[sphere (0 : 𝔼 (k + 1)) 1] (southPole k), ∀ z ∈ (univ : Set Z),
      ‖framing (b z) p - frame₀ hK‖ < ε := by
    have h : ∀ᶠ p : sphere (0 : 𝔼 (k + 1)) 1 in 𝓝 ⟨southPole k, hx⟩, ∀ z ∈ (univ : Set Z),
        ‖framing (b z) p - frame₀ hK‖ < ε := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
      have hc1 : Continuous fun a : sphere (0 : 𝔼 (k + 1)) 1 × Z =>
          ‖framing (b a.2) a.1 - frame₀ hK‖ :=
        ((hsm.continuousOn_eval.comp_continuous (f := fun a : sphere (0 : 𝔼 (k + 1)) 1 × Z =>
          (a.2, (a.1 : 𝔼 (k + 1)))) (continuous_snd.prodMk
            (continuous_subtype_val.comp continuous_fst))
          fun a => ⟨mem_univ _, a.1.2⟩).sub continuous_const).norm
      refine hc1.continuousAt.eventually_lt_const ?_
      change ‖framing (b z) (southPole k) - frame₀ hK‖ < ε
      rw [hf, sub_self, norm_zero]
      exact hε0
    rw [nhdsWithin_eq_map_subtype_coe hx]
    exact h
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set a : ℝ := min (1 / 16) ((ρ / 8) ^ 2) with ha
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha16 : a ≤ 1 / 16 := min_le_left _ _
  have hsa : Real.sqrt a ≤ 1 / 4 ∧ Real.sqrt a ≤ ρ / 8 := by
    refine ⟨?_, ?_⟩
    · rw [Real.sqrt_le_left (by norm_num)]
      exact ha16.trans (by norm_num)
    · rw [Real.sqrt_le_left (by positivity)]
      exact min_le_right _ _
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hfr : ∀ z, ∀ p ∈ sphere (0 : 𝔼 (k + 1)) 1, ‖p - southPole k‖ ≤ 4 * Real.sqrt a →
      ‖framing (b z) p - frame₀ hK‖ ≤ ε := by
    intro z p hp h
    have h1 : p ∈ ball (southPole k) ρ ∩ sphere (0 : 𝔼 (k + 1)) 1 := by
      refine ⟨?_, hp⟩
      rw [mem_ball_iff_norm]
      linarith [hsa.2]
    exact (hρs h1 z (mem_univ _)).le
  refine ⟨a, ha0, ha16, fun z τ hτ q hq => ?_⟩
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  refine (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hw0 => ?_
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [framing_pinch hK (b z) a τ hq] at hw
  set l : ℝ := τ * pinchCutoff a q with hl
  have hl0 : 0 ≤ l := mul_nonneg hτ.1 (Real.smoothTransition.nonneg _)
  have hl1 : l ≤ 1 :=
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) hτ.2).trans
      (Real.smoothTransition.le_one _)
  set d : ℝ := τ * fderiv ℝ (pinchCutoff (k := k) a) q (w - inner ℝ q w • q) with hd
  have herr : ‖l • (frame₀ hK w - framing (b z) q w) + d • (frame₀ hK q - radial (b z).g q)‖ ≤
      (ε * (1 + 8 * C)) * ‖w‖ := by
    by_cases hsupp : height k q ≤ -1 + 2 * a
    · have hdist : ‖q - southPole k‖ ≤ 2 * Real.sqrt a := by
        have h1 := norm_sq_sub_southPole hq1
        have h2 : ‖q - southPole k‖ ^ 2 ≤ (2 * Real.sqrt a) ^ 2 := by
          rw [h1, mul_pow, hsq]
          linarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
      have h1 : ‖l • (frame₀ hK w - framing (b z) q w)‖ ≤ ε * ‖w‖ := by
        have h2 := (framing (b z) q - frame₀ hK).le_of_opNorm_le
          (hfr z q hq (hdist.trans (by linarith))) w
        rw [_root_.sub_apply, norm_sub_rev] at h2
        rw [norm_smul, Real.norm_of_nonneg hl0]
        exact (mul_le_of_le_one_left (norm_nonneg _) hl1).trans h2
      have hφ : ‖frame₀ hK q - radial (b z).g q‖ ≤ 2 * ε * (2 * Real.sqrt a) := by
        set φ : 𝔼 (k + 1) → 𝔼 n := fun y => radial (b z).g y - frame₀ hK (retraction y) with hφd
        have hseg : ∀ y ∈ segment ℝ (southPole k) q, 1 / 2 ≤ ‖y‖ ∧
            ‖retraction y - southPole k‖ ≤ 4 * Real.sqrt a := by
          intro y hy
          have h1 : ‖y - southPole k‖ ≤ 2 * Real.sqrt a := by
            have h := (convex_closedBall (southPole k) (2 * Real.sqrt a)).segment_subset
              (mem_closedBall_self (by positivity)) (mem_closedBall_iff_norm.2 hdist) hy
            exact mem_closedBall_iff_norm.1 h
          have h2 : ‖y‖ ≤ 1 := by
            have h := (convex_closedBall (0 : 𝔼 (k + 1)) 1).segment_subset
              (sphere_subset_closedBall hx) (sphere_subset_closedBall hq) hy
            exact mem_closedBall_zero_iff.1 h
          have h3 : 1 - 2 * Real.sqrt a ≤ ‖y‖ := by
            have h := norm_sub_norm_le (southPole k) y
            rw [norm_southPole, norm_sub_rev] at h
            linarith
          have h4 : 1 / 2 ≤ ‖y‖ := by linarith [hsa.1]
          have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h4)
          have h5 : ‖retraction y - y‖ = 1 - ‖y‖ := by
            have h6 : retraction y - y = (1 - ‖y‖) • retraction y := by
              rw [sub_smul, one_smul, show ‖y‖ • retraction y = y from
                smul_inv_smul₀ (norm_ne_zero_iff.2 hy0) y]
            rw [h6, norm_smul, norm_retraction hy0, mul_one,
              Real.norm_of_nonneg (by linarith)]
          refine ⟨h4, ?_⟩
          have h := norm_sub_le_norm_sub_add_norm_sub (retraction y) y (southPole k)
          linarith
        have hne : ∀ y ∈ segment ℝ (southPole k) q, y ≠ 0 := fun y hy =>
          norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hseg y hy).1)
        have hφdiff : ∀ y ∈ segment ℝ (southPole k) q, DifferentiableAt ℝ φ y := fun y hy =>
          (differentiableAt_radial_g (b z) (hne y hy)).sub
            ((frame₀ hK).differentiableAt.comp y
              ((contDiffAt_retraction (hne y hy)).differentiableAt (by simp)))
        have hbound : ∀ y ∈ segment ℝ (southPole k) q, ‖fderiv ℝ φ y‖ ≤ 2 * ε := by
          intro y hy
          have hy0 := hne y hy
          set p := retraction y with hp
          have hps : p ∈ sphere (0 : 𝔼 (k + 1)) 1 :=
            mem_sphere_zero_iff_norm.2 (norm_retraction hy0)
          have hrd : DifferentiableAt ℝ retraction y :=
            (contDiffAt_retraction hy0).differentiableAt (by simp)
          have he : φ =ᶠ[𝓝 y] (fun p => radial (b z).g p - frame₀ hK (retraction p)) ∘
              retraction := by
            filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with v hv
            have hvm : retraction v ∈ sphere (0 : 𝔼 (k + 1)) 1 :=
              mem_sphere_zero_iff_norm.2 (norm_retraction hv)
            change radial (b z).g v - frame₀ hK (retraction v) =
              radial (b z).g (retraction v) - frame₀ hK (retraction (retraction v))
            rw [radial_retraction _ hv, retraction_of_mem hvm]
          have hp0 : p ≠ 0 := Sphere.ne_zero ⟨p, hps⟩
          have hgd : DifferentiableAt ℝ (radial (b z).g) p := differentiableAt_radial_g _ hp0
          have hrp : DifferentiableAt ℝ retraction p :=
            (contDiffAt_retraction hp0).differentiableAt (by simp)
          have hfd : DifferentiableAt ℝ (fun p => frame₀ hK (retraction p)) p :=
            (frame₀ hK).differentiableAt.comp p hrp
          have hDp : ∀ v, inner ℝ p v = (0 : ℝ) →
              fderiv ℝ (fun p => radial (b z).g p - frame₀ hK (retraction p)) p v =
                framing (b z) p v - frame₀ hK v := by
            intro v hv
            have h1 : HasFDerivAt (fun p => frame₀ hK (retraction p))
                (frame₀ hK ∘L fderiv ℝ retraction p) p :=
              (frame₀ hK).hasFDerivAt.comp p hrp.hasFDerivAt
            rw [(hgd.hasFDerivAt.fun_sub h1).fderiv, _root_.sub_apply,
              ContinuousLinearMap.comp_apply, fderiv_retraction hps, hv, zero_smul, sub_zero,
              framing_apply_orthogonal _ hv]
          have hpy : retraction p = p := retraction_of_mem hps
          rw [he.fderiv_eq, fderiv_comp y (by rw [← hp]; exact hgd.sub hfd) hrd, ← hp]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          rw [ContinuousLinearMap.comp_apply]
          set t := fderiv ℝ retraction y v with ht
          have htp : inner ℝ p t = (0 : ℝ) ∧ ‖t‖ ≤ 2 * ‖v‖ := by
            have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
            have hpn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hps
            have hyp : y = ‖y‖ • p := (smul_inv_smul₀ hyn.ne' y).symm
            have htv : t = ‖y‖⁻¹ • (v - inner ℝ p v • p) := by
              set v' := v - inner ℝ p v • p with hv'
              have hpv : inner ℝ p v' = (0 : ℝ) := inner_sub_inner_smul hpn v
              have hyv : inner ℝ y v' = (0 : ℝ) := by
                rw [hyp, real_inner_smul_left, hpv, mul_zero]
              have hyy : fderiv ℝ retraction y y = 0 := by
                have h1 : HasDerivAt (fun s : ℝ => retraction (s • y))
                    (fderiv ℝ retraction y y) 1 := by
                  have h : HasFDerivAt retraction (fderiv ℝ retraction y) ((1 : ℝ) • y) := by
                    rw [one_smul]
                    exact hrd.hasFDerivAt
                  have h' := h.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const y)
                  rwa [one_smul] at h'
                have h2 : (fun s : ℝ => retraction (s • y)) =ᶠ[𝓝 1] fun _ => p := by
                  filter_upwards [Ioi_mem_nhds one_pos] with s hs
                  have hs' : (0 : ℝ) < s := hs
                  rw [show s • y = (s * ‖y‖) • p by rw [mul_smul, ← hyp],
                    retraction_smul hps (mul_pos hs' hyn)]
                exact h1.unique ((hasDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq h2)
              have hv2 : v = v' + (inner ℝ p v * ‖y‖⁻¹) • y := by
                have h1 : (inner ℝ p v * ‖y‖⁻¹) • y = inner ℝ p v • p := by
                  rw [mul_smul]
                  rfl
                rw [h1, hv', sub_add_cancel]
              rw [ht]
              conv_lhs => rw [hv2]
              rw [map_add, map_smul, hyy, smul_zero, add_zero,
                fderiv_retraction_of_inner_eq_zero hy0 hyv]
            refine ⟨by rw [htv, inner_smul_right, inner_sub_inner_smul hpn, mul_zero], ?_⟩
            have h1 : ‖v - inner ℝ p v • p‖ ≤ ‖v‖ := by
              have h0 : inner ℝ (v - inner ℝ p v • p) (inner ℝ p v • p) = (0 : ℝ) := by
                rw [inner_smul_right, real_inner_comm p (v - inner ℝ p v • p),
                  inner_sub_inner_smul hpn, mul_zero]
              have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
              rw [sub_add_cancel] at h2
              nlinarith [norm_nonneg (v - inner ℝ p v • p), norm_nonneg v,
                mul_self_nonneg ‖inner ℝ p v • p‖]
            have h2 : ‖y‖⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ hyn two_pos]
              have := (hseg y hy).1
              linarith
            rw [htv, norm_smul, norm_inv, norm_norm]
            exact mul_le_mul h2 h1 (norm_nonneg _) two_pos.le
          rw [hDp t htp.1]
          have h1 := (framing (b z) p - frame₀ hK).le_of_opNorm_le
            (hfr z p hps (hseg y hy).2) t
          rw [_root_.sub_apply] at h1
          refine h1.trans ((mul_le_mul_of_nonneg_left htp.2 hε0.le).trans_eq ?_)
          ring
        have hmv := (convex_segment (southPole k) q).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          hφdiff hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        have h0 : φ (southPole k) = 0 := by
          change radial (b z).g (southPole k) - frame₀ hK (retraction (southPole k)) = 0
          rw [retraction_of_mem hx]
          have h := radial_apply (b z).g (southPoint k)
          change radial (b z).g (southPole k) = _ at h
          rw [h, hv, sub_self]
        have hq' : φ q = radial (b z).g q - frame₀ hK q := by
          change radial (b z).g q - frame₀ hK (retraction q) = _
          rw [retraction_of_mem hq]
        rw [h0, sub_zero, hq'] at hmv
        rw [norm_sub_rev]
        exact hmv.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      have h2 : ‖d • (frame₀ hK q - radial (b z).g q)‖ ≤ ε * (8 * C) * ‖w‖ := by
        have hh : Real.sqrt (1 - height k q ^ 2) ≤ 2 * Real.sqrt a := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, hsq]
          have h1 := abs_height_le q
          rw [hq1] at h1
          have h2 := abs_le.1 h1
          nlinarith
        have h1 : |d| ≤ C / a * (2 * Real.sqrt a) * ‖w‖ := by
          rw [hd, abs_mul, abs_of_nonneg hτ.1]
          refine (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans ((hC a ha0 q hq1 w).trans ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
            (norm_nonneg _)
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul h1 hφ (norm_nonneg _) (by positivity)).trans_eq ?_
        have h3 : C / a * (2 * Real.sqrt a) * ‖w‖ * (2 * ε * (2 * Real.sqrt a)) =
            ε * (8 * C) * ‖w‖ * (Real.sqrt a ^ 2 / a) := by
          ring
        rw [h3, hsq, div_self ha0.ne', mul_one]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      ring
    · have h1 : pinchCutoff a q = 0 := pinchCutoff_of_ge ha0 (not_le.1 hsupp).le
      have h2 : pinchCutoff (k := k) a =ᶠ[𝓝 q] fun _ => 0 := by
        have ho : IsOpen {y : 𝔼 (k + 1) | -1 + 2 * a < height k y} :=
          isOpen_lt continuous_const contDiff_height.continuous
        filter_upwards [ho.mem_nhds (not_le.1 hsupp)] with y hy
        exact pinchCutoff_of_ge ha0 (le_of_lt hy)
      have h3 : d = 0 := by
        rw [hd, h2.fderiv_eq, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, mul_zero]
      have h4 : l = 0 := by rw [hl, h1, mul_zero]
      rw [h3, h4, zero_smul, zero_smul, add_zero, norm_zero]
      positivity
  have heq : framing (b z) q w =
      -(l • (frame₀ hK w - framing (b z) q w) + d • (frame₀ hK q - radial (b z).g q)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hw]
    module
  have h1 := hc z q hq w
  rw [heq, norm_neg] at h1
  have h2 : ε * (1 + 8 * C) = c / 2 := by
    rw [hε]
    field_simp
  rw [h2] at herr
  nlinarith

end Novikov.WallSurgery.Smale
