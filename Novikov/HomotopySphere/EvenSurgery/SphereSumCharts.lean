module

public import Novikov.HomotopySphere.EvenSurgery.NormalGauss
public import Novikov.SmoothCobordism.SphereSum.Model

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)

local instance factFinrankHandle (m : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 3))) = m + 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {m : ℕ}

def tailProjection (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun i => y i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem tailProjection_tailInclusion (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tailProjection d (tailInclusion d x) = x := rfl

theorem tailProjection_poleAxis (d : ℕ) : tailProjection d (poleAxis d) = 0 := by
  ext i
  change poleAxis d i.succ = 0
  rw [poleAxis, PiLp.single_apply, ite_eq_right (Fin.succ_ne_zero i)]

theorem poleAxis_zero (d : ℕ) : poleAxis d 0 = 1 := by
  rw [poleAxis, PiLp.single_apply, ite_eq_left rfl]

theorem tail_add_pole (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    tailInclusion d (tailProjection d y) + y 0 • poleAxis d = y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change tailInclusion d (tailProjection d y) 0 + y 0 * poleAxis d 0 = y 0
    rw [tailInclusion_zero, poleAxis_zero, zero_add, mul_one]
  · change tailInclusion d (tailProjection d y) j.succ + y 0 * poleAxis d j.succ = y j.succ
    rw [tailInclusion_succ, poleAxis, PiLp.single_apply, ite_eq_right (Fin.succ_ne_zero j),
      mul_zero, add_zero]
    rfl

theorem norm_sq_tail_add_pole (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ‖tailInclusion d x + c • poleAxis d‖ ^ 2 = ‖x‖ ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (tailInclusion d x i.succ + c * poleAxis d i.succ) ^ 2 = x i ^ 2
    rw [tailInclusion_succ, poleAxis, PiLp.single_apply, ite_eq_right (Fin.succ_ne_zero i),
      mul_zero, add_zero]
  · change (tailInclusion d x 0 + c * poleAxis d 0) ^ 2 = c ^ 2
    rw [tailInclusion_zero, poleAxis_zero, zero_add, mul_one]

theorem norm_eq_one_of_sq {E : Type*} [NormedAddCommGroup E] {v : E} (h : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := by
  rcases sq_eq_one_iff.1 h with h | h
  · exact h
  · linarith [norm_nonneg v]

theorem sphere_coords (d : ℕ) (s : HandleSphere (d + 1)) :
    ‖tailProjection d s.1‖ ^ 2 + s.1 0 ^ 2 = 1 := by
  rw [← norm_sq_tail_add_pole, tail_add_pole, norm_eq_of_mem_sphere, one_pow]

theorem sphere_zero_mem (d : ℕ) (s : HandleSphere (d + 1)) : -1 ≤ s.1 0 ∧ s.1 0 ≤ 1 := by
  have h := sphere_coords d s
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2
    (by nlinarith [sq_nonneg ‖tailProjection d s.1‖]))

def chartVector (d : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (‖y‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • tailInclusion d y + (δ * (‖y‖ ^ 2 - 1)) • poleAxis d)

theorem chartVector_eq (d : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    chartVector d δ y = tailInclusion d ((2 * (‖y‖ ^ 2 + 1)⁻¹) • y) +
      (δ * (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹) • poleAxis d := by
  rw [chartVector, smul_add, smul_smul, smul_smul, map_smul, mul_comm (‖y‖ ^ 2 + 1)⁻¹ 2,
    mul_comm (‖y‖ ^ 2 + 1)⁻¹]

theorem chartVector_zero (d : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    chartVector d δ y 0 = δ * (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹ := by
  rw [chartVector_eq]
  change tailInclusion d ((2 * (‖y‖ ^ 2 + 1)⁻¹) • y) 0 +
    (δ * (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹) * poleAxis d 0 = _
  rw [tailInclusion_zero, poleAxis_zero, zero_add, mul_one]

theorem tail_chartVector (d : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    tailProjection d (chartVector d δ y) = (2 * (‖y‖ ^ 2 + 1)⁻¹) • y := by
  rw [chartVector_eq, map_add, tailProjection_tailInclusion, map_smul, tailProjection_poleAxis,
    smul_zero, add_zero]

theorem norm_chartVector (d : ℕ) {δ : ℝ} (hδ : δ ^ 2 = 1) (y : EuclideanSpace ℝ (Fin d)) :
    ‖chartVector d δ y‖ = 1 := by
  refine norm_eq_one_of_sq ?_
  have h : (‖y‖ ^ 2 + 1) ≠ 0 := by positivity
  rw [chartVector_eq, norm_sq_tail_add_pole, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  rw [hδ]
  ring

theorem contDiff_chartVector (d : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (chartVector d δ) := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  refine ((h.add contDiff_const).inv fun y => by positivity).smul ?_
  exact ((tailInclusion d).contDiff.const_smul (2 : ℝ)).add
    ((contDiff_const.mul (h.sub contDiff_const)).smul contDiff_const)

def chartPointSphere (δ : ℝ) (hδ : δ ^ 2 = 1) (y : EuclideanSpace ℝ (Fin (m + 2))) :
    HandleSphere (m + 3) :=
  ⟨chartVector (m + 2) δ y, mem_sphere_zero_iff_norm.2 (norm_chartVector _ hδ y)⟩

theorem contMDiff_chartPointSphere (δ : ℝ) (hδ : δ ^ 2 = 1) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 2))) (𝓡 (m + 2)) ∞
      (chartPointSphere (m := m) δ hδ) :=
  (contDiff_chartVector (m + 2) δ).contMDiff.codRestrict_sphere
    fun y => mem_sphere_zero_iff_norm.2 (norm_chartVector _ hδ y)

theorem chart_inverse_left (d : ℕ) {δ : ℝ} (hδ : δ ^ 2 = 1) (y : EuclideanSpace ℝ (Fin d)) :
    (1 - δ * chartVector d δ y 0)⁻¹ • tailProjection d (chartVector d δ y) = y := by
  have h : (‖y‖ ^ 2 + 1) ≠ 0 := by positivity
  have h1 : 1 - δ * chartVector d δ y 0 = 2 * (‖y‖ ^ 2 + 1)⁻¹ := by
    rw [chartVector_zero, show δ * (δ * (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹) =
      δ ^ 2 * ((‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹) by ring, hδ]
    field_simp
    ring
  rw [h1, tail_chartVector, inv_smul_smul₀ (mul_ne_zero two_ne_zero (inv_ne_zero h))]

theorem chart_inverse_right (d : ℕ) {δ : ℝ} (hδ : δ ^ 2 = 1) (s : HandleSphere (d + 1))
    (hs : δ * s.1 0 ≠ 1) :
    chartVector d δ ((1 - δ * s.1 0)⁻¹ • tailProjection d s.1) = s.1 := by
  have h1 : 1 - δ * s.1 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set y := (1 - δ * s.1 0)⁻¹ • tailProjection d s.1 with hy
  have hn : ‖y‖ ^ 2 = (1 + δ * s.1 0) * (1 - δ * s.1 0)⁻¹ := by
    have h2 : ‖tailProjection d s.1‖ ^ 2 = (1 + δ * s.1 0) * (1 - δ * s.1 0) := by
      have := sphere_coords d s
      linear_combination this + s.1 0 ^ 2 * hδ
    rw [hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h2]
    field_simp
  have h3 : ‖y‖ ^ 2 + 1 = 2 * (1 - δ * s.1 0)⁻¹ := by
    rw [hn]
    field_simp
    ring
  have h4 : ‖y‖ ^ 2 - 1 = 2 * (δ * s.1 0) * (1 - δ * s.1 0)⁻¹ := by
    rw [hn]
    field_simp
    ring
  have h5 : (2 * (‖y‖ ^ 2 + 1)⁻¹) • y = tailProjection d s.1 := by
    rw [h3, hy, smul_smul,
      show 2 * (2 * (1 - δ * s.1 0)⁻¹)⁻¹ * (1 - δ * s.1 0)⁻¹ = 1 by field_simp, one_smul]
  have h6 : δ * (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹ = s.1 0 := by
    rw [h3, h4]
    field_simp
    linear_combination s.1 0 * hδ
  rw [chartVector_eq, h5, h6, tail_add_pole]

def sphereStereo (δ : ℝ) (hδ : δ ^ 2 = 1) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 2))) (𝓡 (m + 2))
      (EuclideanSpace ℝ (Fin (m + 2))) (HandleSphere (m + 3)) ∞ where
  toFun := chartPointSphere δ hδ
  invFun := fun s => (1 - δ * s.1 0)⁻¹ • tailProjection (m + 2) s.1
  source := univ
  target := {s | δ * s.1 0 ≠ 1}
  map_source' := fun y _ h => by
    have h0 : δ * chartVector (m + 2) δ y 0 = 1 := h
    have h1 : (‖y‖ ^ 2 + 1) ≠ 0 := by positivity
    rw [chartVector_zero, show δ * (δ * (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹) =
      δ ^ 2 * ((‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹) by ring, hδ, one_mul,
      mul_inv_eq_one₀ h1] at h0
    linarith
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun y _ => chart_inverse_left (m + 2) hδ y
  right_inv' := fun s hs => Subtype.ext (chart_inverse_right (m + 2) hδ s hs)
  open_source := isOpen_univ
  open_target := by
    have h : Continuous fun s : HandleSphere (m + 3) => δ * s.1 0 :=
      continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
    exact isOpen_ne.preimage h
  contMDiffOn_toFun := (contMDiff_chartPointSphere δ hδ).contMDiffOn
  contMDiffOn_invFun := by
    have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin (m + 3)) => 1 - δ * v 0 :=
      contDiff_const.sub (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0))
    have h1 : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (m + 3)) =>
        (1 - δ * v 0)⁻¹ • tailProjection (m + 2) v) {v | 1 - δ * v 0 ≠ 0} :=
      (h0.contDiffOn.inv fun v hv => hv).smul (tailProjection (m + 2)).contDiff.contDiffOn
    refine h1.contMDiffOn.comp (contMDiff_coe_sphere (m := ∞)).contMDiffOn fun s hs => ?_
    exact sub_ne_zero.2 (Ne.symm hs)

def dilateVector (d : ℕ) (l : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (l ^ 2 * (1 - v 0) + (1 + v 0))⁻¹ • (tailInclusion d ((2 * l) • tailProjection d v) +
    ((1 + v 0) - l ^ 2 * (1 - v 0)) • poleAxis d)

theorem dilate_den_pos (d : ℕ) {l : ℝ} (hl : 0 < l) (s : HandleSphere (d + 1)) :
    0 < l ^ 2 * (1 - s.1 0) + (1 + s.1 0) := by
  obtain ⟨h1, h2⟩ := sphere_zero_mem d s
  have h3 : 0 < l ^ 2 := pow_pos hl 2
  rcases lt_or_ge (-1) (s.1 0) with h | h
  · nlinarith
  · have h4 : s.1 0 = -1 := le_antisymm h h1
    rw [h4]
    nlinarith

theorem dilateVector_zero (d : ℕ) (l : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    dilateVector d l v 0 =
      (l ^ 2 * (1 - v 0) + (1 + v 0))⁻¹ * ((1 + v 0) - l ^ 2 * (1 - v 0)) := by
  change (l ^ 2 * (1 - v 0) + (1 + v 0))⁻¹ *
    (tailInclusion d ((2 * l) • tailProjection d v) 0 +
      ((1 + v 0) - l ^ 2 * (1 - v 0)) * poleAxis d 0) = _
  rw [tailInclusion_zero, poleAxis_zero, zero_add, mul_one]

theorem tail_dilateVector (d : ℕ) (l : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    tailProjection d (dilateVector d l v) =
      ((l ^ 2 * (1 - v 0) + (1 + v 0))⁻¹ * (2 * l)) • tailProjection d v := by
  rw [dilateVector, map_smul, map_add, tailProjection_tailInclusion, map_smul,
    tailProjection_poleAxis, smul_zero, add_zero, smul_smul]

theorem norm_dilateVector (d : ℕ) {l : ℝ} (hl : 0 < l) (s : HandleSphere (d + 1)) :
    ‖dilateVector d l s.1‖ = 1 := by
  refine norm_eq_one_of_sq ?_
  have h := (dilate_den_pos d hl s).ne'
  have h1 : ‖tailProjection d s.1‖ ^ 2 = (1 - s.1 0) * (1 + s.1 0) := by
    linear_combination sphere_coords d s
  rw [dilateVector, norm_smul, mul_pow, norm_sq_tail_add_pole, norm_smul, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h1, inv_pow,
    inv_mul_eq_one₀ (pow_ne_zero 2 h)]
  ring

def dilate (l : ℝ) (hl : 0 < l) (s : HandleSphere (m + 3)) : HandleSphere (m + 3) :=
  ⟨dilateVector (m + 2) l s.1, mem_sphere_zero_iff_norm.2 (norm_dilateVector _ hl s)⟩

theorem contMDiff_dilate (l : ℝ) (hl : 0 < l) :
    ContMDiff (𝓡 (m + 2)) (𝓡 (m + 2)) ∞ (dilate (m := m) l hl) := by
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin (m + 3)) => v 0 :=
    (contDiff_euclidean.1 contDiff_id 0)
  have hD : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin (m + 3)) =>
      l ^ 2 * (1 - v 0) + (1 + v 0) :=
    (contDiff_const.mul (contDiff_const.sub h0)).add (contDiff_const.add h0)
  have h1 : ContDiffOn ℝ ∞ (dilateVector (m + 2) l)
      {v | l ^ 2 * (1 - v 0) + (1 + v 0) ≠ 0} := by
    refine (hD.contDiffOn.inv fun v hv => hv).smul (ContDiff.contDiffOn ?_)
    exact ((tailInclusion (m + 2)).contDiff.comp
      ((tailProjection (m + 2)).contDiff.const_smul (2 * l))).add
      (((contDiff_const.add h0).sub (contDiff_const.mul (contDiff_const.sub h0))).smul
        contDiff_const)
  have h2 : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 3))) ∞
      fun s : HandleSphere (m + 3) => dilateVector (m + 2) l s.1 := by
    refine contMDiffOn_univ.1 (h1.contMDiffOn.comp (contMDiff_coe_sphere (m := ∞)).contMDiffOn
      fun s _ => ?_)
    exact (dilate_den_pos (m + 2) hl s).ne'
  exact h2.codRestrict_sphere fun s => mem_sphere_zero_iff_norm.2 (norm_dilateVector _ hl s)

theorem dilate_inv_dilate (l : ℝ) (hl : 0 < l) (s : HandleSphere (m + 3)) :
    dilate l⁻¹ (inv_pos.2 hl) (dilate l hl s) = s := by
  refine Subtype.ext ?_
  have hD := (dilate_den_pos (m + 2) hl s).ne'
  set D := l ^ 2 * (1 - s.1 0) + (1 + s.1 0) with hDdef
  have hl0 := hl.ne'
  have h0 : (dilate l hl s).1 0 = D⁻¹ * ((1 + s.1 0) - l ^ 2 * (1 - s.1 0)) :=
    dilateVector_zero _ _ _
  have ht : tailProjection (m + 2) (dilate l hl s).1 =
      (D⁻¹ * (2 * l)) • tailProjection (m + 2) s.1 := tail_dilateVector _ _ _
  have hD' : l⁻¹ ^ 2 * (1 - (dilate l hl s).1 0) + (1 + (dilate l hl s).1 0) = 4 * D⁻¹ := by
    rw [h0]
    field_simp
    rw [hDdef]
    ring
  have hN : (1 + (dilate l hl s).1 0) - l⁻¹ ^ 2 * (1 - (dilate l hl s).1 0) =
      4 * D⁻¹ * s.1 0 := by
    rw [h0]
    field_simp
    rw [hDdef]
    ring
  change dilateVector (m + 2) l⁻¹ (dilate l hl s).1 = s.1
  rw [dilateVector, hD', hN, ht, smul_smul,
    show 2 * l⁻¹ * (D⁻¹ * (2 * l)) = 4 * D⁻¹ by
      field_simp
      ring]
  have h4 : 4 * D⁻¹ ≠ 0 := mul_ne_zero four_ne_zero (inv_ne_zero hD)
  rw [map_smul, mul_smul (4 * D⁻¹) (s.1 0), ← smul_add, inv_smul_smul₀ h4, tail_add_pole]

theorem dilate_chartPointSphere (l : ℝ) (hl : 0 < l) (x : EuclideanSpace ℝ (Fin (m + 2)))
    (h1 : (-1 : ℝ) ^ 2 = 1) :
    dilate l hl (chartPointSphere (-1) h1 x) = chartPointSphere (-1) h1 (l • x) := by
  refine Subtype.ext ?_
  change dilateVector (m + 2) l (chartVector (m + 2) (-1) x) = chartVector (m + 2) (-1) (l • x)
  have h : (‖x‖ ^ 2 + 1) ≠ 0 := by positivity
  have hn : ‖l • x‖ ^ 2 = l ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h' : l ^ 2 * ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  have hD : l ^ 2 * (1 - chartVector (m + 2) (-1) x 0) + (1 + chartVector (m + 2) (-1) x 0) =
      2 * (l ^ 2 * ‖x‖ ^ 2 + 1) * (‖x‖ ^ 2 + 1)⁻¹ := by
    rw [chartVector_zero]
    field_simp
    ring
  have hN : (1 + chartVector (m + 2) (-1) x 0) - l ^ 2 * (1 - chartVector (m + 2) (-1) x 0) =
      2 * (1 - l ^ 2 * ‖x‖ ^ 2) * (‖x‖ ^ 2 + 1)⁻¹ := by
    rw [chartVector_zero]
    field_simp
    ring
  rw [dilateVector, hD, hN, tail_chartVector, chartVector_eq (m + 2) (-1) (l • x), hn, smul_add,
    ← map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 2
    field_simp
  · congr 1
    field_simp
    ring

theorem homotopic_dilate (l : ℝ) (hl : 0 < l) :
    (ContinuousMap.id (HandleSphere (m + 3))).Homotopic
      ⟨dilate l hl, (contMDiff_dilate l hl).continuous⟩ := by
  have hpos (t : I) : 0 < (1 - (t : ℝ)) + (t : ℝ) * l := by
    rcases t.2.1.lt_or_eq with h | h
    · have := mul_pos h hl
      linarith [t.2.2]
    · rw [← h]
      norm_num
  have h0 : Continuous fun p : I × HandleSphere (m + 3) => p.2.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
  have hlc : Continuous fun p : I × HandleSphere (m + 3) =>
      (1 - (p.1 : ℝ)) + (p.1 : ℝ) * l := by
    have : Continuous fun p : I × HandleSphere (m + 3) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (continuous_const.sub this).add (this.mul continuous_const)
  have hc : Continuous fun p : I × HandleSphere (m + 3) => dilate (_ : ℝ) (hpos p.1) p.2 := by
    refine Continuous.subtype_mk ?_ _
    unfold dilateVector
    refine Continuous.smul (Continuous.inv₀ (((hlc.pow 2).mul (continuous_const.sub h0)).add
      (continuous_const.add h0)) fun p => (dilate_den_pos (m + 2) (hpos p.1) p.2).ne') ?_
    refine ((tailInclusion (m + 2)).continuous.comp ((continuous_const.mul hlc).smul
      ((tailProjection (m + 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).add ?_
    exact ((continuous_const.add h0).sub
      ((hlc.pow 2).mul (continuous_const.sub h0))).smul continuous_const
  refine ⟨⟨⟨_, hc⟩, fun s => Subtype.ext ?_, fun s => Subtype.ext ?_⟩⟩
  · change dilateVector (m + 2) ((1 - (0 : ℝ)) + (0 : ℝ) * l) s.1 = s.1
    have h : (1 - s.1 0) + (1 + s.1 0) = 2 := by ring
    rw [sub_zero, zero_mul, add_zero, dilateVector, one_pow, one_mul, h, mul_one,
      show (1 + s.1 0) - (1 - s.1 0) = 2 * s.1 0 by ring, map_smul, mul_smul (2 : ℝ), ← smul_add,
      inv_smul_smul₀ two_ne_zero, tail_add_pole]
  · change dilateVector (m + 2) ((1 - (1 : ℝ)) + (1 : ℝ) * l) s.1 = dilateVector (m + 2) l s.1
    rw [sub_self, zero_add, one_mul]

def capHeight (R : ℝ) : ℝ := (1 - R ^ 2) / (1 + R ^ 2)

theorem capHeight_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : capHeight b < capHeight a := by
  have h : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  unfold capHeight
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem capHeight_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : capHeight b ≤ capHeight a := by
  rcases hab.lt_or_eq with h | h
  · exact (capHeight_lt ha h).le
  · rw [h]

theorem neg_one_lt_capHeight (R : ℝ) : -1 < capHeight R := by
  unfold capHeight
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem chartPointSphere_zero (x : EuclideanSpace ℝ (Fin (m + 2))) (h1 : (-1 : ℝ) ^ 2 = 1) :
    (chartPointSphere (-1) h1 x).1 0 = capHeight ‖x‖ := by
  change chartVector (m + 2) (-1) x 0 = _
  rw [chartVector_zero, capHeight, div_eq_mul_inv, add_comm (‖x‖ ^ 2) 1]
  ring

theorem exists_chartPointSphere_eq (h1 : (-1 : ℝ) ^ 2 = 1) {s : HandleSphere (m + 3)}
    (hs : -1 < s.1 0) : ∃ x, chartPointSphere (-1) h1 x = s := by
  refine ⟨_, Subtype.ext (chart_inverse_right (m + 2) h1 s fun h => ?_)⟩
  linarith

def foldVector (d : ℕ) (δ : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  tailInclusion d (tailProjection d v) + (δ * |v 0|) • poleAxis d

theorem foldVector_zero (d : ℕ) (δ : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    foldVector d δ v 0 = δ * |v 0| := by
  change tailInclusion d (tailProjection d v) 0 + (δ * |v 0|) * poleAxis d 0 = _
  rw [tailInclusion_zero, poleAxis_zero, zero_add, mul_one]

theorem norm_foldVector (d : ℕ) {δ : ℝ} (hδ : δ ^ 2 = 1) (s : HandleSphere (d + 1)) :
    ‖foldVector d δ s.1‖ = 1 := by
  refine norm_eq_one_of_sq ?_
  rw [foldVector, norm_sq_tail_add_pole, mul_pow, sq_abs, hδ, one_mul, sphere_coords]

def fold (δ : ℝ) (hδ : δ ^ 2 = 1) : C(HandleSphere (m + 3), HandleSphere (m + 3)) :=
  ⟨fun s => ⟨foldVector (m + 2) δ s.1,
      mem_sphere_zero_iff_norm.2 (norm_foldVector _ hδ s)⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold foldVector
    refine ((tailInclusion (m + 2)).continuous.comp
      ((tailProjection (m + 2)).continuous.comp continuous_subtype_val)).add ?_
    exact (continuous_const.mul
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).abs).smul continuous_const⟩

def capRetraction (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : δ ^ 2 = 1) :
    C(HandleSphere (m + 3), HandleSphere (m + 3)) :=
  (⟨dilate R hR, (contMDiff_dilate R hR).continuous⟩ : C(_, _)).comp
    ((fold δ hδ).comp ⟨dilate R⁻¹ (inv_pos.2 hR), (contMDiff_dilate _ _).continuous⟩)

theorem dilate_dilate_inv (R : ℝ) (hR : 0 < R) (s : HandleSphere (m + 3)) :
    dilate R hR (dilate R⁻¹ (inv_pos.2 hR) s) = s := by
  have h := dilate_inv_dilate R⁻¹ (inv_pos.2 hR) s
  simp only [inv_inv] at h
  exact h

theorem dilate_inv_zero (R : ℝ) (hR : 0 < R) (s : HandleSphere (m + 3)) :
    ∃ c > 0, (dilate R⁻¹ (inv_pos.2 hR) s).1 0 = c * (s.1 0 - capHeight R) := by
  have hD := dilate_den_pos (m + 2) (inv_pos.2 hR) s
  refine ⟨(R⁻¹ ^ 2 * (1 - s.1 0) + (1 + s.1 0))⁻¹ * ((1 + R ^ 2) / R ^ 2),
    mul_pos (inv_pos.2 hD) (by positivity), ?_⟩
  change dilateVector (m + 2) R⁻¹ s.1 0 = _
  rw [dilateVector_zero, mul_assoc]
  congr 1
  have h : (1 + R ^ 2) ≠ 0 := by positivity
  have hR0 := hR.ne'
  unfold capHeight
  field_simp
  ring

theorem capRetraction_eq_self (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : δ ^ 2 = 1)
    (s : HandleSphere (m + 3)) (hs : 0 ≤ δ * (s.1 0 - capHeight R)) :
    capRetraction R hR δ hδ s = s := by
  change dilate R hR (fold δ hδ (dilate R⁻¹ (inv_pos.2 hR) s)) = s
  set w := dilate R⁻¹ (inv_pos.2 hR) s with hw
  have h : fold δ hδ w = w := by
    obtain ⟨c, hc, h0⟩ := dilate_inv_zero R hR s
    rw [← hw] at h0
    have h1 : 0 ≤ δ * w.1 0 := by
      rw [h0, mul_left_comm]
      exact mul_nonneg hc.le hs
    have h2 : δ * |w.1 0| = w.1 0 := by
      rcases sq_eq_one_iff.1 hδ with h | h
      · rw [h, one_mul] at h1
        rw [h, one_mul, abs_of_nonneg h1]
      · rw [h, neg_one_mul, neg_nonneg] at h1
        rw [h, neg_one_mul, abs_of_nonpos h1, neg_neg]
    refine Subtype.ext ?_
    change foldVector (m + 2) δ w.1 = w.1
    rw [foldVector, h2, tail_add_pole]
  rw [h, hw, dilate_dilate_inv]

theorem capRetraction_mem (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : δ ^ 2 = 1)
    (s : HandleSphere (m + 3)) : 0 ≤ δ * ((capRetraction R hR δ hδ s).1 0 - capHeight R) := by
  set w := capRetraction R hR δ hδ s with hw
  obtain ⟨c, hc, h0⟩ := dilate_inv_zero R hR w
  have h : dilate R⁻¹ (inv_pos.2 hR) w = fold δ hδ (dilate R⁻¹ (inv_pos.2 hR) s) := by
    rw [hw]
    exact dilate_inv_dilate R hR _
  rw [h] at h0
  change foldVector (m + 2) δ _ 0 = _ at h0
  rw [foldVector_zero] at h0
  have h1 : 0 ≤ c * (δ * (w.1 0 - capHeight R)) := by
    rw [mul_left_comm, ← h0, ← mul_assoc, ← sq, hδ, one_mul]
    exact abs_nonneg _
  exact nonneg_of_mul_nonneg_right h1 hc

end Novikov.HomotopySphere.EvenSurgery
