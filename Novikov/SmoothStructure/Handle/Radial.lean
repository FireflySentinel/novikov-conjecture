module

public import Novikov.SmoothStructure.Basic

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric
open scoped unitInterval

namespace Novikov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}

section Alexander

variable (hD : ∀ x ∈ D, ∀ s : ℝ, 0 ≤ s → s • x ∈ D) (f : D ≃ₜ D)

def alexanderMap (s : I) (x : D) : D :=
  if _h : (s : ℝ) = 0 then x
  else ⟨(s : ℝ) • (f ⟨(s : ℝ)⁻¹ • (x : E), hD x x.2 _ (inv_nonneg.2 s.2.1)⟩ : E),
    hD _ (f _).2 _ s.2.1⟩

theorem alexanderMap_inverse (s : I) (x : D) :
    alexanderMap hD f.symm s (alexanderMap hD f s x) = x := by
  unfold alexanderMap
  split_ifs with h
  · rfl
  · refine Subtype.ext ?_
    have e : (⟨(s : ℝ)⁻¹ • ((s : ℝ) • (f ⟨(s : ℝ)⁻¹ • (x : E),
          hD x x.2 _ (inv_nonneg.2 s.2.1)⟩ : E)),
        hD _ (hD _ (f _).2 _ s.2.1) _ (inv_nonneg.2 s.2.1)⟩ : D)
        = f ⟨(s : ℝ)⁻¹ • (x : E), hD x x.2 _ (inv_nonneg.2 s.2.1)⟩ :=
      Subtype.ext (inv_smul_smul₀ h _)
    change (s : ℝ) • (f.symm _ : E) = x
    rw [e, f.symm_apply_apply]
    exact smul_inv_smul₀ h _

theorem continuous_alexanderMap {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) :
    Continuous fun z : I × D => alexanderMap hD f z.1 z.2 := by
  have C0 : ∀ _ : D, 0 ≤ C := fun x => dist_nonneg.trans (hC x)
  have bound : ∀ (s : I) (x : D), dist (alexanderMap hD f s x : E) x ≤ s * C := by
    intro s x
    unfold alexanderMap
    split_ifs with h
    · rw [h, zero_mul, dist_self]
    · change dist ((s : ℝ) • (f _ : E)) x ≤ _
      have e : (x : E) = (s : ℝ) • ((s : ℝ)⁻¹ • (x : E)) := (smul_inv_smul₀ h _).symm
      conv_lhs => arg 2; rw [e]
      rw [dist_smul₀, Real.norm_of_nonneg s.2.1]
      exact mul_le_mul_of_nonneg_left (hC _) s.2.1
  refine continuous_induced_rng.2 ?_
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have c1 : Continuous fun z : I × D => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun z : I × D => (z.2 : E) := continuous_subtype_val.comp continuous_snd
  by_cases h : (z₀.1 : ℝ) = 0
  · have v : (alexanderMap hD f z₀.1 z₀.2 : E) = z₀.2 := by
      unfold alexanderMap
      rw [dite_eq_left h]
    have lim : Tendsto (fun z : I × D => dist (z.2 : E) z₀.2 + (z.1 : ℝ) * C) (𝓝 z₀) (𝓝 0) := by
      have := ((c2.tendsto z₀).dist tendsto_const_nhds (b := (z₀.2 : E))).add
        ((c1.tendsto z₀).mul_const C)
      rwa [dist_self, h, zero_mul, add_zero] at this
    change Tendsto (fun z : I × D => (alexanderMap hD f z.1 z.2 : E)) (𝓝 z₀)
      (𝓝 (alexanderMap hD f z₀.1 z₀.2 : E))
    rw [v]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) lim)
    refine (dist_triangle _ (z.2 : E) _).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (bound z.1 z.2)
  · have ev : ∀ᶠ z : I × D in 𝓝 z₀, (z.1 : ℝ) ≠ 0 := c1.continuousAt.eventually_ne h
    have g : ContinuousOn (fun z : I × D => (z.1 : ℝ) • (f ⟨(z.1 : ℝ)⁻¹ • (z.2 : E),
        hD z.2 z.2.2 _ (inv_nonneg.2 z.1.2.1)⟩ : E)) {z : I × D | (z.1 : ℝ) ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have s0 : Continuous fun z : {z : I × D | (z.1 : ℝ) ≠ 0} => (z.1.1 : ℝ) :=
        c1.comp continuous_subtype_val
      have inner : Continuous fun z : {z : I × D | (z.1 : ℝ) ≠ 0} =>
          (⟨(z.1.1 : ℝ)⁻¹ • (z.1.2 : E), hD z.1.2 z.1.2.2 _ (inv_nonneg.2 z.1.1.2.1)⟩ : D) :=
        Continuous.subtype_mk ((s0.inv₀ fun z => z.2).smul (c2.comp continuous_subtype_val)) _
      exact s0.smul (continuous_subtype_val.comp (f.continuous.comp inner))
    refine (g.continuousAt ?_).congr (ev.mono fun z hz => ?_)
    · exact (isOpen_ne_fun c1 continuous_const).mem_nhds h
    · change _ = (alexanderMap hD f z.1 z.2 : E)
      unfold alexanderMap
      split_ifs with h'
      · exact absurd h' hz
      · rfl

def alexander {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) : Isotopy D D where
  toFun z := (z.1, alexanderMap hD f z.1 z.2)
  invFun z := (z.1, alexanderMap hD f.symm z.1 z.2)
  left_inv z := Prod.ext rfl (alexanderMap_inverse hD f z.1 z.2)
  right_inv z := Prod.ext rfl (by
    have := alexanderMap_inverse hD f.symm z.1 z.2
    rwa [f.symm_symm] at this)
  continuous_toFun := continuous_fst.prodMk (continuous_alexanderMap hD f hC)
  continuous_invFun := continuous_fst.prodMk (continuous_alexanderMap hD f.symm (C := C) fun x => by
    have h := hC (f.symm x)
    rwa [f.apply_symm_apply, dist_comm] at h)
  fst_apply _ := rfl

theorem alexander_slice_zero {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) :
    (alexander hD f hC).slice 0 = Homeomorph.refl D := by
  refine Homeomorph.ext fun x => ?_
  change alexanderMap hD f 0 x = x
  unfold alexanderMap
  rw [dite_eq_left (show ((0 : I) : ℝ) = 0 from rfl)]

theorem alexander_slice_one {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) :
    (alexander hD f hC).slice 1 = f := by
  refine Homeomorph.ext fun x => ?_
  change alexanderMap hD f 1 x = f x
  unfold alexanderMap
  rw [dite_eq_right (show ((1 : I) : ℝ) ≠ 0 from one_ne_zero)]
  refine Subtype.ext ?_
  have e : (⟨((1 : I) : ℝ)⁻¹ • (x : E), hD x x.2 _ (inv_nonneg.2 (1 : I).2.1)⟩ : D) = x :=
    Subtype.ext (by simp)
  change ((1 : I) : ℝ) • (f _ : E) = f x
  rw [e]
  exact one_smul ℝ _

theorem alexander_slice_fix {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) (s : I) (x : D)
    (h : ∀ y : D, (s : ℝ) • (y : E) = x → f y = y) : (alexander hD f hC).slice s x = x := by
  change alexanderMap hD f s x = x
  unfold alexanderMap
  split_ifs with hs
  · rfl
  · refine Subtype.ext ?_
    have e := h ⟨(s : ℝ)⁻¹ • (x : E), hD x x.2 _ (inv_nonneg.2 s.2.1)⟩ (smul_inv_smul₀ hs _)
    change (s : ℝ) • (f _ : E) = x
    rw [e]
    exact smul_inv_smul₀ hs _

end Alexander

def compressRatio (d t : ℝ) : ℝ := if t ≤ d / 2 then 1 else d / t - d ^ 2 / (4 * t ^ 2)

def expandRatio (d u : ℝ) : ℝ := if u ≤ d / 2 then 1 else d ^ 2 / (4 * u * (d - u))

def ballCompress (d : ℝ) (x : E) : E := compressRatio d ‖x‖ • x

def expand (d : ℝ) (y : E) : E := expandRatio d ‖y‖ • y

variable {d : ℝ}

theorem compressRatio_pos (hd : 0 < d) (t : ℝ) : 0 < compressRatio d t := by
  unfold compressRatio
  split_ifs with h
  · exact one_pos
  · have ht : 0 < t := lt_trans (half_pos hd) (not_le.1 h)
    have e : d / t - d ^ 2 / (4 * t ^ 2) = d * (4 * t - d) / (4 * t ^ 2) := by
      field_simp
    rw [e]
    have : 0 < 4 * t - d := by linarith [not_le.1 h]
    positivity

theorem norm_compress_of_le {x : E} (h : ‖x‖ ≤ d / 2) : ballCompress d x = x := by
  unfold ballCompress compressRatio
  rw [ite_eq_left h, one_smul]

theorem norm_compress_of_lt (hd : 0 < d) {x : E} (h : d / 2 < ‖x‖) :
    ‖ballCompress d x‖ = d - d ^ 2 / (4 * ‖x‖) := by
  have ht : 0 < ‖x‖ := lt_trans (half_pos hd) h
  unfold ballCompress
  rw [norm_smul, Real.norm_of_nonneg (compressRatio_pos hd _).le]
  unfold compressRatio
  rw [ite_eq_right (not_le.2 h)]
  field_simp

theorem norm_compress_lt (hd : 0 < d) (x : E) : ‖ballCompress d x‖ < d := by
  rcases le_or_gt ‖x‖ (d / 2) with h | h
  · rw [norm_compress_of_le h]
    linarith
  · rw [norm_compress_of_lt hd h]
    have : 0 < d ^ 2 / (4 * ‖x‖) := by
      have : 0 < ‖x‖ := lt_trans (half_pos hd) h
      positivity
    linarith

theorem half_lt_norm_compress (hd : 0 < d) {x : E} (h : d / 2 < ‖x‖) :
    d / 2 < ‖ballCompress d x‖ := by
  have ht : 0 < ‖x‖ := lt_trans (half_pos hd) h
  rw [norm_compress_of_lt hd h]
  have : d ^ 2 / (4 * ‖x‖) < d / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

theorem expand_compress (hd : 0 < d) (x : E) : expand d (ballCompress d x) = x := by
  rcases le_or_gt ‖x‖ (d / 2) with h | h
  · rw [norm_compress_of_le h]
    unfold expand expandRatio
    rw [ite_eq_left h, one_smul]
  · have ht : 0 < ‖x‖ := lt_trans (half_pos hd) h
    have h1 := half_lt_norm_compress hd h
    unfold expand expandRatio
    rw [ite_eq_right (not_le.2 h1), norm_compress_of_lt hd h]
    unfold ballCompress compressRatio
    rw [ite_eq_right (not_le.2 h), smul_smul]
    have : d ^ 2 / (4 * (d - d ^ 2 / (4 * ‖x‖)) * (d - (d - d ^ 2 / (4 * ‖x‖))))
        * (d / ‖x‖ - d ^ 2 / (4 * ‖x‖ ^ 2)) = 1 := by
      have e1 : d - (d - d ^ 2 / (4 * ‖x‖)) = d ^ 2 / (4 * ‖x‖) := by ring
      have e2 : d / ‖x‖ - d ^ 2 / (4 * ‖x‖ ^ 2) = (d - d ^ 2 / (4 * ‖x‖)) / ‖x‖ := by
        field_simp
      have e3 : d - d ^ 2 / (4 * ‖x‖) ≠ 0 := by
        have := half_lt_norm_compress hd h
        rw [norm_compress_of_lt hd h] at this
        exact (lt_trans (half_pos hd) this).ne'
      rw [e1, e2]
      have d0 := hd.ne'
      have t0 := ht.ne'
      have e4 : 4 * ‖x‖ - d ≠ 0 := by linarith
      have e5 : d - d ^ 2 / (4 * ‖x‖) = d * (4 * ‖x‖ - d) / (4 * ‖x‖) := by
        field_simp
      rw [e5]
      field_simp
    rw [this, one_smul]

theorem compress_expand (hd : 0 < d) {y : E} (hy : ‖y‖ < d) : ballCompress d (expand d y) = y := by
  rcases le_or_gt ‖y‖ (d / 2) with h | h
  · have e : expand d y = y := by
      unfold expand expandRatio
      rw [ite_eq_left h, one_smul]
    rw [e, norm_compress_of_le h]
  · have hu : 0 < ‖y‖ := lt_trans (half_pos hd) h
    have hdu : 0 < d - ‖y‖ := sub_pos.2 hy
    have r0 : 0 < d ^ 2 / (4 * ‖y‖ * (d - ‖y‖)) := by positivity
    have e : expand d y = (d ^ 2 / (4 * ‖y‖ * (d - ‖y‖))) • y := by
      unfold expand expandRatio
      rw [ite_eq_right (not_le.2 h)]
    have n : ‖expand d y‖ = d ^ 2 / (4 * (d - ‖y‖)) := by
      rw [e, norm_smul, Real.norm_of_nonneg r0.le]
      field_simp
    have big : d / 2 < ‖expand d y‖ := by
      rw [n, lt_div_iff₀ (by positivity)]
      nlinarith
    unfold ballCompress compressRatio
    rw [ite_eq_right (not_le.2 big), n, e, smul_smul]
    have : (d / (d ^ 2 / (4 * (d - ‖y‖))) - d ^ 2 / (4 * (d ^ 2 / (4 * (d - ‖y‖))) ^ 2))
        * (d ^ 2 / (4 * ‖y‖ * (d - ‖y‖))) = 1 := by
      have d0 := hd.ne'
      have u0 := hu.ne'
      have du := hdu.ne'
      field_simp
      ring
    rw [this, one_smul]

theorem continuous_compressRatio (hd : 0 < d) : Continuous (compressRatio d) := by
  unfold compressRatio
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ fun t ht => ?_
  · have pos : ∀ t ∈ {t : ℝ | d / 2 ≤ t}, t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le (half_pos hd) ht).ne'
    refine (continuousOn_const.div continuousOn_id pos).sub (continuousOn_const.div
      (continuousOn_const.mul (continuousOn_id.pow 2)) fun t ht => ?_)
    exact mul_ne_zero four_ne_zero (pow_ne_zero 2 (pos t ht))
  · have d0 := hd.ne'
    rw [ht]
    field_simp
    ring

theorem continuous_compress (hd : 0 < d) : Continuous (ballCompress d : E → E) :=
  ((continuous_compressRatio hd).comp continuous_norm).smul continuous_id

theorem continuousOn_expand (hd : 0 < d) : ContinuousOn (expand d : E → E) (ball 0 d) := by
  have h : ContinuousOn (expandRatio d) (Iio d) := by
    unfold expandRatio
    refine ContinuousOn.if (fun t ht => ?_) continuousOn_const ?_
    · have e : t = d / 2 := by
        have := frontier_le_subset_eq continuous_id continuous_const ht.2
        exact this
      rw [e]
      have d0 := hd.ne'
      field_simp
      ring
    · have pos : ∀ u ∈ Iio d ∩ closure {a : ℝ | ¬a ≤ d / 2}, 4 * u * (d - u) ≠ 0 := by
        intro u hu
        have h1 : d / 2 ≤ u := by
          refine closure_minimal (t := Ici (d / 2)) (fun a ha => ?_) isClosed_Ici hu.2
          exact (not_le.1 ha).le
        exact mul_ne_zero (mul_ne_zero four_ne_zero (lt_of_lt_of_le (half_pos hd) h1).ne')
          (sub_pos.2 hu.1).ne'
      exact continuousOn_const.div ((continuousOn_const.mul continuousOn_id).mul
        (continuousOn_const.sub continuousOn_id)) pos
  refine (h.comp continuous_norm.continuousOn fun y hy => ?_).smul continuousOn_id
  exact mem_ball_zero_iff.1 hy

theorem dist_compress_le (hd : 0 < d) {C : ℝ} {y z : E} (h : dist z y ≤ C)
    (hy : d + C < ‖y‖) :
    dist (ballCompress d z) (ballCompress d y)
      ≤ d * (2 * C / ‖y‖) + d ^ 2 / 4 * (C / (‖y‖ * (‖y‖ - C))) := by
  have C0 : 0 ≤ C := dist_nonneg.trans h
  have y0 : 0 < ‖y‖ := by linarith
  have nz : |‖z‖ - ‖y‖| ≤ C := (abs_norm_sub_norm_le z y).trans (by rwa [← dist_eq_norm])
  have z1 : ‖y‖ - C ≤ ‖z‖ := by linarith [(abs_le.1 nz).1]
  have zd : d < ‖z‖ := by linarith
  have z0 : 0 < ‖z‖ := by linarith
  have big : ∀ x : E, d < ‖x‖ → ballCompress d x
      = (d - d ^ 2 / (4 * ‖x‖)) • (‖x‖⁻¹ • x) := by
    intro x hx
    have x0 : 0 < ‖x‖ := by linarith
    unfold ballCompress compressRatio
    rw [ite_eq_right (not_le.2 (by linarith)), smul_smul]
    congr 1
    field_simp
  rw [big z zd, big y (by linarith)]
  set cz := d - d ^ 2 / (4 * ‖z‖) with hcz
  set cy := d - d ^ 2 / (4 * ‖y‖) with hcy
  set uz := ‖z‖⁻¹ • z with huz
  set uy := ‖y‖⁻¹ • y with huy
  have nuz : ‖uz‖ = 1 := by
    rw [huz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z0.ne']
  have cy0 : 0 ≤ cy ∧ cy ≤ d := by
    have h1 : d ^ 2 / (4 * ‖y‖) ≤ d := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 0 ≤ d ^ 2 / (4 * ‖y‖) := by positivity
    exact ⟨by linarith, by linarith⟩
  have unit : dist uz uy ≤ 2 * C / ‖y‖ := by
    have e : uz - uy = ‖y‖⁻¹ • (z - y) + (‖z‖⁻¹ - ‖y‖⁻¹) • z := by
      rw [huz, huy, smul_sub, sub_smul]
      abel
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
    have h1 : ‖y‖⁻¹ * ‖z - y‖ ≤ C / ‖y‖ := by
      rw [inv_mul_eq_div]
      gcongr
      rwa [← dist_eq_norm]
    have h2 : |‖z‖⁻¹ - ‖y‖⁻¹| * ‖z‖ ≤ C / ‖y‖ := by
      have e2 : ‖z‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖z‖) / (‖z‖ * ‖y‖) := by
        field_simp
      rw [e2, abs_div, abs_of_pos (mul_pos z0 y0)]
      have e3 : |‖y‖ - ‖z‖| / (‖z‖ * ‖y‖) * ‖z‖ = |‖y‖ - ‖z‖| / ‖y‖ := by
        field_simp
      rw [e3, abs_sub_comm]
      gcongr
    have e4 : 2 * C / ‖y‖ = C / ‖y‖ + C / ‖y‖ := by ring
    rw [e4]
    exact add_le_add h1 h2
  have radial : |cz - cy| ≤ d ^ 2 / 4 * (C / (‖y‖ * (‖y‖ - C))) := by
    have e : cz - cy = d ^ 2 / 4 * ((‖z‖ - ‖y‖) / (‖y‖ * ‖z‖)) := by
      rw [hcz, hcy]
      field_simp
      ring
    have yC : 0 < ‖y‖ - C := by linarith
    rw [e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ d ^ 2 / 4 by positivity), abs_div,
      abs_of_pos (mul_pos y0 z0)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div₀ C0 nz (mul_pos y0 yC) (mul_le_mul_of_nonneg_left z1 y0.le)
  have e : cz • uz - cy • uy = cy • (uz - uy) + (cz - cy) • uz := by
    module
  rw [dist_eq_norm, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, nuz, mul_one, Real.norm_of_nonneg cy0.1, Real.norm_eq_abs,
    ← dist_eq_norm]
  exact add_le_add (mul_le_mul cy0.2 unit dist_nonneg hd.le) radial

section Compression

variable (hD : ∀ x ∈ D, ∀ s : ℝ, 0 ≤ s → s • x ∈ D) (hd : 0 < d) (f : D ≃ₜ D)

def compressedMap (x : D) : D :=
  if hx : ‖(x : E)‖ < d then
    ⟨ballCompress d (f ⟨expand d (x : E), hD x x.2 _ (by
        unfold expandRatio
        split_ifs with h
        · exact zero_le_one
        · exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
            (norm_nonneg _)) (sub_nonneg.2 hx.le)))⟩ : E),
      hD _ (f _).2 _ (compressRatio_pos hd _).le⟩
  else x

include hd in
theorem compressedMap_inverse (x : D) :
    compressedMap hD hd f.symm (compressedMap hD hd f x) = x := by
  unfold compressedMap
  by_cases h : ‖(x : E)‖ < d
  · rw [dite_eq_left h, dite_eq_left (norm_compress_lt hd _)]
    refine Subtype.ext ?_
    simp only [expand_compress hd, Subtype.coe_eta, f.symm_apply_apply]
    exact compress_expand hd h
  · rw [dite_eq_right h, dite_eq_right h]

theorem continuous_compressedMap {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) :
    Continuous (compressedMap hD hd f) := by
  refine continuous_induced_rng.2 ?_
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have cv : Continuous fun x : D => (x : E) := continuous_subtype_val
  rcases lt_trichotomy ‖(x₀ : E)‖ d with h | h | h
  · have op : IsOpen {x : D | ‖(x : E)‖ < d} := isOpen_lt cv.norm continuous_const
    have g : ContinuousOn (fun x : D => (compressedMap hD hd f x : E)) {x : D | ‖(x : E)‖ < d} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have ex : Continuous fun x : {x : D | ‖(x : E)‖ < d} => expand d ((x : D) : E) :=
        (continuousOn_expand hd).comp_continuous (cv.comp continuous_subtype_val)
          fun x => mem_ball_zero_iff.2 x.2
      have mem : ∀ x : {x : D | ‖(x : E)‖ < d}, expand d ((x : D) : E) ∈ D := by
        intro x
        refine hD _ x.1.2 _ ?_
        unfold expandRatio
        split_ifs
        · exact zero_le_one
        · exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
            (norm_nonneg _)) (sub_nonneg.2 (le_of_lt x.2)))
      have all : Continuous fun x : {x : D | ‖(x : E)‖ < d} =>
          ballCompress d (f ⟨expand d ((x : D) : E), mem x⟩ : E) :=
        (continuous_compress hd).comp (cv.comp (f.continuous.comp (ex.subtype_mk mem)))
      refine all.congr fun x => ?_
      change _ = (compressedMap hD hd f x.1 : E)
      unfold compressedMap
      rw [dite_eq_left (show ‖((x : D) : E)‖ < d from x.2)]
    exact g.continuousAt (op.mem_nhds h)
  · have v : (compressedMap hD hd f x₀ : E) = x₀ := by
      unfold compressedMap
      rw [dite_eq_right (not_lt.2 h.ge)]
    change Tendsto (fun x => (compressedMap hD hd f x : E)) (𝓝 x₀)
      (𝓝 (compressedMap hD hd f x₀ : E))
    rw [v]
    have C0 : 0 ≤ C := dist_nonneg.trans (hC x₀)
    let B : ℝ → ℝ := fun t => d * (2 * C / t) + d ^ 2 / 4 * (C / (t * (t - C)))
    have Bl : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 2 * C / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun t : ℝ => C / (t * (t - C))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ ?_)
        exact tendsto_atTop_add_const_right _ (-C) tendsto_id
      have := (h1.const_mul d).add (h2.const_mul (d ^ 2 / 4))
      simpa only [mul_zero, add_zero] using this
    refine tendsto_iff_dist_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
    have half : (0 : ℝ) < ε / 2 := half_pos hε
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((Bl.eventually_lt_const half).and (eventually_gt_atTop (d + C)))
    set T' := max T d with hT'
    have T'd : d ≤ T' := le_max_right _ _
    set u := ‖ballCompress d (T' • (‖(x₀ : E)‖⁻¹ • (x₀ : E)))‖ with hu
    have nT : ‖T' • (‖(x₀ : E)‖⁻¹ • (x₀ : E))‖ = T' := by
      have : ‖(x₀ : E)‖ ≠ 0 := by
        rw [h]
        exact hd.ne'
      rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this, mul_one,
        Real.norm_of_nonneg (hd.le.trans T'd)]
    have ud : u < d := norm_compress_lt hd _
    have uv : u = d - d ^ 2 / (4 * T') := by
      rw [hu, norm_compress_of_lt hd (by rw [nT]; linarith), nT]
    have near : ∀ᶠ x : D in 𝓝 x₀, max (max u (d - ε / 2)) (d / 2) < ‖(x : E)‖ := by
      refine cv.norm.continuousAt.eventually_const_lt ?_
      change _ < ‖(x₀ : E)‖
      rw [h]
      exact max_lt (max_lt ud (by linarith)) (half_lt_self hd)
    have close : ∀ᶠ x : D in 𝓝 x₀, dist (x : E) x₀ < ε / 2 :=
      (Metric.tendsto_nhds.1 (cv.tendsto x₀)) _ half
    filter_upwards [near, close] with x hx hx'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have key : dist (compressedMap hD hd f x : E) x < ε / 2 := by
      unfold compressedMap
      split_ifs with hlt
      · have x1 : u < ‖(x : E)‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx
        have xh : d / 2 < ‖(x : E)‖ := (le_max_right _ _).trans_lt hx
        set y := expand d (x : E) with hy
        have cy : ballCompress d y = x := compress_expand hd hlt
        have yb : d / 2 < ‖y‖ := by
          refine lt_of_not_ge fun hle => ?_
          have := norm_compress_of_le hle
          rw [cy] at this
          rw [← this] at hle
          exact absurd xh (not_lt.2 hle)
        have yT : T' ≤ ‖y‖ := by
          have e := norm_compress_of_lt hd yb
          rw [cy] at e
          rw [uv, e] at x1
          have y0 : 0 < ‖y‖ := lt_trans (half_pos hd) yb
          have T0 : 0 < T' := lt_of_lt_of_le hd T'd
          have : d ^ 2 / (4 * ‖y‖) < d ^ 2 / (4 * T') := by linarith
          rw [div_lt_div_iff_of_pos_left (pow_pos hd 2) (by positivity) (by positivity)] at this
          linarith
        have hb := hT ‖y‖ ((le_max_left _ _).trans yT)
        have mem : y ∈ D := by
          refine hD _ x.2 _ ?_
          unfold expandRatio
          split_ifs
          · exact zero_le_one
          · exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
              (norm_nonneg _)) (sub_nonneg.2 (le_of_lt hlt)))
        have := dist_compress_le hd (hC ⟨y, mem⟩) hb.2
        dsimp only at this
        rw [cy] at this
        exact this.trans_lt hb.1
      · rw [dist_self]
        exact half
    have := dist_triangle (compressedMap hD hd f x : E) x x₀
    linarith
  · have op : IsOpen {x : D | d < ‖(x : E)‖} := isOpen_lt continuous_const cv.norm
    refine cv.continuousAt.congr ?_
    filter_upwards [op.mem_nhds h] with x hx
    change _ = (compressedMap hD hd f x : E)
    unfold compressedMap
    rw [dite_eq_right (not_lt.2 (le_of_lt (show d < ‖(x : E)‖ from hx)))]

def compressed {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) : D ≃ₜ D where
  toFun := compressedMap hD hd f
  invFun := compressedMap hD hd f.symm
  left_inv := compressedMap_inverse hD hd f
  right_inv x := by
    have := compressedMap_inverse hD hd f.symm x
    rwa [f.symm_symm] at this
  continuous_toFun := continuous_compressedMap hD hd f hC
  continuous_invFun := continuous_compressedMap hD hd f.symm (C := C) fun x => by
    have h := hC (f.symm x)
    rwa [f.apply_symm_apply, dist_comm] at h

theorem compressed_apply_of_le {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) (x : D)
    (hx : ‖(x : E)‖ ≤ d / 2) (hfx : ‖(f x : E)‖ ≤ d / 2) : compressed hD hd f hC x = f x := by
  change compressedMap hD hd f x = f x
  unfold compressedMap
  rw [dite_eq_left (show ‖(x : E)‖ < d by linarith)]
  refine Subtype.ext ?_
  have e : expand d (x : E) = x := by
    unfold expand expandRatio
    rw [ite_eq_left hx, one_smul]
  change ballCompress d (f _ : E) = f x
  simp only [e, Subtype.coe_eta]
  exact norm_compress_of_le hfx

theorem compressed_apply_of_fix {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) (x : D)
    (h : ∀ y : D, ∀ s : ℝ, 0 < s → s ≤ 1 → s • (y : E) = x → f y = y) :
    compressed hD hd f hC x = x := by
  change compressedMap hD hd f x = x
  unfold compressedMap
  split_ifs with hlt
  · refine Subtype.ext ?_
    have mem : expand d (x : E) ∈ D := by
      refine hD _ x.2 _ ?_
      unfold expandRatio
      split_ifs
      · exact zero_le_one
      · exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
          (norm_nonneg _)) (sub_nonneg.2 (le_of_lt hlt)))
    have fe : f ⟨expand d (x : E), mem⟩ = ⟨expand d (x : E), mem⟩ := by
      have c : ballCompress d (expand d (x : E)) = x := compress_expand hd hlt
      refine h _ (compressRatio d ‖expand d (x : E)‖) (compressRatio_pos hd _) ?_ c
      unfold compressRatio
      split_ifs with hle
      · exact le_rfl
      · have t0 : 0 < ‖expand d (x : E)‖ := lt_trans (half_pos hd) (not_le.1 hle)
        have e : d / ‖expand d (x : E)‖ - d ^ 2 / (4 * ‖expand d (x : E)‖ ^ 2)
            = 1 - (2 * ‖expand d (x : E)‖ - d) ^ 2 / (4 * ‖expand d (x : E)‖ ^ 2) := by
          field_simp
          ring
        rw [e]
        have : 0 ≤ (2 * ‖expand d (x : E)‖ - d) ^ 2 / (4 * ‖expand d (x : E)‖ ^ 2) := by
          positivity
        linarith
    change ballCompress d (f _ : E) = x
    rw [fe]
    exact compress_expand hd hlt
  · rfl

theorem norm_compressed_sub_le {C : ℝ} (hC : ∀ x : D, dist (f x : E) x ≤ C) (x : D)
    (hx : d ≤ ‖(x : E)‖) : compressed hD hd f hC x = x := by
  change compressedMap hD hd f x = x
  unfold compressedMap
  rw [dite_eq_right (not_lt.2 hx)]

end Compression

end Novikov
