module

public import Novikov.WallSurgery.Tori.CobordismOfEquivSmooth
public import Novikov.WallSurgery.Tori.CobordismOfEquivRetract
public import Novikov.WallSurgery.Tori.CobordismCover

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

def faceDir (x : y.manifold) : EuclideanSpace ℝ (Fin k) :=
  ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • ((y.map x).1 : EuclideanSpace ℝ (Fin k))

theorem norm_of_faceDepth_lt {x : y.manifold} (h : faceDepth y x < 1) :
    ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1 - faceDepth y x / 2 := by
  obtain ⟨a, rfl, ha⟩ := exists_collar_of_faceDepth_lt y h
  rw [y.collar.map_toFun, norm_collarPoint, ha]

theorem faceDir_collar (a : collarDomain k n ⊤) :
    faceDir y (y.collar.toFun a) = (a.1.1 : EuclideanSpace ℝ (Fin k)) := by
  have h : (a.1.2.2 : ℝ) < 1 := a.2.2
  have h0 : (0 : ℝ) < 1 - (a.1.2.2 : ℝ) / 2 := by linarith
  have e : ((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k)) =
      (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k)) := by
    rw [y.collar.map_toFun]
    rfl
  rw [faceDir, e, norm_smul, mem_sphere_zero_iff_norm.1 a.1.1.2, mul_one,
    Real.norm_of_nonneg h0.le, inv_smul_smul₀ h0.ne']

theorem norm_faceDir {x : y.manifold} (h : faceDepth y x < 1) : ‖faceDir y x‖ = 1 := by
  obtain ⟨a, rfl⟩ := mem_range_of_faceDepth_lt y h
  rw [faceDir_collar, mem_sphere_zero_iff_norm.1 a.1.1.2]

theorem hemisphere_collar {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ : ℝ} (hσ : σ < 2) :
    hemisphere ((1 - σ / 2) • v) = merPt v σ 0 := by
  have hr : (0 : ℝ) < 1 - σ / 2 := by linarith
  have hn : ‖(1 - σ / 2) • v‖ = 1 - σ / 2 := by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le]
  have hang : Real.pi / 2 * (1 - σ / 2) = Real.pi / 2 - Real.pi * σ / 4 := by ring
  refine congrArg (WithLp.toLp 2) (congrArg₂ (fun a b => Fin.snoc (α := fun _ => ℝ) a b)
    (funext fun i => ?_) ?_)
  · rw [hn, hang, Real.sin_pi_div_two_sub, PiLp.smul_apply, smul_eq_mul, zero_div, sub_zero,
      one_mul, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hr.ne']
  · rw [hn, hang, Real.cos_pi_div_two_sub, zero_div, sub_zero, one_mul]

theorem reflectedHemisphere_collar {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ : ℝ}
    (hσ : σ < 2) : reflectedHemisphere ((1 - σ / 2) • v) = merPt v (-σ) 0 := by
  have hr : (0 : ℝ) < 1 - σ / 2 := by linarith
  have hn : ‖(1 - σ / 2) • v‖ = 1 - σ / 2 := by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le]
  have hang : Real.pi / 2 * (1 - σ / 2) = Real.pi / 2 - Real.pi * σ / 4 := by ring
  have hneg : Real.pi * -σ / 4 = -(Real.pi * σ / 4) := by ring
  refine congrArg (WithLp.toLp 2) (congrArg₂ (fun a b => Fin.snoc (α := fun _ => ℝ) a b)
    (funext fun i => ?_) ?_)
  · rw [hn, hang, hneg, Real.cos_neg, Real.sin_pi_div_two_sub, PiLp.smul_apply, smul_eq_mul,
      zero_div, sub_zero, one_mul, div_mul_eq_mul_div, mul_left_comm,
      mul_div_cancel_left₀ _ hr.ne']
  · rw [hn, hang, hneg, Real.sin_neg, Real.cos_pi_div_two_sub, zero_div, sub_zero, one_mul]

theorem norm_hemisphere_eq_one (v : EuclideanSpace ℝ (Fin k)) : ‖hemisphere v‖ = 1 := by
  have h : ‖hemisphere v‖ ^ 2 = 1 := by
    change ‖snocVec ((Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖) • v)
      (Real.cos (Real.pi / 2 * ‖v‖))‖ ^ 2 = 1
    rw [norm_sq_snocVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
    rcases eq_or_ne ‖v‖ 0 with h0 | h0
    · rw [h0, mul_zero, Real.sin_zero, Real.cos_zero]
      norm_num
    · rw [div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
      exact Real.sin_sq_add_cos_sq _
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_reflectedHemisphere_eq_one (v : EuclideanSpace ℝ (Fin k)) :
    ‖reflectedHemisphere v‖ = 1 := by
  have h : ‖reflectedHemisphere v‖ ^ 2 = 1 := by
    change ‖snocVec ((Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖) • v)
      (-Real.cos (Real.pi / 2 * ‖v‖))‖ ^ 2 = 1
    rw [norm_sq_snocVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, neg_sq]
    rcases eq_or_ne ‖v‖ 0 with h0 | h0
    · rw [h0, mul_zero, Real.sin_zero, Real.cos_zero]
      norm_num
    · rw [div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
      exact Real.sin_sq_add_cos_sq _
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem faceCap_le_cos {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 3 / 4) :
    faceCap ≤ Real.cos (Real.pi / 2 * ‖v‖) := by
  have h := Real.pi_pos
  have h0 := norm_nonneg v
  have h1 : Real.pi / 2 * ‖v‖ ≤ Real.pi / 2 - Real.pi / 8 := by
    have h2 := mul_le_mul_of_nonneg_left hv (div_nonneg h.le (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  rw [faceCap, ← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg (div_nonneg h.le (by norm_num)) h0) (by linarith) h1

theorem hemisphere_notMem_faceSector {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 3 / 4) :
    hemisphere v ∉ faceSector k := by
  rintro ⟨-, h⟩
  rw [norm_hemisphere_eq_one, mul_one] at h
  have h1 : hemisphere v (Fin.last k) = Real.cos (Real.pi / 2 * ‖v‖) := by
    simp [hemisphere]
  rw [h1] at h
  exact absurd ((faceCap_le_cos hv).trans (le_abs_self _)) (not_le.2 h)

theorem reflectedHemisphere_notMem_faceSector {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 3 / 4) :
    reflectedHemisphere v ∉ faceSector k := by
  rintro ⟨-, h⟩
  rw [norm_reflectedHemisphere_eq_one, mul_one] at h
  have h1 : reflectedHemisphere v (Fin.last k) = -Real.cos (Real.pi / 2 * ‖v‖) := by
    simp [reflectedHemisphere]
  rw [h1, abs_neg] at h
  exact absurd ((faceCap_le_cos hv).trans (le_abs_self _)) (not_le.2 h)

theorem norm_le_of_le_faceDepth {x : y.manifold} (h : 1 / 2 ≤ faceDepth y x) :
    ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ ≤ 3 / 4 := by
  have h1 : 1 / 2 ≤ 2 * (1 - ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖) :=
    h.trans (min_le_right _ _)
  linarith

def faceBase (p : FaceProduct y) : y.manifold := (faceShiftHomeo y).symm (p.val y).1

theorem faceShift_faceBase (p : FaceProduct y) : faceShift y (faceBase y p) = (p.val y).1 :=
  (faceShiftHomeo y).apply_symm_apply _

theorem continuous_faceBase : Continuous (faceBase y) :=
  (faceShiftHomeo y).symm.continuous.comp
    (continuous_fst.comp (FaceProduct.continuous_val y))

theorem faceStretch_faceDepth_faceBase (p : FaceProduct y) :
    faceStretch (faceDepth y (faceBase y p)) = faceDepth y (p.val y).1 := by
  rw [← faceDepth_faceShift, faceShift_faceBase]

theorem continuous_faceTau : Continuous fun p : FaceProduct y => (p.val y).2 :=
  continuous_snd.comp (FaceProduct.continuous_val y)

theorem continuous_faceTilde : Continuous fun p : FaceProduct y => (p.val y).1 :=
  continuous_fst.comp (FaceProduct.continuous_val y)

def faceBoxClosed : Set (FaceProduct y) :=
  {p | |(p.val y).2| ≤ 1 / 2 ∧ faceDepth y (p.val y).1 ≤ (p.val y).2 ^ 2 + 1 / 16}

def faceBox : Set (FaceProduct y) :=
  {p | |(p.val y).2| < 1 / 2 ∧ faceDepth y (p.val y).1 < (p.val y).2 ^ 2 + 1 / 16}

theorem isClosed_faceBoxClosed : IsClosed (faceBoxClosed y) :=
  (isClosed_le (continuous_faceTau y).abs continuous_const).inter
    (isClosed_le ((continuous_faceDepth y).comp (continuous_faceTilde y))
      (((continuous_faceTau y).pow 2).add continuous_const))

theorem isOpen_faceBox : IsOpen (faceBox y) :=
  (isOpen_lt (continuous_faceTau y).abs continuous_const).inter
    (isOpen_lt ((continuous_faceDepth y).comp (continuous_faceTilde y))
      (((continuous_faceTau y).pow 2).add continuous_const))

theorem faceBox_subset : faceBox y ⊆ faceBoxClosed y := fun _ h => ⟨h.1.le, h.2.le⟩

theorem faceDepth_le_of_mem_closed {p : FaceProduct y} (h : p ∈ faceBoxClosed y) :
    faceDepth y (p.val y).1 ≤ 5 / 16 := by
  have h1 := abs_le.1 h.1
  have h2 : (p.val y).2 ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' h1.1 h1.2
  have h3 := h.2
  linarith

theorem sq_le_faceDepth_of_mem_closed {p : FaceProduct y} (h : p ∈ faceBoxClosed y) :
    (p.val y).2 ^ 2 ≤ faceDepth y (p.val y).1 := by
  have h1 := p.sq_le y
  rwa [faceHeight, faceWeight_of_le ((faceDepth_le_of_mem_closed y h).trans (by norm_num))] at h1

theorem range_faceEmbed : range (faceEmbed (k := k) y) = faceBox y := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨abs_sig a, ?_⟩
    change faceDepth y (y.collar.toFun (faceArg a)) < sig a ^ 2 + 1 / 16
    rw [faceDepth_faceArg]
    have := dep_lt a
    linarith
  · intro h
    have hc := faceBox_subset y h
    have h5 := faceDepth_le_of_mem_closed y hc
    obtain ⟨b, hb, hbd⟩ := exists_collar_of_faceDepth_lt y (h5.trans_lt (by norm_num))
    have h1 : (p.val y).2 ^ 2 ≤ b.1.2.2 := hbd ▸ sq_le_faceDepth_of_mem_closed y hc
    have h2 : (b.1.2.2 : ℝ) < (p.val y).2 ^ 2 + 1 / 16 := hbd ▸ h.2
    refine ⟨_, FaceProduct.injective_val y ((faceEmbed_bandPoint y b h.1 h1 h2).trans ?_)⟩
    exact Prod.ext hb rfl

def faceBoxDisc (p : FaceProduct y) : EuclideanSpace ℝ (Fin (k + 1)) :=
  merPt (faceDir y (p.val y).1) (p.val y).2
    (16 * (faceDepth y (p.val y).1 - (p.val y).2 ^ 2))

theorem continuousOn_faceBoxDisc : ContinuousOn (faceBoxDisc y) (faceBoxClosed y) := by
  have hz : Continuous fun p : FaceProduct y =>
      ((y.map (p.val y).1).1 : EuclideanSpace ℝ (Fin k)) :=
    continuous_subtype_val.comp (continuous_fst.comp
      (y.map.continuous.comp (continuous_faceTilde y)))
  have hv : ContinuousOn (fun p : FaceProduct y => faceDir y (p.val y).1) (faceBoxClosed y) := by
    refine (hz.norm.continuousOn.inv₀ fun p hp => ?_).smul hz.continuousOn
    have h5 := faceDepth_le_of_mem_closed y hp
    rw [norm_of_faceDepth_lt y (h5.trans_lt (by norm_num))]
    exact (show (0 : ℝ) < 1 - faceDepth y (p.val y).1 / 2 by linarith).ne'
  have hs : Continuous fun p : FaceProduct y =>
      16 * (faceDepth y (p.val y).1 - (p.val y).2 ^ 2) :=
    continuous_const.mul (((continuous_faceDepth y).comp (continuous_faceTilde y)).sub
      ((continuous_faceTau y).pow 2))
  rw [continuousOn_iff_continuous_domRestrict] at hv ⊢
  have hcos : Continuous fun p : faceBoxClosed y =>
      (1 - 16 * (faceDepth y (p.1.val y).1 - (p.1.val y).2 ^ 2) / 2) *
        Real.cos (Real.pi * (p.1.val y).2 / 4) :=
    (continuous_const.sub ((hs.comp continuous_subtype_val).div_const 2)).mul
      (Real.continuous_cos.comp ((continuous_const.mul
        ((continuous_faceTau y).comp continuous_subtype_val)).div_const 4))
  have hsin : Continuous fun p : faceBoxClosed y =>
      (1 - 16 * (faceDepth y (p.1.val y).1 - (p.1.val y).2 ^ 2) / 2) *
        Real.sin (Real.pi * (p.1.val y).2 / 4) :=
    (continuous_const.sub ((hs.comp continuous_subtype_val).div_const 2)).mul
      (Real.continuous_sin.comp ((continuous_const.mul
        ((continuous_faceTau y).comp continuous_subtype_val)).div_const 4))
  exact (PiLp.continuous_toLp 2 _).comp (Continuous.finSnoc (A := fun _ => ℝ)
    (continuous_pi fun i => hcos.mul ((PiLp.continuous_apply 2 _ i).comp hv)) hsin)

theorem faceBoxDisc_norm {p : FaceProduct y} (h : p ∈ faceBoxClosed y) :
    ‖faceBoxDisc y p‖ = 1 - 16 * (faceDepth y (p.val y).1 - (p.val y).2 ^ 2) / 2 := by
  have h5 := faceDepth_le_of_mem_closed y h
  refine norm_merPt (norm_faceDir y (h5.trans_lt (by norm_num))) _ ?_
  have := h.2
  linarith

theorem faceBoxDisc_good {p : FaceProduct y} (h : p ∈ faceBoxClosed y) (hn : p ∉ faceBox y) :
    ‖faceBoxDisc y p‖ ≤ 1 ∧ faceBoxDisc y p ∉ faceSector k := by
  have h1 := sq_le_faceDepth_of_mem_closed y h
  have h2 := h.2
  have hN := faceBoxDisc_norm y h
  refine ⟨by rw [hN]; linarith, fun ⟨h3, h4⟩ => ?_⟩
  rw [hN] at h3 h4
  have hτ : |(p.val y).2| = 1 / 2 := by
    refine le_antisymm h.1 (not_lt.1 fun h6 => hn ⟨h6, lt_of_le_of_ne h2 fun h7 => ?_⟩)
    rw [h7] at h3
    linarith
  have h5 : faceBoxDisc y p (Fin.last k) =
      (1 - 16 * (faceDepth y (p.val y).1 - (p.val y).2 ^ 2) / 2) *
        Real.sin (Real.pi * (p.val y).2 / 4) := merPt_last _ _ _
  have h6 : |Real.sin (Real.pi * (p.val y).2 / 4)| = faceCap := by
    have hp := Real.pi_pos
    have h7 : |Real.pi * (p.val y).2 / 4| = Real.pi / 8 := by
      rw [abs_div, abs_mul, abs_of_pos hp, hτ, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h7]; linarith), h7, faceCap]
  rw [h5, abs_mul, h6, abs_of_nonneg (le_trans (by norm_num) h3.le), mul_comm] at h4
  exact lt_irrefl _ h4

theorem exists_edge_of_sq_eq {p : FaceProduct y}
    (h : (p.val y).2 ^ 2 = faceHeight y (p.val y).1) (hτ : |(p.val y).2| ≤ 1 / 2) :
    ∃ b : collarDomain k n ⊤, y.collar.toFun b = faceBase y p ∧
      (b.1.2.2 : ℝ) = |(p.val y).2| ∧
      faceDepth y (p.val y).1 = (p.val y).2 ^ 2 ∧
      faceDir y (p.val y).1 = (b.1.1 : EuclideanSpace ℝ (Fin k)) := by
  have h1 := abs_le.1 hτ
  have h2 : (p.val y).2 ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' h1.1 h1.2
  have h3 : faceDepth y (p.val y).1 ≤ 1 / 4 := by
    have h4 := le_faceWeight (faceDepth_le_one y (p.val y).1)
    rw [← faceHeight, ← h] at h4
    linarith
  have h4 : faceDepth y (p.val y).1 = (p.val y).2 ^ 2 := by
    rw [h, faceHeight, faceWeight_of_le (h3.trans (by norm_num))]
  have h5 : faceDepth y (faceBase y p) = |(p.val y).2| := by
    refine strictMonoOn_faceStretch.injOn
      ⟨faceDepth_nonneg y _, faceDepth_le_one y _⟩ ⟨abs_nonneg _, hτ.trans (by norm_num)⟩ ?_
    rw [faceStretch_faceDepth_faceBase, faceStretch_of_le hτ, sq_abs, h4]
  obtain ⟨b, hb, hbd⟩ := exists_collar_of_faceDepth_lt y
    (show faceDepth y (faceBase y p) < 1 by
      rw [h5]
      exact hτ.trans_lt (by norm_num))
  refine ⟨b, hb, hbd.trans h5, h4, ?_⟩
  have h6 : (p.val y).1 = y.collar.toFun (faceReparam b) := by
    rw [← faceShift_faceBase y p, ← hb, faceShift_collar]
  rw [h6, faceDir_collar]
  rfl

theorem faceMap_disc_collar (b : collarDomain k n ⊤) :
    ((y.map (y.collar.toFun b)).1 : EuclideanSpace ℝ (Fin k)) =
      (1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin k)) := by
  rw [y.collar.map_toFun]
  rfl

theorem faceBoxDisc_of_top {p : FaceProduct y}
    (h : (p.val y).2 = Real.sqrt (faceHeight y (p.val y).1)) (hτ : (p.val y).2 ≤ 1 / 2) :
    faceBoxDisc y p =
      hemisphere ((y.map (faceBase y p)).1 : EuclideanSpace ℝ (Fin k)) := by
  have h0 : 0 ≤ (p.val y).2 := h ▸ Real.sqrt_nonneg _
  have h2 : (p.val y).2 ^ 2 = faceHeight y (p.val y).1 := by
    rw [h, Real.sq_sqrt (faceHeight_nonneg y _)]
  obtain ⟨b, hb, hbs, hd, hv⟩ := exists_edge_of_sq_eq y h2 (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at hbs
  rw [faceBoxDisc, hd, sub_self, mul_zero, hv, ← hb, faceMap_disc_collar,
    hemisphere_collar (mem_sphere_zero_iff_norm.1 b.1.1.2) (by linarith), hbs]

theorem faceBoxDisc_of_bottom {p : FaceProduct y}
    (h : (p.val y).2 = -Real.sqrt (faceHeight y (p.val y).1)) (hτ : -(1 / 2) ≤ (p.val y).2) :
    faceBoxDisc y p =
      reflectedHemisphere ((y.map (faceBase y p)).1 : EuclideanSpace ℝ (Fin k)) := by
  have h0 : (p.val y).2 ≤ 0 := h ▸ neg_nonpos.2 (Real.sqrt_nonneg _)
  have h2 : (p.val y).2 ^ 2 = faceHeight y (p.val y).1 := by
    rw [h, neg_sq, Real.sq_sqrt (faceHeight_nonneg y _)]
  obtain ⟨b, hb, hbs, hd, hv⟩ := exists_edge_of_sq_eq y h2
    (by rw [abs_of_nonpos h0]; linarith)
  rw [abs_of_nonpos h0] at hbs
  rw [faceBoxDisc, hd, sub_self, mul_zero, hv, ← hb, faceMap_disc_collar,
    reflectedHemisphere_collar (mem_sphere_zero_iff_norm.1 b.1.1.2) (by linarith), hbs,
    neg_neg]

theorem half_le_of_top_notMem {p : FaceProduct y}
    (h : (p.val y).2 ^ 2 = faceHeight y (p.val y).1) (hn : p ∉ faceBox y) :
    1 / 2 ≤ |(p.val y).2| ∧ 1 / 2 ≤ faceDepth y (faceBase y p) := by
  have h1 : 1 / 2 ≤ |(p.val y).2| := by
    refine not_lt.1 fun h2 => hn ⟨h2, ?_⟩
    obtain ⟨_, -, -, hd, -⟩ := exists_edge_of_sq_eq y h h2.le
    rw [hd]
    linarith
  refine ⟨h1, not_lt.1 fun h2 => ?_⟩
  have h3 : faceStretch (faceDepth y (faceBase y p)) < faceStretch (1 / 2) :=
    strictMonoOn_faceStretch ⟨faceDepth_nonneg y _, faceDepth_le_one y _⟩
      ⟨by norm_num, by norm_num⟩ h2
  rw [faceStretch_faceDepth_faceBase, faceStretch_of_le le_rfl] at h3
  have h4 : faceHeight y (p.val y).1 = faceDepth y (p.val y).1 := by
    rw [faceHeight, faceWeight_of_le (h3.le.trans (by norm_num))]
  have h5 : (1 / 2 : ℝ) ^ 2 ≤ (p.val y).2 ^ 2 := by
    rw [← sq_abs (p.val y).2]
    exact pow_le_pow_left₀ (by norm_num) h1 2
  rw [h, h4] at h5
  exact absurd h3 (not_lt.2 h5)

def faceTop : Set (FaceProduct y) :=
  {p | (p.val y).2 = Real.sqrt (faceHeight y (p.val y).1)}

def faceBottom : Set (FaceProduct y) :=
  {p | (p.val y).2 = -Real.sqrt (faceHeight y (p.val y).1)}

theorem isClosed_faceTop : IsClosed (faceTop y) :=
  isClosed_eq (continuous_faceTau y) (Real.continuous_sqrt.comp
    ((continuous_faceHeight y).comp (continuous_faceTilde y)))

theorem isClosed_faceBottom : IsClosed (faceBottom y) :=
  isClosed_eq (continuous_faceTau y) (Real.continuous_sqrt.comp
    ((continuous_faceHeight y).comp (continuous_faceTilde y))).neg

theorem sq_eq_iff_mem_faces (p : FaceProduct y) :
    (p.val y).2 ^ 2 = faceHeight y (p.val y).1 ↔ p ∈ faceTop y ∨ p ∈ faceBottom y := by
  have h : faceHeight y (p.val y).1 = Real.sqrt (faceHeight y (p.val y).1) ^ 2 :=
    (Real.sq_sqrt (faceHeight_nonneg y _)).symm
  conv_lhs => rw [h]
  exact sq_eq_sq_iff_eq_or_eq_neg

section Boundary

variable (y' : StructureRep k n)
  (G : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold)
  (hG : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 →
    G (y.collar.toFun a) = y'.collar.toFun a)

include hG

theorem map_of_faceDepth_le {x : y.manifold} (h : faceDepth y x ≤ 1 / 2) :
    y'.map (G x) = y.map x := by
  obtain ⟨b, rfl, hb⟩ := exists_collar_of_faceDepth_lt y (h.trans_lt (by norm_num))
  rw [hG b (hb ▸ h), y'.collar.map_toFun, y.collar.map_toFun]

theorem half_le_faceDepth {x : y.manifold} (h : 1 / 2 ≤ faceDepth y x) :
    1 / 2 ≤ faceDepth y' (G x) := by
  refine not_lt.1 fun h1 => ?_
  obtain ⟨b, hb, hbd⟩ := exists_collar_of_faceDepth_lt y' (h1.trans (by norm_num))
  have h2 : G (y.collar.toFun b) = G x := by
    rw [hG b (hbd ▸ h1.le), hb]
  have h3 := G.injective h2
  rw [← h3, faceDepth_collar, hbd] at h
  exact absurd h1 (not_lt.2 h)

def faceUpper (p : FaceProduct y) : EuclideanSpace ℝ (Fin (k + 1)) :=
  hemisphere ((y'.map (G (faceBase y p))).1 : EuclideanSpace ℝ (Fin k))

def faceLower (p : FaceProduct y) : EuclideanSpace ℝ (Fin (k + 1)) :=
  reflectedHemisphere ((y.map (faceBase y p)).1 : EuclideanSpace ℝ (Fin k))

theorem faceBoxDisc_eq_upper {p : FaceProduct y} (h : p ∈ faceTop y)
    (hτ : (p.val y).2 ≤ 1 / 2) : faceBoxDisc y p = faceUpper y y' G p := by
  have h0 : 0 ≤ (p.val y).2 := (show (p.val y).2 = _ from h) ▸ Real.sqrt_nonneg _
  have h2 : (p.val y).2 ^ 2 = faceHeight y (p.val y).1 :=
    (sq_eq_iff_mem_faces y p).2 (Or.inl h)
  obtain ⟨b, hb, hbs, -, -⟩ := exists_edge_of_sq_eq y h2 (by rwa [abs_of_nonneg h0])
  have h3 : faceDepth y (faceBase y p) ≤ 1 / 2 := by
    rw [← hb, faceDepth_collar, hbs, abs_of_nonneg h0]
    exact hτ
  rw [faceUpper, map_of_faceDepth_le y y' G hG h3]
  exact faceBoxDisc_of_top y h hτ

omit hG in
theorem continuous_faceUpper : Continuous (faceUpper y y' G) :=
  continuous_hemisphere.comp (continuous_subtype_val.comp (continuous_fst.comp
    (y'.map.continuous.comp (G.continuous.comp (continuous_faceBase y)))))

omit hG in
theorem continuous_faceLower : Continuous (faceLower y) :=
  continuous_reflectedHemisphere.comp (continuous_subtype_val.comp (continuous_fst.comp
    (y.map.continuous.comp (continuous_faceBase y))))

open scoped Classical in
omit hG in
def faceData (p : FaceProduct y) : EuclideanSpace ℝ (Fin (k + 1)) :=
  if p ∈ faceBoxClosed y then faceBoxDisc y p
  else if 0 ≤ (p.val y).2 then faceUpper y y' G p else faceLower y p

theorem eqOn_faceData_top : EqOn (faceData y y' G) (faceUpper y y' G) (faceTop y) := by
  intro p hp
  unfold faceData
  split_ifs with h1 h2
  · exact faceBoxDisc_eq_upper y y' G hG hp ((le_abs_self _).trans h1.1)
  · rfl
  · exact absurd ((show (p.val y).2 = _ from hp) ▸ Real.sqrt_nonneg _) h2

omit hG in
theorem eqOn_faceData_bottom : EqOn (faceData y y' G) (faceLower y) (faceBottom y) := by
  intro p hp
  have hp' : (p.val y).2 = -Real.sqrt (faceHeight y (p.val y).1) := hp
  unfold faceData
  split_ifs with h1 h2
  · exact faceBoxDisc_of_bottom y hp (neg_le_of_abs_le h1.1)
  · have h3 : (p.val y).2 = 0 :=
      le_antisymm (hp' ▸ neg_nonpos.2 (Real.sqrt_nonneg _)) h2
    have h4 : faceHeight y (p.val y).1 = 0 := by
      have h5 := (sq_eq_iff_mem_faces y p).2 (Or.inr hp)
      rw [h3, zero_pow two_ne_zero] at h5
      exact h5.symm
    have h6 : faceDepth y (p.val y).1 = 0 :=
      (faceDepth_eq_zero_iff y _).2 ((faceHeight_eq_zero_iff y _).1 h4)
    refine absurd ⟨?_, ?_⟩ h1
    · rw [h3, abs_zero]
      norm_num
    · rw [h6, h3]
      norm_num
  · rfl

theorem exists_faceExtension :
    ∃ Δ : FaceProduct y → EuclideanSpace ℝ (Fin (k + 1)), Continuous Δ ∧
      EqOn Δ (faceData y y' G) (faceBoxClosed y ∪ faceTop y ∪ faceBottom y) := by
  set K := faceBoxClosed y ∪ faceTop y ∪ faceBottom y with hK
  have hKc : IsClosed K :=
    ((isClosed_faceBoxClosed y).union (isClosed_faceTop y)).union (isClosed_faceBottom y)
  have h1 : ContinuousOn (faceData y y' G) (faceBoxClosed y) := by
    refine (continuousOn_faceBoxDisc y).congr fun p hp => ?_
    exact ite_eq_left hp
  have h2 : ContinuousOn (faceData y y' G) (faceTop y) :=
    (continuous_faceUpper y y' G).continuousOn.congr (eqOn_faceData_top y y' G hG)
  have h3 : ContinuousOn (faceData y y' G) (faceBottom y) :=
    (continuous_faceLower y).continuousOn.congr (eqOn_faceData_bottom y y' G)
  have h4 : ContinuousOn (faceData y y' G) K :=
    (h1.union_of_isClosed h2 (isClosed_faceBoxClosed y) (isClosed_faceTop y)).union_of_isClosed
      h3 ((isClosed_faceBoxClosed y).union (isClosed_faceTop y)) (isClosed_faceBottom y)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (Y := Fin (k + 1) → ℝ) hKc
    ⟨fun p : K => WithLp.ofLp (faceData y y' G p.1),
      (PiLp.continuous_ofLp 2 _).comp (continuousOn_iff_continuous_domRestrict.1 h4)⟩
  refine ⟨fun p => WithLp.toLp 2 (g p), (PiLp.continuous_toLp 2 _).comp g.continuous,
    fun p hp => ?_⟩
  have h5 := DFunLike.congr_fun hg ⟨p, hp⟩
  change g p = WithLp.ofLp (faceData y y' G p) at h5
  change WithLp.toLp 2 (g p) = faceData y y' G p
  rw [h5]

def faceExtension : FaceProduct y → EuclideanSpace ℝ (Fin (k + 1)) :=
  (exists_faceExtension y y' G hG).choose

theorem continuous_faceExtension : Continuous (faceExtension y y' G hG) :=
  (exists_faceExtension y y' G hG).choose_spec.1

theorem faceExtension_eq :
    EqOn (faceExtension y y' G hG) (faceData y y' G)
      (faceBoxClosed y ∪ faceTop y ∪ faceBottom y) :=
  (exists_faceExtension y y' G hG).choose_spec.2

open scoped Classical in
def faceDisc (p : FaceProduct y) : EuclideanSpace ℝ (Fin (k + 1)) :=
  if p ∈ faceBox y then faceBoxDisc y p else faceRetract (faceExtension y y' G hG p)

theorem continuous_faceDisc : Continuous (faceDisc y y' G hG) := by
  classical
  refine continuous_if (fun p hp => ?_) ?_
    (continuous_faceRetract.comp (continuous_faceExtension y y' G hG)).continuousOn
  · change p ∈ frontier (faceBox y) at hp
    rw [(isOpen_faceBox y).frontier_eq] at hp
    have h1 : p ∈ faceBoxClosed y :=
      closure_minimal (faceBox_subset y) (isClosed_faceBoxClosed y) hp.1
    have h2 := faceBoxDisc_good y h1 hp.2
    rw [faceExtension_eq y y' G hG (Or.inl (Or.inl h1)), faceData, ite_eq_left h1,
      faceRetract_of_notMem h2.1 h2.2]
  · exact (continuousOn_faceBoxDisc y).mono
      (closure_minimal (faceBox_subset y) (isClosed_faceBoxClosed y))

theorem norm_faceDisc (p : FaceProduct y) : ‖faceDisc y y' G hG p‖ ≤ 1 := by
  unfold faceDisc
  split_ifs with h
  · have h1 := faceBox_subset y h
    rw [faceBoxDisc_norm y h1]
    have h2 := sq_le_faceDepth_of_mem_closed y h1
    linarith
  · exact norm_faceRetract _

theorem mem_faceBox_of_faceDisc_mem {p : FaceProduct y}
    (h : faceDisc y y' G hG p ∈ faceSector k) : p ∈ faceBox y := by
  by_contra hn
  rw [faceDisc, ite_eq_right hn] at h
  exact faceRetract_notMem _ h

theorem faceDisc_top {p : FaceProduct y} (h : p ∈ faceTop y) :
    faceDisc y y' G hG p = faceUpper y y' G p := by
  have h2 : (p.val y).2 ^ 2 = faceHeight y (p.val y).1 :=
    (sq_eq_iff_mem_faces y p).2 (Or.inl h)
  have h0 : 0 ≤ (p.val y).2 := (show (p.val y).2 = _ from h) ▸ Real.sqrt_nonneg _
  unfold faceDisc
  split_ifs with h1
  · exact faceBoxDisc_eq_upper y y' G hG h ((le_abs_self _).trans h1.1.le)
  · have h3 := half_le_of_top_notMem y h2 h1
    have h4 := norm_le_of_le_faceDepth y' (half_le_faceDepth y y' G hG h3.2)
    rw [faceExtension_eq y y' G hG (Or.inl (Or.inr h)), eqOn_faceData_top y y' G hG h]
    exact faceRetract_of_notMem (norm_hemisphere_eq_one _).le
      (hemisphere_notMem_faceSector h4)

theorem faceDisc_bottom {p : FaceProduct y} (h : p ∈ faceBottom y) :
    faceDisc y y' G hG p = faceLower y p := by
  have h2 : (p.val y).2 ^ 2 = faceHeight y (p.val y).1 :=
    (sq_eq_iff_mem_faces y p).2 (Or.inr h)
  have h0 : (p.val y).2 ≤ 0 :=
    (show (p.val y).2 = _ from h) ▸ neg_nonpos.2 (Real.sqrt_nonneg _)
  unfold faceDisc
  split_ifs with h1
  · exact faceBoxDisc_of_bottom y h (neg_le_of_abs_le h1.1.le)
  · have h3 := half_le_of_top_notMem y h2 h1
    have h4 := norm_le_of_le_faceDepth y h3.2
    rw [faceExtension_eq y y' G hG (Or.inr h), eqOn_faceData_bottom y y' G h]
    exact faceRetract_of_notMem (norm_reflectedHemisphere_eq_one _).le
      (reflectedHemisphere_notMem_faceSector h4)

end Boundary

def faceTime (p : FaceProduct y) : ℝ :=
  if 1 / 2 < (p.val y).2 then
    min 1 (16 * (faceHeight y (p.val y).1 - (p.val y).2 ^ 2) / ((p.val y).2 - 1 / 2))
  else 1

theorem continuousAt_faceTime {p : FaceProduct y}
    (h : (p.val y).2 = 1 / 2 → (p.val y).2 ^ 2 ≠ faceHeight y (p.val y).1) :
    ContinuousAt (faceTime y) p := by
  have hτ := continuous_faceTau y
  have hn : Continuous fun q : FaceProduct y =>
      16 * (faceHeight y (q.val y).1 - (q.val y).2 ^ 2) :=
    continuous_const.mul (((continuous_faceHeight y).comp (continuous_faceTilde y)).sub
      (hτ.pow 2))
  rcases lt_trichotomy (p.val y).2 (1 / 2) with h1 | h1 | h1
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hτ.continuousAt.eventually (gt_mem_nhds h1)] with q hq
    exact (ite_eq_right (not_lt.2 hq.le)).symm
  · have h2 : 0 < 16 * (faceHeight y (p.val y).1 - (p.val y).2 ^ 2) :=
      mul_pos (by norm_num) (sub_pos.2 (lt_of_le_of_ne (p.sq_le y) (h h1)))
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    have h3 : ContinuousAt (fun q : FaceProduct y =>
        16 * (faceHeight y (q.val y).1 - (q.val y).2 ^ 2) - ((q.val y).2 - 1 / 2)) p :=
      (hn.sub (hτ.sub continuous_const)).continuousAt
    have h4 : (0 : ℝ) < 16 * (faceHeight y (p.val y).1 - (p.val y).2 ^ 2) -
        ((p.val y).2 - 1 / 2) := by linarith
    filter_upwards [h3.eventually (lt_mem_nhds h4)] with q hq
    unfold faceTime
    split_ifs with h5
    · exact (min_eq_left ((one_le_div (sub_pos.2 h5)).2 (by linarith))).symm
    · rfl
  · have h2 : ContinuousAt (fun q : FaceProduct y =>
        min 1 (16 * (faceHeight y (q.val y).1 - (q.val y).2 ^ 2) / ((q.val y).2 - 1 / 2))) p :=
      continuousAt_const.min (hn.continuousAt.div (hτ.sub continuous_const).continuousAt
        (sub_pos.2 h1).ne')
    refine h2.congr ?_
    filter_upwards [hτ.continuousAt.eventually (lt_mem_nhds h1)] with q hq
    exact (ite_eq_left hq).symm

theorem continuous_faceHomotopy (H : C(unitInterval × y.manifold, Target k n))
    (hH : ∀ t x, faceDepth y x ≤ 1 / 2 → H (t, x) = y.map x) {Z : Type*} [TopologicalSpace Z]
    {f : Z → FaceProduct y} (hf : Continuous f) {r : Z → unitInterval} {z₀ : Z}
    (hr' : ¬(((f z₀).val y).2 = 1 / 2 ∧
      ((f z₀).val y).2 ^ 2 = faceHeight y ((f z₀).val y).1) → ContinuousAt r z₀) :
    ContinuousAt (fun z => H (r z, faceBase y (f z))) z₀ := by
  have hb : Continuous fun z => faceBase y (f z) := (continuous_faceBase y).comp hf
  by_cases h : ((f z₀).val y).2 = 1 / 2 ∧
      ((f z₀).val y).2 ^ 2 = faceHeight y ((f z₀).val y).1
  swap
  · exact H.continuous.continuousAt.comp ((hr' h).prodMk hb.continuousAt)
  obtain ⟨b, hb0, hbs, -, -⟩ := exists_edge_of_sq_eq y h.2 (by rw [h.1]; norm_num)
  have hd : faceDepth y (faceBase y (f z₀)) ≤ 1 / 2 := by
    rw [← hb0, faceDepth_collar, hbs, h.1]
    norm_num
  set F : C(y.manifold, C(unitInterval, Target k n)) :=
    (H.comp ContinuousMap.prodSwap).curry with hF
  have h1 : Tendsto (fun z => F (faceBase y (f z))) (𝓝 z₀) (𝓝 (F (faceBase y (f z₀)))) :=
    (F.continuous.comp hb).tendsto z₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h2 := Metric.tendsto_nhds.1 h1 ε hε
  filter_upwards [h2] with z hz
  have h3 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (r z)) hz
  change dist (H (r z, faceBase y (f z))) (H (r z, faceBase y (f z₀))) < ε at h3
  rwa [hH _ _ hd, ← hH (r z₀) _ hd] at h3

end Novikov.WallSurgery.Tori
