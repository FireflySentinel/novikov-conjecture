module

public import Novikov.SmoothStructure.Product.Local
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov

def gauge {X : Type*} [PseudoEMetricSpace X] (S : Set X) (x : X) : ℝ :=
  (min 1 (infEDist x Sᶜ)).toReal

section Gauge

variable {X : Type*} [PseudoEMetricSpace X] {S : Set X}

theorem gauge_nonneg (x : X) : 0 ≤ gauge S x :=
  ENNReal.toReal_nonneg

theorem continuous_gauge : Continuous (gauge S) := by
  refine ENNReal.continuousOn_toReal.comp_continuous (continuous_const.min continuous_infEDist)
    fun x => ?_
  exact ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne

theorem gauge_pos (hS : IsOpen S) {x : X} (hx : x ∈ S) : 0 < gauge S x := by
  refine ENNReal.toReal_pos (fun h => ?_) ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have h0 : infEDist x Sᶜ = 0 := by
    rcases min_choice (1 : ℝ≥0∞) (infEDist x Sᶜ) with e | e
    · rw [e] at h
      exact absurd h one_ne_zero
    · rwa [e] at h
  have : x ∈ closure Sᶜ := mem_closure_iff_infEDist_zero.2 h0
  rw [hS.isClosed_compl.closure_eq] at this
  exact this hx

theorem gauge_eq_zero {x : X} (hx : x ∉ S) : gauge S x = 0 := by
  have h : infEDist x Sᶜ = 0 := infEDist_zero_of_mem hx
  rw [gauge, h, min_eq_right zero_le_one]
  rfl

theorem mem_of_edist_lt_gauge {x y : X} (h : edist x y < ENNReal.ofReal (gauge S x)) : y ∈ S := by
  by_contra hy
  have h1 : infEDist x Sᶜ ≤ edist x y := infEDist_le_edist_of_mem hy
  have h2 : ENNReal.ofReal (gauge S x) ≤ infEDist x Sᶜ := by
    rw [gauge, ENNReal.ofReal_toReal ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne]
    exact min_le_right _ _
  exact (h.trans_le (h2.trans h1)).false

end Gauge

theorem mem_of_dist_lt_gauge {X : Type*} [PseudoMetricSpace X] {S : Set X} {x y : X}
    (h : dist x y < gauge S x) : y ∈ S := by
  refine mem_of_edist_lt_gauge (x := x) ?_
  rw [edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt h)).2 h

def cube {s : ℕ} (y : Fin s → ℝ) : Fin s → ℝ :=
  fun i => y i / Real.sqrt (1 + y i ^ 2)

def uncube {s : ℕ} (z : Fin s → ℝ) : Fin s → ℝ :=
  fun i => z i / Real.sqrt (1 - z i ^ 2)

theorem norm_cube_lt {s : ℕ} (y : Fin s → ℝ) : ‖cube y‖ < 1 := by
  refine (pi_norm_lt_iff one_pos).2 fun i => ?_
  have s0 : 0 < Real.sqrt (1 + y i ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [Real.norm_eq_abs]
  change |y i / Real.sqrt (1 + y i ^ 2)| < 1
  rw [abs_div, abs_of_pos s0, div_lt_one s0, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem uncube_cube {s : ℕ} (y : Fin s → ℝ) : uncube (cube y) = y := by
  funext i
  have p : (0 : ℝ) < 1 + y i ^ 2 := by positivity
  have s0 : 0 < Real.sqrt (1 + y i ^ 2) := Real.sqrt_pos.2 p
  have sq : Real.sqrt (1 + y i ^ 2) ^ 2 = 1 + y i ^ 2 := Real.sq_sqrt p.le
  have e : 1 - (y i / Real.sqrt (1 + y i ^ 2)) ^ 2 = (1 / Real.sqrt (1 + y i ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, sq]
    field_simp
    ring
  change y i / Real.sqrt (1 + y i ^ 2) / Real.sqrt (1 - (y i / Real.sqrt (1 + y i ^ 2)) ^ 2) = y i
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

theorem one_sub_sq_pos {s : ℕ} {z : Fin s → ℝ} (h : ‖z‖ < 1) (i : Fin s) : 0 < 1 - z i ^ 2 := by
  have h1 : |z i| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm z i).trans_lt h
  have := (sq_lt_one_iff_abs_lt_one (z i)).2 h1
  linarith

theorem cube_uncube {s : ℕ} {z : Fin s → ℝ} (h : ‖z‖ < 1) : cube (uncube z) = z := by
  funext i
  have p := one_sub_sq_pos h i
  have s0 : 0 < Real.sqrt (1 - z i ^ 2) := Real.sqrt_pos.2 p
  have sq : Real.sqrt (1 - z i ^ 2) ^ 2 = 1 - z i ^ 2 := Real.sq_sqrt p.le
  have e : 1 + (z i / Real.sqrt (1 - z i ^ 2)) ^ 2 = (1 / Real.sqrt (1 - z i ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, sq]
    field_simp
    ring
  change z i / Real.sqrt (1 - z i ^ 2) / Real.sqrt (1 + (z i / Real.sqrt (1 - z i ^ 2)) ^ 2) = z i
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

theorem contDiff_cube {s : ℕ} : ContDiff ℝ ∞ (cube (s := s)) := by
  refine contDiff_pi.2 fun i => ?_
  have c : ContDiff ℝ ∞ fun y : Fin s → ℝ => y i := contDiff_apply ℝ (fun _ : Fin s => ℝ) i
  have h : ContDiff ℝ ∞ fun y : Fin s → ℝ => Real.sqrt (1 + y i ^ 2) :=
    ContDiff.sqrt (contDiff_const.add (c.pow 2))
      fun y => (by positivity : (0 : ℝ) < 1 + y i ^ 2).ne'
  exact c.div h fun y => (Real.sqrt_pos.2 (by positivity)).ne'

theorem contDiffOn_uncube {s : ℕ} : ContDiffOn ℝ ∞ (uncube (s := s)) (ball 0 1) := by
  refine contDiffOn_pi.2 fun i => ?_
  have c : ContDiff ℝ ∞ fun z : Fin s → ℝ => z i := contDiff_apply ℝ (fun _ : Fin s => ℝ) i
  have p : ∀ z ∈ ball (0 : Fin s → ℝ) 1, 0 < 1 - z i ^ 2 := fun z hz =>
    one_sub_sq_pos (mem_ball_zero_iff.1 hz) i
  have h : ContDiffOn ℝ ∞ (fun z : Fin s → ℝ => Real.sqrt (1 - z i ^ 2)) (ball 0 1) :=
    ContDiffOn.sqrt (contDiff_const.sub (c.pow 2)).contDiffOn fun z hz => (p z hz).ne'
  exact c.contDiffOn.div h fun z hz => (Real.sqrt_pos.2 (p z hz)).ne'

theorem continuous_cube {s : ℕ} : Continuous (cube (s := s)) :=
  contDiff_cube.continuous

def stretch (c t : ℝ) : ℝ :=
  min 1 (max c (2 - c - (1 - c) / max t (1 / 2)))

def shrink (c u : ℝ) : ℝ :=
  max 1 (min (1 / c) ((1 + (1 - c) / max u (c / 2)) / (2 - c)))

theorem stretch_of_le {c t : ℝ} (hc : c ≤ 1) (h : t ≤ 1 / 2) : stretch c t = c := by
  have e : 2 - c - (1 - c) / (1 / 2 : ℝ) = c := by ring
  rw [stretch, max_eq_right h, e, max_self, min_eq_right hc]

theorem stretch_of_ge {c t : ℝ} (hc : c ≤ 1) (h : 1 ≤ t) : stretch c t = 1 := by
  refine min_eq_left (le_max_of_le_right ?_)
  rw [max_eq_left (by linarith)]
  have : (1 - c) / t ≤ 1 - c := div_le_self (by linarith) h
  linarith

theorem stretch_one (t : ℝ) : stretch 1 t = 1 := by
  rw [stretch, sub_self, zero_div, sub_zero]
  norm_num

theorem stretch_pos {c t : ℝ} (hc : 0 < c) : 0 < stretch c t :=
  lt_min one_pos (lt_max_of_lt_left hc)

theorem stretch_le_one (c t : ℝ) : stretch c t ≤ 1 :=
  min_le_left _ _

theorem stretch_mul {c t : ℝ} (hc : c ≤ 1) (ht : 0 ≤ t) :
    stretch c t * t = min t (max (c * t) ((2 - c) * t - (1 - c))) := by
  rcases le_total t (1 / 2) with h | h
  · rw [stretch_of_le hc h]
    have h1 : (2 - c) * t - (1 - c) ≤ c * t := by nlinarith
    have h2 : c * t ≤ t := by nlinarith
    rw [max_eq_left h1, min_eq_right h2]
  · have t0 : 0 < t := by linarith
    rw [stretch, max_eq_left h, min_mul_of_nonneg _ _ ht, max_mul_of_nonneg _ _ ht, one_mul,
      sub_mul, div_mul_cancel₀ _ t0.ne']

theorem shrink_mul {c u : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hu : 0 ≤ u) :
    shrink c u * u = max u (min (u / c) ((u + (1 - c)) / (2 - c))) := by
  have d : 0 < 2 - c := by linarith
  rcases le_total u (c / 2) with h | h
  · have e : (1 + (1 - c) / (c / 2)) / (2 - c) = 1 / c := by
      field_simp
      ring
    have le : u / c ≤ (u + (1 - c)) / (2 - c) := by
      rw [div_le_div_iff₀ hc d]
      nlinarith
    have ge : u ≤ u / c := by
      rw [le_div_iff₀ hc]
      nlinarith
    have one : 1 ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      linarith
    rw [shrink, max_eq_right h, e, min_self, max_eq_right one, min_eq_left le, max_eq_right ge,
      one_div_mul_eq_div]
  · have u0 : 0 < u := lt_of_lt_of_le (by positivity) h
    have m : (1 + (1 - c) / u) / (2 - c) * u = (u + (1 - c)) / (2 - c) := by
      field_simp
    rw [shrink, max_eq_left h, max_mul_of_nonneg _ _ hu, min_mul_of_nonneg _ _ hu, one_mul, m,
      one_div_mul_eq_div]

theorem profile_left {c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 ≤ t) :
    max (min t (max (c * t) ((2 - c) * t - (1 - c))))
      (min (min t (max (c * t) ((2 - c) * t - (1 - c))) / c)
        ((min t (max (c * t) ((2 - c) * t - (1 - c))) + (1 - c)) / (2 - c))) = t := by
  have d : 0 < 2 - c := by linarith
  rcases le_total t (1 / 2) with h | h
  · have e : min t (max (c * t) ((2 - c) * t - (1 - c))) = c * t := by
      have h1 : (2 - c) * t - (1 - c) ≤ c * t := by nlinarith
      have h2 : c * t ≤ t := by nlinarith
      rw [max_eq_left h1, min_eq_right h2]
    have q : c * t / c = t := by field_simp
    have le : t ≤ (c * t + (1 - c)) / (2 - c) := by
      rw [le_div_iff₀ d]
      nlinarith
    rw [e, q, min_eq_left le]
    exact max_eq_right (by nlinarith)
  · rcases le_total t 1 with h1 | h1
    · have e : min t (max (c * t) ((2 - c) * t - (1 - c))) = (2 - c) * t - (1 - c) := by
        have a : c * t ≤ (2 - c) * t - (1 - c) := by nlinarith
        have b : (2 - c) * t - (1 - c) ≤ t := by nlinarith
        rw [max_eq_right a, min_eq_right b]
      have q : ((2 - c) * t - (1 - c) + (1 - c)) / (2 - c) = t := by
        field_simp
        ring
      have le : t ≤ ((2 - c) * t - (1 - c)) / c := by
        rw [le_div_iff₀ hc]
        nlinarith
      rw [e, q, min_eq_right le]
      exact max_eq_right (by nlinarith)
    · have e : min t (max (c * t) ((2 - c) * t - (1 - c))) = t :=
        min_eq_left (le_max_of_le_right (by nlinarith))
      have le : (t + (1 - c)) / (2 - c) ≤ t := by
        rw [div_le_iff₀ d]
        nlinarith
      rw [e]
      exact max_eq_left ((min_le_right _ _).trans le)

theorem profile_right {c u : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hu : 0 ≤ u) :
    min (max u (min (u / c) ((u + (1 - c)) / (2 - c))))
      (max (c * max u (min (u / c) ((u + (1 - c)) / (2 - c))))
        ((2 - c) * max u (min (u / c) ((u + (1 - c)) / (2 - c))) - (1 - c))) = u := by
  have d : 0 < 2 - c := by linarith
  rcases le_total u (c / 2) with h | h
  · have e : max u (min (u / c) ((u + (1 - c)) / (2 - c))) = u / c := by
      have le : u / c ≤ (u + (1 - c)) / (2 - c) := by
        rw [div_le_div_iff₀ hc d]
        nlinarith
      have ge : u ≤ u / c := by
        rw [le_div_iff₀ hc]
        nlinarith
      rw [min_eq_left le, max_eq_right ge]
    have q : c * (u / c) = u := by field_simp
    have half : u / c ≤ 1 / 2 := by
      rw [div_le_iff₀ hc]
      linarith
    have ge : u ≤ u / c := by
      rw [le_div_iff₀ hc]
      nlinarith
    have a : (2 - c) * (u / c) - (1 - c) ≤ u := by nlinarith
    rw [e, q, max_eq_left a]
    exact min_eq_right ge
  · rcases le_total u 1 with h1 | h1
    · have e : max u (min (u / c) ((u + (1 - c)) / (2 - c))) = (u + (1 - c)) / (2 - c) := by
        have le : (u + (1 - c)) / (2 - c) ≤ u / c := by
          rw [div_le_div_iff₀ d hc]
          nlinarith
        have ge : u ≤ (u + (1 - c)) / (2 - c) := by
          rw [le_div_iff₀ d]
          nlinarith
        rw [min_eq_right le, max_eq_right ge]
      have q : (2 - c) * ((u + (1 - c)) / (2 - c)) - (1 - c) = u := by
        field_simp
        ring
      have ge : u ≤ (u + (1 - c)) / (2 - c) := by
        rw [le_div_iff₀ d]
        nlinarith
      have a : c * ((u + (1 - c)) / (2 - c)) ≤ u := by
        rw [mul_div_assoc', div_le_iff₀ d]
        nlinarith
      rw [e, q, max_eq_right a]
      exact min_eq_right ge
    · have e : max u (min (u / c) ((u + (1 - c)) / (2 - c))) = u := by
        refine max_eq_left ((min_le_right _ _).trans ?_)
        rw [div_le_iff₀ d]
        nlinarith
      rw [e]
      exact min_eq_left (le_max_of_le_right (by nlinarith))

def radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (z : F) : F :=
  stretch c ‖z‖ • z

def unradial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (z : F) : F :=
  shrink c ‖z‖ • z

section Radial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ}

theorem norm_radial (hc : 0 < c) (z : F) : ‖radial c z‖ = stretch c ‖z‖ * ‖z‖ := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (stretch_pos hc)]

theorem norm_unradial (c : ℝ) (z : F) : ‖unradial c z‖ = shrink c ‖z‖ * ‖z‖ := by
  rw [unradial, norm_smul, Real.norm_eq_abs,
    abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _) : 0 < shrink c ‖z‖)]

theorem unradial_radial (hc : 0 < c) (hc1 : c ≤ 1) (z : F) : unradial c (radial c z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radial, unradial]
  have n0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have key : shrink c (stretch c ‖z‖ * ‖z‖) * (stretch c ‖z‖ * ‖z‖) = ‖z‖ := by
    rw [shrink_mul hc hc1 (mul_nonneg (stretch_pos hc).le n0.le), stretch_mul hc1 n0.le]
    exact profile_left hc hc1 n0.le
  have one : shrink c (stretch c ‖z‖ * ‖z‖) * stretch c ‖z‖ = 1 := by
    rw [← mul_assoc] at key
    exact mul_right_cancel₀ n0.ne' (key.trans (one_mul _).symm)
  change shrink c ‖radial c z‖ • stretch c ‖z‖ • z = z
  rw [norm_radial hc, smul_smul, one, one_smul]

theorem radial_unradial (hc : 0 < c) (hc1 : c ≤ 1) (z : F) : radial c (unradial c z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radial, unradial]
  have n0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have s0 : 0 ≤ shrink c ‖z‖ := le_trans zero_le_one (le_max_left _ _)
  have key : stretch c (shrink c ‖z‖ * ‖z‖) * (shrink c ‖z‖ * ‖z‖) = ‖z‖ := by
    rw [stretch_mul hc1 (mul_nonneg s0 n0.le), shrink_mul hc hc1 n0.le]
    exact profile_right hc hc1 n0.le
  have one : stretch c (shrink c ‖z‖ * ‖z‖) * shrink c ‖z‖ = 1 := by
    rw [← mul_assoc] at key
    exact mul_right_cancel₀ n0.ne' (key.trans (one_mul _).symm)
  change stretch c ‖unradial c z‖ • shrink c ‖z‖ • z = z
  rw [norm_unradial, smul_smul, one, one_smul]

theorem norm_radial_lt_one (hc : 0 < c) {z : F} (h : ‖z‖ < 1) : ‖radial c z‖ < 1 := by
  rw [norm_radial hc]
  exact (mul_le_of_le_one_left (norm_nonneg _) (stretch_le_one _ _)).trans_lt h

theorem norm_unradial_lt_one (hc : 0 < c) (hc1 : c ≤ 1) {z : F} (h : ‖z‖ < 1) :
    ‖unradial c z‖ < 1 := by
  rw [norm_unradial, shrink_mul hc hc1 (norm_nonneg _)]
  refine max_lt h ((min_le_right _ _).trans_lt ?_)
  rw [div_lt_one (by linarith)]
  linarith

end Radial

theorem continuous_stretch {X : Type*} [TopologicalSpace X] {c t : X → ℝ} (hc : Continuous c)
    (ht : Continuous t) : Continuous fun x => stretch (c x) (t x) := by
  refine continuous_const.min (hc.max ((continuous_const.sub hc).sub
    ((continuous_const.sub hc).div (ht.max continuous_const) fun x => ?_)))
  exact (lt_of_lt_of_le one_half_pos (le_max_right _ _)).ne'

theorem continuous_shrink {X : Type*} [TopologicalSpace X] {c u : X → ℝ} (hc : Continuous c)
    (hu : Continuous u) (c0 : ∀ x, 0 < c x) (c1 : ∀ x, c x ≤ 1) :
    Continuous fun x => shrink (c x) (u x) := by
  have m : ∀ x, max (u x) (c x / 2) ≠ 0 := fun x =>
    (lt_of_lt_of_le (half_pos (c0 x)) (le_max_right _ _)).ne'
  have d : ∀ x, 2 - c x ≠ 0 := fun x => by
    have := c1 x
    exact (by linarith : (0 : ℝ) < 2 - c x).ne'
  exact continuous_const.max ((continuous_const.div hc fun x => (c0 x).ne').min
    ((continuous_const.add ((continuous_const.sub hc).div (hu.max (hc.div_const 2)) m)).div
      (continuous_const.sub hc) d))

namespace DiffStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_vector_iff (σ : DiffStructure I M) (f : M → F) :
    σ.Smooth (ofChartedSpace 𝓘(ℝ, F) F) f ↔
      letI := σ.chartedSpace
      ContMDiff I 𝓘(ℝ, F) ∞ f := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  have r : OpenPartialHomeomorph.refl F ∈ (ofChartedSpace 𝓘(ℝ, F) F).atlas :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) (n := ∞) (0 : F)
  constructor
  · intro h x
    obtain ⟨c, hc, hx⟩ := σ.cover x
    have mc : c ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas hc
    have rep := h.chartRep hc r hx (mem_univ _)
    refine (rep.comp x (contMDiffAt_of_mem_maximalAtlas mc hx)).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    change f y = f (c.symm (c y))
    rw [c.left_inv hy]
  · intro h
    refine smooth_of_charts fun x => ?_
    obtain ⟨c, hc, hx⟩ := σ.cover x
    have mc : c ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas hc
    refine ⟨c, hc, _, r, fun y => f (c.symm y), hx,
      (h _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas mc (c.map_source hx)), mem_univ _, ?_⟩
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    change f y = f (c.symm (c y))
    rw [c.left_inv hy]

theorem smooth_of_smoothOn_nhds {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    (h : ∀ x, ∃ s : Set M, IsOpen s ∧ x ∈ s ∧ σ.SmoothOn τ f s) : σ.Smooth τ f := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  intro x
  obtain ⟨s, hs, hx, hf⟩ := h x
  have hf' : ContMDiffOn I J ∞ f s := hf
  exact hf'.contMDiffAt (hs.mem_nhds hx)

end DiffStructure

end Novikov
