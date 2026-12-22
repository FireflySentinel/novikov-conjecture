module

public import Novikov.SmoothCobordism.Whitney.Annulus
public import Novikov.SmoothCobordism.Whitney.DiskEmbedding
public import Novikov.SmoothCobordism.Whitney.ComplementGroup
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

theorem exists_injOn_nhds_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasStrictFDerivAt f f' x) (hi : Injective f') :
    ∃ u ∈ 𝓝 x, InjOn f u := by
  obtain ⟨K, hK0, hK⟩ := (f' : E →ₗ[ℝ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hi)
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  have h := hf.isLittleO.def (show (0 : ℝ) < (K + 1 : ℝ)⁻¹ by positivity)
  rw [nhds_prod_eq] at h
  obtain ⟨u, hu, hu'⟩ := mem_prod_self_iff.mp h
  refine ⟨u, hu, fun a ha b hb hab => ?_⟩
  have h1 : ‖f a - f b - f' (a - b)‖ ≤ (K + 1 : ℝ)⁻¹ * ‖a - b‖ := hu' (mk_mem_prod ha hb)
  rw [hab, sub_self, zero_sub, norm_neg] at h1
  have h2 : ‖a - b‖ ≤ K * ‖f' (a - b)‖ := by
    have h3 := hK.le_mul_dist (a - b) 0
    rwa [dist_zero_right, map_zero, dist_zero_right] at h3
  have h4 : ‖a - b‖ ≤ K * (K + 1 : ℝ)⁻¹ * ‖a - b‖ := by
    rw [mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 K.2)
  have h5 : (K : ℝ) * (K + 1 : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have h6 : ‖a - b‖ = 0 := by
    by_contra h0
    have h7 : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h8 := mul_lt_mul_of_pos_right h5 h7
    rw [one_mul] at h8
    exact absurd h4 (not_le.mpr h8)
  exact sub_eq_zero.mp (norm_eq_zero.mp h6)

namespace Planar

def centre : ℝ × ℝ := (0, height 0 / 2)

def shifted : Set (ℝ × ℝ) := (fun w => w - centre) '' base

def level (z : ℝ × ℝ) : ℝ := gauge shifted (z - centre)

def boundaryLoop (s : I) : ℝ × ℝ :=
  if (s : ℝ) ≤ 1 / 2 then (4 * s - 1, 0) else (3 - 4 * s, height (3 - 4 * s))

theorem height_zero_pos : 0 < height 0 := height_pos ⟨by norm_num, by norm_num⟩

def inner : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 < height z.1}

theorem isOpen_inner : IsOpen inner :=
  (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (contDiff_height.continuous.comp continuous_fst))

theorem centre_mem_inner : centre ∈ inner := by
  have := height_zero_pos
  refine ⟨?_, ?_⟩
  · change 0 < height 0 / 2
    positivity
  · change height 0 / 2 < height 0
    linarith

theorem interior_base : interior base = inner := by
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    isOpen_inner)
  have hzb : z ∈ base := interior_subset hz
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), (z.1, z.2 + t) ∈ base := by
    have h : Continuous fun t : ℝ => ((z.1, z.2 + t) : ℝ × ℝ) := by fun_prop
    refine h.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp ?_)
    rw [add_zero]
    exact hz
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hn
  have h1 := h (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have h2 := h (y := -(ε / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
  have h3 : z.2 + ε / 2 ≤ height z.1 := h1.2
  have h4 : 0 ≤ z.2 + -(ε / 2) := h2.1
  exact ⟨by linarith, by linarith⟩

theorem convex_shifted : Convex ℝ shifted := by
  have h : shifted = (fun w => -centre + w) '' base := by
    simp only [shifted, sub_eq_neg_add]
  rw [h]
  exact convex_base.translate _

theorem isCompact_shifted : IsCompact shifted :=
  isCompact_base.image (continuous_id.sub continuous_const)

theorem shifted_mem_nhds : shifted ∈ 𝓝 (0 : ℝ × ℝ) := by
  have h : (fun w : ℝ × ℝ => w + centre) ⁻¹' inner ∈ 𝓝 (0 : ℝ × ℝ) := by
    refine (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_inner.mem_nhds ?_)
    change (0 : ℝ × ℝ) + centre ∈ inner
    rw [zero_add]
    exact centre_mem_inner
  refine mem_of_superset h fun w hw => ⟨w + centre, ⟨hw.1.le, hw.2.le⟩, add_sub_cancel_right _ _⟩

theorem continuous_level : Continuous level :=
  (continuous_gauge convex_shifted shifted_mem_nhds).comp (continuous_id.sub continuous_const)

theorem level_nonneg (z : ℝ × ℝ) : 0 ≤ level z := gauge_nonneg _

theorem mem_shifted {z : ℝ × ℝ} : z - centre ∈ shifted ↔ z ∈ base :=
  (sub_left_injective (b := centre)).mem_set_image

theorem level_le_one {z : ℝ × ℝ} : level z ≤ 1 ↔ z ∈ base := by
  rw [level, gauge_le_one_iff_mem_closure convex_shifted shifted_mem_nhds,
    isCompact_shifted.isClosed.closure_eq, mem_shifted]

theorem level_lt_one {z : ℝ × ℝ} : level z < 1 ↔ z ∈ inner := by
  rw [level, gauge_lt_one_iff_mem_interior convex_shifted shifted_mem_nhds, ← interior_base]
  have h : shifted = Homeomorph.subRight centre '' base := rfl
  rw [h, ← Homeomorph.image_interior]
  exact (Homeomorph.subRight centre).injective.mem_set_image

theorem level_scale {t : ℝ} (ht : 0 ≤ t) (z : ℝ × ℝ) :
    level (centre + t • (z - centre)) = t * level z := by
  rw [level, level, add_sub_cancel_left, gauge_smul_of_nonneg ht, smul_eq_mul]

theorem level_eq_zero {z : ℝ × ℝ} : level z = 0 ↔ z = centre := by
  rw [level, gauge_eq_zero (absorbent_nhds_zero shifted_mem_nhds)
    (NormedSpace.isVonNBounded_iff ℝ |>.mpr isCompact_shifted.isBounded), sub_eq_zero]

theorem continuous_boundaryLoop : Continuous boundaryLoop := by
  have hh := contDiff_height.continuous
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
    fun s hs => ?_
  have h1 : (4 : ℝ) * s - 1 = 1 := by rw [hs]; norm_num
  have h2 : (3 : ℝ) - 4 * s = 1 := by rw [hs]; norm_num
  rw [h1, h2, height_one]

theorem boundaryLoop_zero : boundaryLoop 0 = (-1, 0) := by
  simp [boundaryLoop]

theorem boundaryLoop_one : boundaryLoop 1 = (-1, 0) := by
  have h : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [boundaryLoop, Set.Icc.coe_one, h, ite_false]
  norm_num [height_neg_one]

theorem boundaryLoop_cases (s : I) :
    (∃ x ∈ Icc (-1 : ℝ) 1, boundaryLoop s = (x, 0) ∧ x = 4 * s - 1 ∧ (s : ℝ) ≤ 1 / 2) ∨
    (∃ x ∈ Icc (-1 : ℝ) 1, boundaryLoop s = (x, height x) ∧ x = 3 - 4 * s ∧ 1 / 2 < (s : ℝ)) := by
  have h0 := s.2.1
  have h1 := s.2.2
  by_cases h : (s : ℝ) ≤ 1 / 2
  · exact Or.inl ⟨_, ⟨by linarith, by linarith⟩, ite_eq_left h, rfl, h⟩
  · have h' := not_le.mp h
    exact Or.inr ⟨_, ⟨by linarith, by linarith⟩, ite_eq_right h, rfl, h'⟩

theorem height_nonneg {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ height x := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, height_neg_one]
  rcases hx.2.eq_or_lt with h' | h'
  · rw [h', height_one]
  exact (height_pos ⟨h, h'⟩).le

theorem level_boundaryLoop (s : I) : level (boundaryLoop s) = 1 := by
  have hm : boundaryLoop s ∈ base ∧ boundaryLoop s ∉ inner := by
    rcases boundaryLoop_cases s with ⟨x, hx, h, -⟩ | ⟨x, hx, h, -⟩
    · rw [h]
      exact ⟨⟨le_rfl, height_nonneg hx⟩, fun hc => lt_irrefl _ hc.1⟩
    · rw [h]
      exact ⟨⟨height_nonneg hx, le_rfl⟩, fun hc => lt_irrefl _ hc.2⟩
  exact le_antisymm (level_le_one.mpr hm.1) (not_lt.mp fun h => hm.2 (level_lt_one.mp h))

theorem exists_boundaryLoop_eq {z : ℝ × ℝ} (hz : level z = 1) : ∃ s, boundaryLoop s = z := by
  have hb : z ∈ base := level_le_one.mp hz.le
  have hi : z ∉ inner := fun h => (level_lt_one.mpr h).ne hz
  have hx : z.1 ∈ Icc (-1 : ℝ) 1 := (base_subset hb).1
  rcases hb.1.eq_or_lt with h | h
  · refine ⟨⟨(z.1 + 1) / 4, by constructor <;> linarith [hx.1, hx.2]⟩, ?_⟩
    have h1 : (z.1 + 1) / 4 ≤ 1 / 2 := by linarith [hx.2]
    rw [boundaryLoop, ite_eq_left h1]
    refine Prod.ext ?_ h
    change 4 * ((z.1 + 1) / 4) - 1 = z.1
    ring
  · have h2 : z.2 = height z.1 := le_antisymm hb.2 (not_lt.mp fun h' => hi ⟨h, h'⟩)
    have h3 : z.1 < 1 := by
      refine hx.2.lt_of_ne fun h' => ?_
      rw [h2, h', height_one] at h
      exact lt_irrefl _ h
    refine ⟨⟨(3 - z.1) / 4, by constructor <;> linarith [hx.1, hx.2]⟩, ?_⟩
    have h1 : ¬ (3 - z.1) / 4 ≤ 1 / 2 := by linarith
    have h4 : (3 : ℝ) - 4 * ((3 - z.1) / 4) = z.1 := by ring
    rw [boundaryLoop, ite_eq_right h1]
    change (3 - 4 * ((3 - z.1) / 4), height (3 - 4 * ((3 - z.1) / 4))) = z
    rw [h4, ← h2]

theorem boundaryLoop_eq {s t : I} (h : boundaryLoop s = boundaryLoop t) :
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  have key : ∀ s t : I, (s : ℝ) ≤ 1 / 2 → 1 / 2 < (t : ℝ) → boundaryLoop s = boundaryLoop t →
      s = 0 ∧ t = 1 := by
    intro s t hs ht h
    have hs0 := s.2.1
    have ht1 := t.2.2
    rw [boundaryLoop, boundaryLoop, ite_eq_left hs, ite_eq_right (not_le.mpr ht)] at h
    have h1 : 4 * (s : ℝ) - 1 = 3 - 4 * t := congrArg Prod.fst h
    have h2 : (0 : ℝ) = height (3 - 4 * t) := congrArg Prod.snd h
    have h3 : (3 : ℝ) - 4 * t = -1 := by
      by_contra h4
      have h5 : (3 : ℝ) - 4 * t ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne (by linarith) (Ne.symm h4), by linarith⟩
      exact (height_pos h5).ne h2
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
      Subtype.ext (show (t : ℝ) = 1 by linarith)⟩
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs <;> rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · rw [boundaryLoop, boundaryLoop, ite_eq_left hs, ite_eq_left ht] at h
    have h1 : 4 * (s : ℝ) - 1 = 4 * t - 1 := congrArg Prod.fst h
    exact Or.inl (Subtype.ext (by linarith))
  · obtain ⟨h1, h2⟩ := key s t hs ht h
    exact Or.inr ⟨Or.inl h1, Or.inr h2⟩
  · obtain ⟨h1, h2⟩ := key t s ht hs h.symm
    exact Or.inr ⟨Or.inr h2, Or.inl h1⟩
  · rw [boundaryLoop, boundaryLoop, ite_eq_right (not_le.mpr hs),
      ite_eq_right (not_le.mpr ht)] at h
    have h1 : 3 - 4 * (s : ℝ) = 3 - 4 * t := congrArg Prod.fst h
    exact Or.inl (Subtype.ext (by linarith))

open Classical in
theorem exists_disk_of_null {Y : Type*} [TopologicalSpace Y] {y : Y} (ℓ : Path y y)
    (h : ℓ.Homotopic (Path.refl y)) :
    ∃ F : ℝ × ℝ → Y, ContinuousOn F base ∧ ∀ s, F (boundaryLoop s) = ℓ s := by
  obtain ⟨H⟩ := h
  set Q : I × I → base := fun p => ⟨centre + (p.1 : ℝ) • (boundaryLoop p.2 - centre), by
    rw [← level_le_one, level_scale p.1.2.1, level_boundaryLoop, mul_one]
    exact p.1.2.2⟩ with hQ
  have hQc : Continuous Q := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_boundaryLoop.comp continuous_snd).sub continuous_const))
  have hQs : Surjective Q := by
    rintro ⟨z, hz⟩
    by_cases h0 : level z = 0
    · refine ⟨(0, 0), Subtype.ext ?_⟩
      change centre + (0 : ℝ) • (boundaryLoop 0 - centre) = z
      rw [zero_smul, add_zero, level_eq_zero.mp h0]
    have hpos : 0 < level z := lt_of_le_of_ne (level_nonneg z) (Ne.symm h0)
    set p : ℝ × ℝ := centre + (level z)⁻¹ • (z - centre) with hp
    have hp1 : level p = 1 := by
      rw [hp, level_scale (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ h0]
    obtain ⟨s, hs⟩ := exists_boundaryLoop_eq hp1
    refine ⟨(⟨level z, level_nonneg z, level_le_one.mpr hz⟩, s), Subtype.ext ?_⟩
    change centre + level z • (boundaryLoop s - centre) = z
    rw [hs, hp, add_sub_cancel_left, smul_inv_smul₀ h0, add_sub_cancel]
  set Q' : C(I × I, base) := ⟨Q, hQc⟩ with hQ'
  have hq : IsQuotientMap Q' := hQc.isClosedMap.isQuotientMap hQc hQs
  set G : C(I × I, Y) := ⟨fun p => H (σ p.1, p.2), H.continuous.comp
    ((continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩ with hG
  have hfac : FactorsThrough G Q' := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ he
    have he' : centre + (t : ℝ) • (boundaryLoop s - centre) =
        centre + (t' : ℝ) • (boundaryLoop s' - centre) := congrArg Subtype.val he
    have ht : (t : ℝ) = t' := by
      have h1 := congrArg level he'
      rwa [level_scale t.2.1, level_scale t'.2.1, level_boundaryLoop, level_boundaryLoop,
        mul_one, mul_one] at h1
    obtain rfl : t = t' := Subtype.ext ht
    change H (σ t, s) = H (σ t, s')
    by_cases h0 : (t : ℝ) = 0
    · have h1 : σ t = 1 := Subtype.ext (by rw [coe_symm_eq, h0, sub_zero, Set.Icc.coe_one])
      rw [h1, H.apply_one, H.apply_one]
      rfl
    have hb : boundaryLoop s = boundaryLoop s' := by
      have h1 := smul_right_injective (ℝ × ℝ) h0 (add_left_cancel he')
      exact sub_left_injective h1
    rcases boundaryLoop_eq hb with rfl | ⟨h1, h2⟩
    · rfl
    have h3 : ∀ u : I, u = 0 ∨ u = 1 → H (σ t, u) = y := by
      rintro u (rfl | rfl)
      · exact (H.source _).trans rfl
      · exact (H.target _).trans rfl
    rw [h3 s h1, h3 s' h2]
  set F' : C(base, Y) := hq.lift G hfac with hF'
  have hF'Q : ∀ p, F' (Q' p) = G p := fun p => by
    have h1 := DFunLike.congr_fun (hq.lift_comp G hfac) p
    exact h1
  refine ⟨fun z => if hz : z ∈ base then F' ⟨z, hz⟩ else y, ?_, fun s => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : base.domRestrict (fun z => if hz : z ∈ base then F' ⟨z, hz⟩ else y) = F' := by
      funext z
      exact dite_eq_left z.2
    rw [h1]
    exact F'.continuous
  · have hm : boundaryLoop s ∈ base := level_le_one.mp (level_boundaryLoop s).le
    have h1 : (⟨boundaryLoop s, hm⟩ : base) = Q' (1, s) := by
      refine Subtype.ext ?_
      change boundaryLoop s = centre + ((1 : I) : ℝ) • (boundaryLoop s - centre)
      rw [Set.Icc.coe_one, one_smul, add_sub_cancel]
    change (if hz : boundaryLoop s ∈ base then F' ⟨boundaryLoop s, hz⟩ else y) = ℓ s
    rw [dite_eq_left hm, h1, hF'Q]
    change H (σ 1, s) = ℓ s
    rw [symm_one, H.apply_zero]
    rfl

end Planar

variable {EV V EM M EN N : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
  [FiniteDimensional ℝ EV] [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace M]
  [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace N]
  [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N] {i : M → V} {j : N → V}

namespace Ambient

variable (A : Ambient EV V)

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem injective_mfderiv_iff_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → V} {z : E} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EV) ∞ φ z) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EV) φ z) ↔ Injective (fderiv ℝ (A.e ∘ φ) z) := by
  have h1 := mfderiv_comp z (g := A.e) (f := φ)
    (A.contMDiff.mdifferentiableAt (x := φ z) (by simp)) (hφ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h1
  constructor
  · intro h a b hab
    refine h (A.injective_mfderiv (φ z) ?_)
    exact (DFunLike.congr_fun h1 a).symm.trans (hab.trans (DFunLike.congr_fun h1 b))
  · intro h a b hab
    refine h ?_
    exact (DFunLike.congr_fun h1 a).trans ((congrArg _ hab).trans (DFunLike.congr_fun h1 b).symm)

include A in
omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem exists_injOn_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → V} {z : E} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EV) ∞ φ z)
    (hi : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EV) φ z)) : ∃ u ∈ 𝓝 z, InjOn φ u := by
  have h1 : ContDiffAt ℝ ∞ (A.e ∘ φ) z :=
    contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp z hφ)
  obtain ⟨u, hu, hinj⟩ := exists_injOn_nhds_of_injective_fderiv
    (h1.hasStrictFDerivAt (by simp)) ((A.injective_mfderiv_iff_fderiv hφ).mp hi)
  exact ⟨u, hu, fun a ha b hb h => hinj ha hb (congrArg A.e h)⟩

end Ambient

omit [FiniteDimensional ℝ EN] [IsManifold 𝓘(ℝ, EN) ∞ N] in
theorem exists_disk [T2Space V] (A : Ambient EV V) (AM : Ambient EM M)
    {r s : ℕ} (D : SheetData (EV := EV) (EM := EM) (EN := EN) r s i j)
    {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
    {hB : A.IsForm B} (Ann : Annulus A D hB) (h4 : 4 < finrank ℝ EV)
    (hcodim : 2 + finrank ℝ EM < finrank ℝ EV) (hjc : IsClosed (range j))
    (hπ : ∀ v : ↥(range j)ᶜ, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range j)ᶜ, V)) v))
    (hnull : ∃ (x : V) (p : Path x x), p.Homotopic (Path.refl x) ∧
      ∀ t, p t = Ann.map (Planar.boundaryLoop t)) :
    ∃ (φ : ℝ × ℝ → V) (U : Set (ℝ × ℝ)), IsOpen U ∧ Planar.base ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ φ U ∧
      (∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) φ z)) ∧ InjOn φ U ∧
      (∀ z, Planar.level z = 1 → φ =ᶠ[𝓝 z] Ann.map) ∧
      (∀ z ∈ U, φ z ∈ range i ↔ z.2 = 0) ∧ ∀ z ∈ U, φ z ∈ range j ↔ z.2 = Planar.height z.1 := by
  set g := Ann.map with hg
  set b := Planar.boundaryLoop with hb
  set c := Planar.centre with hc
  set lv := Planar.level with hlv
  have hlc : Continuous lv := Planar.continuous_level
  set Fr : Set (ℝ × ℝ) := {z | lv z = 1} with hFr
  have hbig : IsCompact {z | lv z ≤ 2} := by
    have hsub : {z | lv z ≤ 2} ⊆ (fun w => c + (2 : ℝ) • (w - c)) '' Planar.base := by
      intro z hz
      refine ⟨c + (2 : ℝ)⁻¹ • (z - c), Planar.level_le_one.mp ?_, ?_⟩
      · rw [hc, Planar.level_scale (by norm_num)]
        have : lv z ≤ 2 := hz
        change (2 : ℝ)⁻¹ * lv z ≤ 1
        linarith
      · change c + (2 : ℝ) • (c + (2 : ℝ)⁻¹ • (z - c) - c) = z
        rw [add_sub_cancel_left, smul_inv_smul₀ two_ne_zero, add_sub_cancel]
    exact (Planar.isCompact_base.image (continuous_const.add
      ((continuous_id.sub continuous_const).const_smul (2 : ℝ)))).of_isClosed_subset
      (isClosed_le hlc continuous_const) hsub
  have hFrc : IsCompact Fr := hbig.of_isClosed_subset (isClosed_eq hlc continuous_const)
    fun z hz => by
      have h : lv z = 1 := hz
      exact show lv z ≤ 2 by linarith
  have hfr : ∀ z ∈ Fr, ∃ x ∈ Icc (-1 : ℝ) 1, z = (x, 0) ∨ z = (x, Planar.height x) := by
    intro z hz
    obtain ⟨t, ht⟩ := Planar.exists_boundaryLoop_eq hz
    rcases Planar.boundaryLoop_cases t with ⟨x, hx, h, -⟩ | ⟨x, hx, h, -⟩
    · exact ⟨x, hx, Or.inl (ht.symm.trans h)⟩
    · exact ⟨x, hx, Or.inr (ht.symm.trans h)⟩
  have hdom : ∀ z ∈ Fr, z ∈ Ann.domain := by
    intro z hz
    obtain ⟨x, hx, rfl | rfl⟩ := hfr z hz
    · exact Ann.lower_subset x hx
    · exact Ann.upper_subset x hx
  have hsmg : ∀ z ∈ Ann.domain, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ g z := fun z hz =>
    Ann.contMDiffOn.contMDiffAt (Ann.isOpen_domain.mem_nhds hz)
  have himm : ∀ z ∈ Fr, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) g z) := by
    intro z hz
    obtain ⟨x, hx, rfl | rfl⟩ := hfr z hz
    · exact Ann.injective_lower x hx
    · exact Ann.injective_upper x hx
  have hmem : ∀ z ∈ Fr, ∀ᶠ y in 𝓝 z,
      (g y ∈ range i ↔ y.2 = 0) ∧ (g y ∈ range j ↔ y.2 = Planar.height y.1) := by
    intro z hz
    obtain ⟨x, hx, rfl | rfl⟩ := hfr z hz
    · exact Ann.mem_lower x hx
    · exact Ann.mem_upper x hx
  have hcoreL : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft :=
    fun t ht => D.core_left ⟨ht, rfl⟩
  have hcoreR : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight :=
    fun t ht => D.core_right ⟨ht, rfl⟩
  have al : ∀ x ∈ Icc (-1 : ℝ) 1, g (x, 0) = i (D.tubeLeft (x, 0)) := Ann.apply_lower
  have au : ∀ x ∈ Icc (-1 : ℝ) 1, g (x, Planar.height x) = j (D.tubeRight (x, 0)) :=
    Ann.apply_upper
  have h1I : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h2I : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hLL : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, g (x, 0) = g (y, 0) → x = y := by
    intro x hx y hy h
    rw [al x hx, al y hy] at h
    exact congrArg Prod.fst (D.isChartEmbedding_left.injOn (hcoreL x hx) (hcoreL y hy)
      (D.embedding_left.injective h))
  have hUU : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      g (x, Planar.height x) = g (y, Planar.height y) → x = y := by
    intro x hx y hy h
    rw [au x hx, au y hy] at h
    exact congrArg Prod.fst (D.isChartEmbedding_right.injOn (hcoreR x hx) (hcoreR y hy)
      (D.embedding_right.injective h))
  have hLU : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      g (x, 0) = g (y, Planar.height y) → ((x, 0) : ℝ × ℝ) = (y, Planar.height y) := by
    intro x hx y hy h
    have h' := h
    rw [al x hx, au y hy] at h'
    have hend : ∀ t ∈ Icc (-1 : ℝ) 1, t ∉ Ioo (-1 : ℝ) 1 → t = -1 ∨ t = 1 := by
      intro t ht h
      rcases ht.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      rcases ht.2.eq_or_lt with h2 | h2
      · exact Or.inr h2
      exact absurd ⟨h1, h2⟩ h
    have hx' := hend x hx fun hc => D.miss_left x hc ⟨_, h'.symm⟩
    have hy' := hend y hy fun hc => D.miss_right y hc ⟨_, h'⟩
    have hm : i (D.tubeLeft (-1, 0)) = j (D.tubeRight (-1, 0)) :=
      D.cornerNeg_zero.1.symm.trans D.cornerNeg_zero.2
    have hp : i (D.tubeLeft (1, 0)) = j (D.tubeRight (1, 0)) :=
      D.cornerPos_zero.1.symm.trans D.cornerPos_zero.2
    have hxy : x = y := by
      refine hLL x hx y hy ?_
      rw [h]
      rcases hy' with rfl | rfl
      · rw [Planar.height_neg_one]
      · rw [Planar.height_one]
    subst hxy
    rcases hx' with rfl | rfl
    · rw [Planar.height_neg_one]
    · rw [Planar.height_one]
  have hFri : InjOn g Fr := by
    intro a ha b' hb' h
    obtain ⟨x, hx, rfl | rfl⟩ := hfr a ha <;> obtain ⟨y, hy, rfl | rfl⟩ := hfr b' hb'
    · rw [hLL x hx y hy h]
    · exact hLU x hx y hy h
    · exact (hLU y hy x hx h.symm).symm
    · rw [hUU x hx y hy h]
  obtain ⟨T0, hT0, hT0i⟩ := hFri.exists_mem_nhdsSet hFrc
    (fun z hz => (hsmg z (hdom z hz)).continuousAt)
    fun z hz => A.exists_injOn_nhds (hsmg z (hdom z hz)) (himm z hz)
  set N0 : Set (ℝ × ℝ) := {y | y ∈ Ann.domain ∧
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) g y) ∧
    (g y ∈ range i ↔ y.2 = 0) ∧ (g y ∈ range j ↔ y.2 = Planar.height y.1)} with hN0
  set N : Set (ℝ × ℝ) := interior N0 ∩ interior T0 with hN
  have hNo : IsOpen N := isOpen_interior.inter isOpen_interior
  have hFrN : Fr ⊆ N := by
    intro z hz
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,
      mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hT0 z hz)⟩
    have hd := hdom z hz
    have he : ContDiffOn ℝ ∞ (A.e ∘ g) Ann.domain :=
      contMDiffOn_iff_contDiffOn.mp (A.contMDiff.comp_contMDiffOn Ann.contMDiffOn)
    have hopen : IsOpen (Ann.domain ∩ fderiv ℝ (A.e ∘ g) ⁻¹'
        {L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin A.N) | Injective L}) :=
      (he.continuousOn_fderiv_of_isOpen Ann.isOpen_domain (by simp)).isOpen_inter_preimage
        Ann.isOpen_domain ContinuousLinearMap.isOpen_injective
    have h1 := hopen.mem_nhds ⟨hd, (A.injective_mfderiv_iff_fderiv (hsmg z hd)).mp (himm z hz)⟩
    filter_upwards [h1, hmem z hz] with y h2 h3
    exact ⟨h2.1, (A.injective_mfderiv_iff_fderiv (hsmg y h2.1)).mpr h2.2, h3⟩
  have hNN : ∀ y ∈ N, y ∈ N0 := fun y hy => interior_subset hy.1
  have hgN : InjOn g N := hT0i.mono (inter_subset_right.trans interior_subset)
  obtain ⟨ε, hε, hε1, hεN⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ z, |lv z - 1| ≤ ε → z ∈ N := by
    have hS : IsCompact ({z | lv z ≤ 2} \ N) := hbig.diff hNo
    rcases ({z | lv z ≤ 2} \ N).eq_empty_or_nonempty with h | h
    · refine ⟨1 / 2, by norm_num, le_rfl, fun z hz => ?_⟩
      by_contra hzN
      have h2 : lv z ≤ 2 := by
        have := (abs_le.mp hz).2
        linarith
      exact (h ▸ ⟨h2, hzN⟩ : z ∈ (∅ : Set (ℝ × ℝ)))
    · obtain ⟨z0, hz0, hmin⟩ := hS.exists_isMinOn h
        (continuous_abs.comp (hlc.sub continuous_const)).continuousOn
      have h0 : 0 < |lv z0 - 1| :=
        abs_pos.mpr (sub_ne_zero.mpr fun h => hz0.2 (hFrN h))
      refine ⟨min (|lv z0 - 1| / 2) (1 / 2), lt_min (by positivity) (by norm_num),
        min_le_right _ _, fun z hz => ?_⟩
      by_contra hzN
      have h2 : lv z ≤ 2 := by
        have := (abs_le.mp (hz.trans (min_le_right _ _))).2
        linarith
      have h3 : |lv z0 - 1| ≤ |lv z - 1| := hmin ⟨h2, hzN⟩
      have h5 := h3.trans (hz.trans (min_le_left _ _))
      linarith
  set lo : ℝ := 1 - ε / 2 with hlo
  have hlo0 : 0 < lo := by
    rw [hlo]
    linarith
  have hlo1 : lo < 1 := by
    rw [hlo]
    linarith
  set L : Set (ℝ × ℝ) := {z | lo ≤ lv z ∧ lv z ≤ 1 + ε / 2} with hL
  have hLN : L ⊆ N := by
    intro z hz
    refine hεN z (abs_le.mpr ⟨?_, ?_⟩)
    · have := hz.1
      rw [hlo] at this
      linarith
    · have := hz.2
      linarith
  have hLc : IsCompact L := hbig.of_isClosed_subset
    ((isClosed_le continuous_const hlc).inter (isClosed_le hlc continuous_const))
    fun z hz => by
      have := hz.2
      exact show lv z ≤ 2 by linarith
  have hgc : ContinuousOn g N := fun z hz => (hsmg z (hNN z hz).1).continuousAt.continuousWithinAt
  have hscale : ∀ (t : ℝ), 0 ≤ t → ∀ z, lv (c + t • (z - c)) = t * lv z := fun t ht z =>
    Planar.level_scale ht z
  have hpt : ∀ (t : ℝ) (z : ℝ × ℝ), c + t • (z - c) - c = t • (z - c) := fun t z =>
    add_sub_cancel_left _ _
  have hb1 : ∀ t, lv (b t) = 1 := Planar.level_boundaryLoop
  obtain ⟨x, p, hp, hpb⟩ := hnull
  obtain ⟨G, hG, hGb⟩ := Planar.exists_disk_of_null p hp
  have hGg : ∀ q, lv q = 1 → G q = g q := by
    intro q hq
    obtain ⟨t, rfl⟩ := Planar.exists_boundaryLoop_eq hq
    rw [hGb t, hpb t]
  set E : Set (ℝ × ℝ) := (fun w => c + lo • (w - c)) '' Planar.base with hE
  have hEl : ∀ z, z ∈ E ↔ lv z ≤ lo := by
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hscale lo hlo0.le]
      exact mul_le_of_le_one_right hlo0.le (Planar.level_le_one.mpr hw)
    · intro hz
      refine ⟨c + lo⁻¹ • (z - c), Planar.level_le_one.mp ?_, ?_⟩
      · change lv (c + lo⁻¹ • (z - c)) ≤ 1
        rw [hscale _ (inv_nonneg.mpr hlo0.le), inv_mul_le_iff₀ hlo0, mul_one]
        exact hz
      · change c + lo • (c + lo⁻¹ • (z - c) - c) = z
        rw [hpt, smul_inv_smul₀ hlo0.ne', add_sub_cancel]
  set k : ℝ × ℝ → ℝ := fun z => (1 - (2 * lv z / lo - 1) * (1 - lo)) / lv z with hk
  set G2 : ℝ × ℝ → V := fun z =>
    if lv z ≤ lo / 2 then G (c + (2 / lo) • (z - c)) else g (c + k z • (z - c)) with hG2
  have hklv : ∀ z, lo / 2 ≤ lv z → lv z ≤ lo →
      lv (c + k z • (z - c)) = 1 - (2 * lv z / lo - 1) * (1 - lo) ∧
      lo ≤ lv (c + k z • (z - c)) ∧ lv (c + k z • (z - c)) ≤ 1 := by
    intro z h1 h2
    have h0 : 0 < lv z := lt_of_lt_of_le (by positivity) h1
    have h3 : 0 ≤ 2 * lv z / lo - 1 := by
      rw [sub_nonneg, le_div_iff₀ hlo0]
      linarith
    have h4 : 2 * lv z / lo - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hlo0]
      linarith
    have h5 : (2 * lv z / lo - 1) * (1 - lo) ≤ 1 - lo :=
      mul_le_of_le_one_left (by linarith) h4
    have h6 : 0 ≤ (2 * lv z / lo - 1) * (1 - lo) := mul_nonneg h3 (by linarith)
    have h7 : lv (c + k z • (z - c)) = 1 - (2 * lv z / lo - 1) * (1 - lo) := by
      rw [hscale _ (div_nonneg (by linarith) h0.le)]
      exact div_mul_cancel₀ _ h0.ne'
    exact ⟨h7, by rw [h7]; linarith, by rw [h7]; linarith⟩
  have hkL : ∀ z, lo / 2 ≤ lv z → lv z ≤ lo → c + k z • (z - c) ∈ N := by
    intro z h1 h2
    obtain ⟨-, h3, h4⟩ := hklv z h1 h2
    exact hLN ⟨h3, h4.trans (by linarith)⟩
  have hG2c : ContinuousOn G2 E := by
    refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · have h1 : lv z = lo / 2 := frontier_le_subset_eq hlc continuous_const hz.2
      have h2 : lv (c + (2 / lo) • (z - c)) = 1 := by
        rw [hscale _ (by positivity), h1]
        field_simp
      have h3 : k z = 2 / lo := by
        rw [hk]
        dsimp only
        rw [h1]
        field_simp
        ring
      rw [hGg _ h2, h3]
    · have hcl : closure {z | lv z ≤ lo / 2} = {z | lv z ≤ lo / 2} :=
        (isClosed_le hlc continuous_const).closure_eq
      rw [hcl]
      refine hG.comp (continuous_const.add ((continuous_id.sub continuous_const).const_smul
        (2 / lo))).continuousOn fun z hz => Planar.level_le_one.mp ?_
      change lv (c + (2 / lo) • (z - c)) ≤ 1
      rw [hscale _ (by positivity), div_mul_eq_mul_div, div_le_one hlo0]
      have : lv z ≤ lo / 2 := hz.2
      linarith
    · have hsub : E ∩ closure {z | ¬ lv z ≤ lo / 2} ⊆ {z | lo / 2 ≤ lv z ∧ lv z ≤ lo} := by
        intro z hz
        refine ⟨?_, (hEl z).mp hz.1⟩
        exact closure_minimal (fun y (hy : ¬ lv y ≤ lo / 2) => (not_le.mp hy).le)
          (isClosed_le continuous_const hlc) hz.2
      refine ContinuousOn.mono ?_ hsub
      refine hgc.comp ?_ fun z hz => hkL z hz.1 hz.2
      have hne : ∀ z ∈ {z | lo / 2 ≤ lv z ∧ lv z ≤ lo}, lv z ≠ 0 := fun z hz =>
        (lt_of_lt_of_le (by positivity : 0 < lo / 2) hz.1).ne'
      have hkc : ContinuousOn k {z | lo / 2 ≤ lv z ∧ lv z ≤ lo} :=
        (continuousOn_const.sub ((((continuousOn_const.mul hlc.continuousOn).div_const lo).sub
          continuousOn_const).mul continuousOn_const)).div hlc.continuousOn hne
      exact continuousOn_const.add (hkc.smul (continuousOn_id.sub continuousOn_const))
  have hG2b : ∀ z, lv z = lo → G2 z = g z := by
    intro z hz
    have h1 : ¬ lv z ≤ lo / 2 := by
      rw [hz]
      exact not_le.mpr (by linarith)
    have h2 : k z = 1 := by
      rw [hk]
      dsimp only
      rw [hz]
      field_simp
      ring
    change (if lv z ≤ lo / 2 then _ else g (c + k z • (z - c))) = g z
    rw [ite_eq_right h1, h2, one_smul, add_sub_cancel]
  have hEc : Convex ℝ E := by
    have h : E = (fun w => (1 - lo) • c + w) '' ((fun w : ℝ × ℝ => lo • w) '' Planar.base) := by
      rw [hE, image_image]
      refine image_congr fun w _ => ?_
      module
    rw [h]
    exact ((Planar.convex_base.is_linear_image
      (LinearMap.lsmul ℝ (ℝ × ℝ) lo).isLinear)).translate _
  have hq : ∀ t, c + lo • (b t - c) ∈ E := fun t =>
    ⟨b t, Planar.level_le_one.mp (hb1 t).le, rfl⟩
  have : ContractibleSpace E := hEc.contractibleSpace ⟨_, hq 0⟩
  let ℓE : Path (⟨c + lo • (b 0 - c), hq 0⟩ : E) ⟨c + lo • (b 0 - c), hq 0⟩ :=
    { toFun := fun t => ⟨c + lo • (b t - c), hq t⟩
      continuous_toFun := (continuous_const.add ((Planar.continuous_boundaryLoop.sub
        continuous_const).const_smul lo)).subtype_mk _
      source' := rfl
      target' := by
        refine Subtype.ext ?_
        change c + lo • (b 1 - c) = c + lo • (b 0 - c)
        rw [hb, Planar.boundaryLoop_one, Planar.boundaryLoop_zero] }
  have hℓE : ℓE.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  set G3 : C(E, V) := ⟨E.domRestrict G2, hG2c.domRestrict⟩ with hG3
  have hℓ1 := hℓE.map G3
  have hlvq : ∀ t, lv (c + lo • (b t - c)) = lo := fun t => by
    rw [hscale _ hlo0.le, hb1, mul_one]
  have hℓ1v : ∀ t, ℓE.map G3.continuous t = g (c + lo • (b t - c)) := fun t =>
    hG2b _ (hlvq t)
  have hℓ1j : ∀ t, ℓE.map G3.continuous t ∈ (range j)ᶜ := by
    intro t
    rw [hℓ1v t]
    intro hcon
    have h1 : c + lo • (b t - c) ∈ N := hLN ⟨(hlvq t).ge, by rw [hlvq t]; linarith⟩
    have h2 : c + lo • (b t - c) ∈ Planar.inner :=
      Planar.level_lt_one.mp (show lv _ < 1 by rw [hlvq t]; exact hlo1)
    exact h2.2.ne ((hNN _ h1).2.2.2.mp hcon)
  set y0 : ↥(range j)ᶜ := ⟨G3 ⟨c + lo • (b 0 - c), hq 0⟩, by
    have h := hℓ1j 0
    rwa [(ℓE.map G3.continuous).source] at h⟩ with hy0
  let ℓ2 : Path y0 y0 :=
    { toFun := fun t => ⟨ℓE.map G3.continuous t, hℓ1j t⟩
      continuous_toFun := (ℓE.map G3.continuous).continuous.subtype_mk _
      source' := Subtype.ext (ℓE.map G3.continuous).source
      target' := Subtype.ext (ℓE.map G3.continuous).target }
  have hℓ2 : ℓ2.Homotopic (Path.refl y0) := by
    refine Path.Homotopic.Quotient.exact ?_
    have h1 : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range j)ᶜ, V)) y0
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ2)) = 1 := by
      have h2 : Path.Homotopic.Quotient.mk (ℓE.map G3.continuous) =
          Path.Homotopic.Quotient.mk (Path.refl (G3 ⟨c + lo • (b 0 - c), hq 0⟩)) :=
        Path.Homotopic.Quotient.eq.mpr hℓ1
      exact congrArg FundamentalGroup.fromPath h2
    have h3 := hπ y0 (h1.trans (map_one _).symm)
    exact congrArg FundamentalGroup.toPath h3
  obtain ⟨F2, hF2, hF2b⟩ := Planar.exists_disk_of_null ℓ2 hℓ2
  set f : ℝ × ℝ → V := fun z => if lv z ≤ lo then (F2 (c + lo⁻¹ • (z - c))).1 else g z with hf
  have hFin : ∀ z, lv z ≤ lo → c + lo⁻¹ • (z - c) ∈ Planar.base := by
    intro z hz
    refine Planar.level_le_one.mp ?_
    change lv (c + lo⁻¹ • (z - c)) ≤ 1
    rw [hscale _ (inv_nonneg.mpr hlo0.le), inv_mul_le_iff₀ hlo0, mul_one]
    exact hz
  have hfb : ∀ z, lv z = lo → (F2 (c + lo⁻¹ • (z - c))).1 = g z := by
    intro z hz
    have h1 : lv (c + lo⁻¹ • (z - c)) = 1 := by
      rw [hscale _ (inv_nonneg.mpr hlo0.le), hz, inv_mul_cancel₀ hlo0.ne']
    obtain ⟨t, ht⟩ := Planar.exists_boundaryLoop_eq h1
    have h2 : c + lo • (b t - c) = z := by
      rw [show b t = c + lo⁻¹ • (z - c) from ht, hpt, smul_inv_smul₀ hlo0.ne', add_sub_cancel]
    rw [← ht, hF2b t]
    change ℓE.map G3.continuous t = g z
    rw [hℓ1v t, h2]
  have hfc : ContinuousOn f Planar.base := by
    refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · exact hfb z (frontier_le_subset_eq hlc continuous_const hz.2)
    · have hcl : closure {z | lv z ≤ lo} = {z | lv z ≤ lo} :=
        (isClosed_le hlc continuous_const).closure_eq
      rw [hcl]
      refine continuous_subtype_val.comp_continuousOn (hF2.comp (continuous_const.add
        ((continuous_id.sub continuous_const).const_smul lo⁻¹)).continuousOn
        fun z hz => hFin z hz.2)
    · refine hgc.mono fun z hz => ?_
      have h1 : lo ≤ lv z := closure_minimal (fun y (hy : ¬ lv y ≤ lo) => (not_le.mp hy).le)
        (isClosed_le continuous_const hlc) hz.2
      have h2 : lv z ≤ 1 := Planar.level_le_one.mpr hz.1
      exact hLN ⟨h1, h2.trans (by linarith)⟩
  have hfg : EqOn g f (L ∩ Planar.base) := by
    intro z hz
    change g z = if lv z ≤ lo then (F2 (c + lo⁻¹ • (z - c))).1 else g z
    split_ifs with h
    · exact (hfb z (le_antisymm h hz.1.1)).symm
    · rfl
  set C : Set (ℝ × ℝ) := {z | lv z ≤ lo} with hC
  have hCb : C ⊆ Planar.base := fun z hz =>
    Planar.level_le_one.mp (le_trans (show lv z ≤ lo from hz) hlo1.le)
  have hCc : IsCompact C := Planar.isCompact_base.of_isClosed_subset
    (isClosed_le hlc continuous_const) hCb
  obtain ⟨a, ha, hai, haj, hag, har, haO⟩ := exists_disk_embedding A AM D.contMDiff_left h4 hcodim
    Planar.isCompact_base hLc hfc hNo hLN
    (fun z hz => (hsmg z (hNN z hz).1).contMDiffWithinAt)
    (fun z hz => (hNN z (hLN hz)).2.1) (hgN.mono hLN) hfg (ι := Unit) (C := fun _ => C)
    (O := fun _ => (range j)ᶜ) (fun _ => hCc) (fun _ => hCb) (fun _ => hjc.isOpen_compl)
    (fun _ z hz => by
      change (if lv z ≤ lo then (F2 (c + lo⁻¹ • (z - c))).1 else g z) ∈ (range j)ᶜ
      rw [ite_eq_left (show lv z ≤ lo from hz)]
      exact (F2 _).2)
  set φ : ℝ × ℝ → V := fun z => if lv z ≤ 1 then a z else g z with hφ
  have hφa : ∀ z, lv z ≤ 1 → φ z = a z := fun z hz => ite_eq_left hz
  have hφg : ∀ z, lo ≤ lv z → lv z ≤ 1 + ε / 2 → φ z = g z := by
    intro z h1 h2
    change (if lv z ≤ 1 then a z else g z) = g z
    split_ifs with h
    · exact hag ⟨h1, h2⟩
    · rfl
  have hgerm : ∀ z, lo < lv z → lv z < 1 + ε / 2 → φ =ᶠ[𝓝 z] g := by
    intro z h1 h2
    have ho : IsOpen {y | lo < lv y ∧ lv y < 1 + ε / 2} :=
      (isOpen_lt continuous_const hlc).inter (isOpen_lt hlc continuous_const)
    filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with y hy
    exact hφg y hy.1.le hy.2.le
  have hgerm' : ∀ z, lv z < 1 → φ =ᶠ[𝓝 z] a := by
    intro z h
    filter_upwards [(isOpen_lt hlc continuous_const).mem_nhds h] with y hy
    exact hφa y (le_of_lt hy)
  set P : Set (ℝ × ℝ) := {y | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ φ y ∧
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) φ y) ∧
    (φ y ∈ range i ↔ y.2 = 0) ∧ (φ y ∈ range j ↔ y.2 = Planar.height y.1)} with hP
  have hbaseP : ∀ z ∈ Planar.base, P ∈ 𝓝 z := by
    intro z hz
    have hz1 : lv z ≤ 1 := Planar.level_le_one.mpr hz
    rcases lt_or_ge lo (lv z) with h | h
    · have ho : IsOpen {y | lo < lv y ∧ lv y < 1 + ε / 2} :=
        (isOpen_lt continuous_const hlc).inter (isOpen_lt hlc continuous_const)
      filter_upwards [ho.mem_nhds ⟨h, by linarith⟩] with y hy
      have he := hgerm y hy.1 hy.2
      have hyN : y ∈ N := hLN ⟨hy.1.le, hy.2.le⟩
      have h0 := hNN y hyN
      refine ⟨(hsmg y h0.1).congr_of_eventuallyEq he, ?_, ?_⟩
      · rw [he.mfderiv_eq]
        exact h0.2.1
      · rw [he.self_of_nhds]
        exact h0.2.2
    · have h' : lv z < 1 := lt_of_le_of_lt h hlo1
      filter_upwards [ha z hz, (isOpen_lt hlc continuous_const).mem_nhds h'] with y h1 h2
      have h2' : lv y < 1 := h2
      have he := hgerm' y h2'
      have hyb : y ∈ Planar.base := Planar.level_le_one.mp h2'.le
      refine ⟨h1.congr_of_eventuallyEq he, ?_, ?_⟩
      · rw [he.mfderiv_eq]
        exact hai y hyb
      rcases lt_or_ge (lv y) lo with h3 | h3
      · have hyi : y ∈ Planar.inner := Planar.level_lt_one.mp h2'
        have h4' : φ y ∉ range i := by
          rw [he.self_of_nhds]
          exact har y hyb fun hc => (not_le.mpr h3) hc.1
        have h5 : φ y ∉ range j := by
          rw [he.self_of_nhds]
          exact haO () (show lv y ≤ lo from h3.le)
        exact ⟨iff_of_false h4' hyi.1.ne', iff_of_false h5 hyi.2.ne⟩
      · have h4' : lv y ≤ 1 + ε / 2 := by linarith
        rw [hφg y h3 h4']
        exact (hNN y (hLN ⟨h3, h4'⟩)).2.2
  have hφinj : InjOn φ Planar.base := by
    intro u hu v hv h
    rw [hφa u (Planar.level_le_one.mpr hu), hφa v (Planar.level_le_one.mpr hv)] at h
    exact haj hu hv h
  obtain ⟨T, hT, hTi⟩ := hφinj.exists_mem_nhdsSet Planar.isCompact_base
    (fun z hz => (mem_of_mem_nhds (hbaseP z hz)).1.continuousAt)
    fun z hz => A.exists_injOn_nhds (mem_of_mem_nhds (hbaseP z hz)).1
      (mem_of_mem_nhds (hbaseP z hz)).2.1
  have hUP : ∀ z ∈ interior P ∩ interior T, z ∈ P := fun z hz => interior_subset hz.1
  refine ⟨φ, interior P ∩ interior T, isOpen_interior.inter isOpen_interior,
    fun z hz => ⟨mem_interior_iff_mem_nhds.mpr (hbaseP z hz),
      mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hT z hz)⟩,
    fun z hz => (hUP z hz).1.contMDiffWithinAt, fun z hz => (hUP z hz).2.1,
    hTi.mono (inter_subset_right.trans interior_subset), fun z hz => ?_,
    fun z hz => (hUP z hz).2.2.1, fun z hz => (hUP z hz).2.2.2⟩
  have hz' : lv z = 1 := hz
  exact hgerm z (by rw [hz']; exact hlo1) (by rw [hz']; linarith)

end Novikov.SmoothCobordism.Whitney
