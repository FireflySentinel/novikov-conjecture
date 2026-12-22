module

public import Novikov.Fibering.ChapterVI.CutTotal

@[expose] public section

noncomputable section

open Set Function Topology Filter
open Novikov.SmoothCobordism Novikov.Fibering.ChapterII Novikov.Fibering.ChapterVI
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

variable {k : ℕ} {M : CompactManifold.{0} (manifoldModel (k + 2))}
  {B : CompactManifold.{0} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)} (hg : RegularAtOne β g)

theorem contMDiffAt_section (t : M → ℝ) {m : M} (σ : M → (total hg).carrier)
    (w₀ : Cut g) (hσ : ∀ᶠ y in 𝓝 m, (show Cut g from σ y).1 = (y, t y))
    (ht : ContinuousAt t m) (hm : (show Cut g from σ m) = w₀) (h₀ : 0 < w₀.1.2)
    (h₁ : w₀.1.2 < 2 * Real.pi) :
    ContMDiffAt (manifoldModel (k + 2)) (cobordismModel (k + 1)) ∞ σ m := by
  set d := interiorData hg w₀ with hd
  have hmem : w₀ ∈ d.source := mem_interiorData_source hg w₀ h₀ h₁
  have hm1 : w₀.1.1 = m := by
    rw [← hm, hσ.self_of_nhds]
  have hσm : σ m ∈ d.chart.source := by
    change (show Cut g from σ m) ∈ d.source
    rw [hm]
    exact hmem
  have hcont : ContinuousAt σ m := by
    have h : ContinuousAt (fun y => (y, t y)) m := continuousAt_id.prodMk ht
    refine IsInducing.subtypeVal.continuousAt_iff.2 (h.congr ?_)
    exact hσ.mono fun y hy => hy.symm
  have hsrc : ∀ᶠ y in 𝓝 m, σ y ∈ d.chart.source :=
    hcont.preimage_mem_nhds (d.chart.open_source.mem_nhds hσm)
  let F : M → ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) :=
    fun y => (cobordismModel (k + 1)).symm
      (collar d.sign d.shift (manifoldModel (k + 2) (d.e y)))
  have heq : σ =ᶠ[𝓝 m] d.chart.symm ∘ F := by
    filter_upwards [hsrc, hσ] with y hy hy'
    have h1 : d.chart (σ y) = F y := by
      exact congrArg (fun a => (cobordismModel (k + 1)).symm
        (collar d.sign d.shift (manifoldModel (k + 2) (d.e a)))) (congrArg Prod.fst hy')
    change σ y = d.chart.symm (F y)
    rw [← h1]
    exact (d.chart.left_inv hy).symm
  have hme : m ∈ d.e.source := by
    rw [← hm1]
    exact hmem.1
  have hJ : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
      (fun y => manifoldModel (k + 2) (d.e y)) m := by
    have h := contMDiffOn_of_mem_maximalAtlas d.mem
    exact (manifoldModel (k + 2)).contMDiff.contMDiffAt.comp m
      (h.contMDiffAt (d.e.open_source.mem_nhds hme))
  have hcol : ContMDiffAt (manifoldModel (k + 2))
      𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
      (fun y => collar d.sign d.shift (manifoldModel (k + 2) (d.e y))) m :=
    (contDiff_collar d.sign d.shift).contMDiff.contMDiffAt.comp m hJ
  have hF : ContMDiffAt (manifoldModel (k + 2)) (cobordismModel (k + 1)) ∞ F m := by
    have hrange : ∀ᶠ y in 𝓝 m,
        collar d.sign d.shift (manifoldModel (k + 2) (d.e y)) ∈ range (cobordismModel (k + 1)) := by
      filter_upwards [hsrc, hσ] with y hy hy'
      have h1 : (show Cut g from σ y) ∈ d.source := hy
      have h2 := d.model_toY h1
      rw [show (show Cut g from σ y).1.1 = y from congrArg Prod.fst hy'] at h2
      exact ⟨_, h2⟩
    have h := (cobordismModel (k + 1)).contMDiffOn_symm (n := ∞) _ hrange.self_of_nhds
    exact (h.comp m hcol.contMDiffWithinAt
      (mapsTo_preimage (fun y => collar d.sign d.shift (manifoldModel (k + 2) (d.e y)))
        (range (cobordismModel (k + 1))))).contMDiffAt hrange
  have hFm : F m ∈ d.chart.target := by
    have h : d.chart (σ m) = F m := by
      exact congrArg (fun a => (cobordismModel (k + 1)).symm
        (collar d.sign d.shift (manifoldModel (k + 2) (d.e a))))
        (congrArg Prod.fst hσ.self_of_nhds)
    rw [← h]
    exact d.chart.map_source hσm
  have hsymm := (contMDiffOn_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas_total hg d)).contMDiffAt (d.chart.open_target.mem_nhds hFm)
  exact (hsymm.comp m hF).congr_of_eventuallyEq heq

theorem exists_descend (φ : (total hg).carrier → ℝ)
    (hφ : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ φ) {δ : ℝ} (hδ : 0 < δ)
    (hends : ∀ z : Cut g, z.1.2 < δ ∨ 2 * Real.pi - δ < z.1.2 → φ z = z.1.2 / (2 * Real.pi)) :
    ∃ w : C(M, ℝ), ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ w ∧
      ∀ z : Cut g, w z.1.1 = φ z - z.1.2 / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hsur (m : M) : ∃ z : Cut g, z.1.1 = m := by
    have he : Circle.exp (angle g 1 m) = g m := by
      conv_rhs => rw [eq_mul_exp_angle g 1 m, one_mul]
    have hlo := neg_pi_lt_angle g 1 m
    have hhi : angle g 1 m ≤ Real.pi := Complex.arg_le_pi _
    rcases le_or_gt 0 (angle g 1 m) with h | h
    · exact ⟨⟨(m, angle g 1 m), he, h, by linarith⟩, rfl⟩
    · refine ⟨⟨(m, angle g 1 m + 2 * Real.pi), ?_, by linarith, by linarith⟩, rfl⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one, he]
  choose pick hpick using hsur
  let w : M → ℝ := fun m => φ (pick m) - (pick m).1.2 / (2 * Real.pi)
  have h2pi : (2 * Real.pi) / (2 * Real.pi) = 1 := div_self (by positivity)
  have hzero (z : Cut g) (h : z.1.2 < δ ∨ 2 * Real.pi - δ < z.1.2) :
      φ z - z.1.2 / (2 * Real.pi) = 0 := by
    rw [hends z h, sub_self]
  have hw (z : Cut g) : w z.1.1 = φ z - z.1.2 / (2 * Real.pi) := by
    have hfst : (pick z.1.1).1.1 = z.1.1 := hpick _
    have he : Circle.exp (pick z.1.1).1.2 = Circle.exp z.1.2 := by
      rw [(pick z.1.1).2.1, z.2.1, hfst]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    have h1 := (pick z.1.1).2.2
    have h2 := z.2.2
    have hn1 : n ≤ 1 := by
      by_contra h
      have h3 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : (2 : ℤ) ≤ n)
      have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      linarith [h1.2, h2.1]
    have hn2 : -1 ≤ n := by
      by_contra h
      have h3 : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ (-2 : ℤ))
      have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      linarith [h1.1, h2.2]
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · push_cast at hn
      have e1 : (pick z.1.1).1.2 = 0 := le_antisymm (by linarith [h2.2]) h1.1
      have e2 : z.1.2 = 2 * Real.pi := by linarith
      change φ (pick z.1.1) - (pick z.1.1).1.2 / (2 * Real.pi) = _
      rw [hzero _ (Or.inl (by rw [e1]; exact hδ)), hzero z (Or.inr (by linarith))]
    · have e : pick z.1.1 = z := by
        refine Subtype.ext (Prod.ext hfst ?_)
        rw [hn, Int.cast_zero, zero_mul, add_zero]
      change φ (pick z.1.1) - (pick z.1.1).1.2 / (2 * Real.pi) = _
      rw [e]
    · push_cast at hn
      have e1 : z.1.2 = 0 := le_antisymm (by linarith [h1.2]) h2.1
      have e2 : (pick z.1.1).1.2 = 2 * Real.pi := by linarith
      change φ (pick z.1.1) - (pick z.1.1).1.2 / (2 * Real.pi) = _
      rw [hzero _ (Or.inr (by linarith)), hzero z (Or.inl (by rw [e1]; exact hδ))]
  have hsm : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ w := fun m => by
    by_cases hm : g m = 1
    · have hθ := (contMDiffOn_angle (z := 1) hg.smooth).continuousOn.continuousAt
        ((isOpen_angleDomain g.continuous 1).mem_nhds (hm ▸ mem_angleDomain g m))
      have h0 : angle g 1 m = 0 := (eq_one_iff_angle_eq_zero g m).1 hm
      have hev : ∀ᶠ y in 𝓝 m, |angle g 1 y| < min δ Real.pi := by
        refine hθ.abs.eventually_lt_const ?_
        change |angle g 1 m| < _
        rw [h0, abs_zero]
        exact lt_min hδ hpi
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      have hy1 := abs_lt.1 (hy.trans_le (min_le_left _ _))
      have he : Circle.exp (pick y).1.2 = Circle.exp (angle g 1 y) := by
        rw [(pick y).2.1, hpick y]
        conv_lhs => rw [eq_mul_exp_angle g 1 y, one_mul]
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
      have h1 := (pick y).2.2
      refine hzero _ ?_
      have hy2 := abs_lt.1 (hy.trans_le (min_le_right _ _))
      have hn1 : n ≤ 1 := by
        by_contra h
        have h3 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : (2 : ℤ) ≤ n)
        have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        linarith [h1.2]
      have hn2 : 0 ≤ n := by
        by_contra h
        have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ (-1 : ℤ))
        have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        linarith [h1.1]
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · rw [Int.cast_zero, zero_mul, add_zero] at hn
        exact Or.inl (hn ▸ hy1.2)
      · rw [Int.cast_one, one_mul] at hn
        exact Or.inr (by linarith)
    · set z : Circle := Circle.exp Real.pi with hz
      have hdom (y : M) (hy : g y ≠ 1) : y ∈ angleDomain g z := by
        change ((z⁻¹ * g y : Circle) : ℂ) ∈ Complex.slitPlane
        refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hy ?_, Circle.coe_ne_zero _⟩
        have h1 : z⁻¹ * g y = Circle.exp Real.pi := by
          rw [← Circle.exp_arg (z⁻¹ * g y), h]
        rw [inv_mul_eq_iff_eq_mul] at h1
        rw [h1, hz, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      let t : M → ℝ := fun y => Real.pi + angle g z y
      have ht0 (y : M) : 0 < t y := by
        have := neg_pi_lt_angle g z y
        change 0 < Real.pi + angle g z y
        linarith
      have ht1 (y : M) (hy : g y ≠ 1) : t y < 2 * Real.pi := by
        have := angle_ne_pi g (hdom y hy)
        change Real.pi + angle g z y < 2 * Real.pi
        linarith
      have hte (y : M) : Circle.exp (t y) = g y := by
        rw [Circle.exp_add, ← hz]
        exact (eq_mul_exp_angle g z y).symm
      classical
      let σ : M → (total hg).carrier := fun y =>
        if h : g y = 1 then (show Cut g from pick y)
        else (show Cut g from ⟨(y, t y), hte y, (ht0 y).le, (ht1 y h).le⟩)
      have hne : ∀ᶠ y in 𝓝 m, g y ≠ 1 := g.continuous.continuousAt.eventually_ne hm
      have hσ : ∀ᶠ y in 𝓝 m, (show Cut g from σ y).1 = (y, t y) := by
        filter_upwards [hne] with y hy
        exact congrArg (fun a : Cut g => a.1) (dite_eq_right hy)
      have htc : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ t m :=
        contMDiffAt_const.add ((contMDiffOn_angle (z := z) hg.smooth).contMDiffAt
          ((isOpen_angleDomain g.continuous z).mem_nhds (hdom m hm)))
      have hσm : (show Cut g from σ m).1 = (m, t m) := hσ.self_of_nhds
      have hsec := contMDiffAt_section hg t σ (show Cut g from σ m) hσ htc.continuousAt rfl
        (by rw [hσm]; exact ht0 m) (by rw [hσm]; exact ht1 m hm)
      have h := ((hφ (σ m)).comp m hsec).sub
        ((contDiff_id.div_const (2 * Real.pi)).comp_contMDiffAt htc)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hσ] with y hy
      have h1 := hw (show Cut g from σ y)
      rw [show (show Cut g from σ y).1.1 = y from congrArg Prod.fst hy,
        show (show Cut g from σ y).1.2 = t y from congrArg Prod.snd hy] at h1
      exact h1
  exact ⟨⟨w, hsm.continuous⟩, hsm, hw⟩

end Novikov.Fibering.ChapterVI
