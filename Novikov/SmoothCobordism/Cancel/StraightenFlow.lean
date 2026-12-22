module

public import Novikov.SmoothCobordism.Cancel.StraightenModel
public import Novikov.SmoothCobordism.Cancel.Product

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

namespace Ends

variable {ξ : f.GradientLikeField} {p q : c.total} {l m : ℕ} {a : ℝ} {L : f.Level a}
  (E : Ends ξ p q l m L)

include E in
theorem c₁_lt : E.md.c₁ < a := by
  have h1 : E.md.ρ ^ 2 ≤ E.d ^ 2 := E.md.ρ_sq_le
  have h2 := E.d_sq_lt_p
  change f p + E.md.ρ ^ 2 < a
  linarith

include E in
theorem lt_c₂ : a < E.md.c₂ := by
  have h1 : E.md.ρ ^ 2 ≤ E.d ^ 2 := E.md.ρ_sq_le
  have h2 := E.d_sq_lt_q
  change a < f q - E.md.ρ ^ 2
  linarith

include E in
theorem value_x : f (L.incl E.x) = a := by
  have : L.incl E.x ∈ range L.incl := mem_range_self _
  rwa [L.range_eq] at this

include E in
theorem x_not_mem_criticalPoints : L.incl E.x ∉ f.criticalPoints :=
  E.nocrit _ (E.value_x.symm ▸ E.hpa.2) (E.value_x.symm ▸ E.hqa.1)

include E in
theorem value_x_mem : f (L.incl E.x) ∈ Icc E.md.c₁ E.md.c₂ :=
  E.value_x.symm ▸ ⟨E.c₁_lt.le, E.lt_c₂.le⟩

include E in
theorem rate_pos_of_κ_ne_zero (y : c.total) (hy : E.md.κ (f y) ≠ 0) :
    0 < Rearrange.rate ξ y :=
  Rearrange.rate_pos ξ (E.nocrit y (E.md.mem_Ioo_of_κ_ne_zero _ hy).1
    (E.md.mem_Ioo_of_κ_ne_zero _ hy).2)

def levelRate (y : c.total) : ℝ := E.md.κ (f y) / Rearrange.rate ξ y

theorem contMDiff_levelRate :
    ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ E.levelRate := by
  have hfc : Continuous f := f.contMDiff.continuous
  have hρsq : 0 < E.md.ρ ^ 2 := pow_pos E.md.ρ_pos 2
  intro y
  by_cases hy : f y ∈ Ioo (f p) (f q)
  · have hr : 0 < Rearrange.rate ξ y := Rearrange.rate_pos ξ (E.nocrit y hy.1 hy.2)
    exact ((E.md.contDiff_κ.contMDiff.comp f.contMDiff).contMDiffAt).mul
      ((Rearrange.contMDiff_rate ξ).contMDiffAt.inv₀ hr.ne')
  · have he : E.levelRate =ᶠ[𝓝 y] fun _ => 0 := by
      have hn : ∀ᶠ z in 𝓝 y, f z < f p + E.md.ρ ^ 2 / 4 ∨ f q - E.md.ρ ^ 2 / 4 < f z := by
        rcases not_and_or.mp hy with h1 | h1
        · have : f y < f p + E.md.ρ ^ 2 / 4 := lt_of_le_of_lt (not_lt.mp h1) (by linarith)
          exact (hfc.continuousAt.eventually_lt_const this).mono fun _ => Or.inl
        · have : f q - E.md.ρ ^ 2 / 4 < f y := lt_of_lt_of_le (by linarith) (not_lt.mp h1)
          exact (hfc.continuousAt.eventually_const_lt this).mono fun _ => Or.inr
      filter_upwards [hn] with z hz
      change E.md.κ (f z) / _ = 0
      rw [E.md.κ_eq_zero (f z) (hz.imp le_of_lt le_of_lt), zero_div]
    exact contMDiffAt_const.congr_of_eventuallyEq he

theorem levelRate_mul_rate (y : c.total) :
    E.levelRate y * Rearrange.rate ξ y = E.md.κ (f y) := by
  change E.md.κ (f y) / Rearrange.rate ξ y * Rearrange.rate ξ y = E.md.κ (f y)
  by_cases hy : E.md.κ (f y) = 0
  · rw [hy, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (E.rate_pos_of_κ_ne_zero y hy).ne'

theorem levelRate_eq_zero_of_boundary (y : c.total) (hy : f y = 0 ∨ f y = 1) :
    E.levelRate y = 0 := by
  change E.md.κ (f y) / _ = 0
  have : E.md.κ (f y) = 0 := by
    by_contra hne
    have : f p < f y ∧ f y < f q := E.md.mem_Ioo_of_κ_ne_zero _ hne
    rcases hy with hy | hy <;> rw [hy] at this
    · exact lt_asymm this.1 E.hfp0
    · exact lt_asymm this.2 E.hfq1
  rw [this, zero_div]

theorem isSmoothField_levelField :
    Rearrange.IsSmoothField (Rearrange.scaled ξ E.levelRate) :=
  Rearrange.isSmoothField_scaled ξ E.contMDiff_levelRate

theorem isBoundaryTangent_levelField :
    Rearrange.IsBoundaryTangent (Rearrange.scaled ξ E.levelRate) :=
  Rearrange.isBoundaryTangent_scaled ξ E.levelRate_eq_zero_of_boundary

def levelFlow : ℝ → c.total → c.total :=
  Classical.choose (Rearrange.exists_flow E.isSmoothField_levelField
    E.isBoundaryTangent_levelField)

theorem contMDiff_levelFlow :
    ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
      (uncurry E.levelFlow) :=
  (Classical.choose_spec (Rearrange.exists_flow E.isSmoothField_levelField
    E.isBoundaryTangent_levelField)).1

theorem levelFlow_zero (y : c.total) : E.levelFlow 0 y = y :=
  (Classical.choose_spec (Rearrange.exists_flow E.isSmoothField_levelField
    E.isBoundaryTangent_levelField)).2.1 y

theorem levelFlow_levelFlow (s t : ℝ) (y : c.total) :
    E.levelFlow s (E.levelFlow t y) = E.levelFlow (s + t) y :=
  (Classical.choose_spec (Rearrange.exists_flow E.isSmoothField_levelField
    E.isBoundaryTangent_levelField)).2.2.1 s t y

theorem isMIntegralCurve_levelFlow (y : c.total) :
    IsMIntegralCurve (fun t => E.levelFlow t y) (Rearrange.scaled ξ E.levelRate) :=
  (Classical.choose_spec (Rearrange.exists_flow E.isSmoothField_levelField
    E.isBoundaryTangent_levelField)).2.2.2 y

theorem continuous_levelFlow : Continuous (uncurry E.levelFlow) :=
  E.contMDiff_levelFlow.continuous

theorem continuous_levelFlow_point (t : ℝ) : Continuous (E.levelFlow t) :=
  E.continuous_levelFlow.comp (continuous_const.prodMk continuous_id)

theorem levelFlow_neg_levelFlow (t : ℝ) (y : c.total) :
    E.levelFlow (-t) (E.levelFlow t y) = y := by
  rw [levelFlow_levelFlow, neg_add_cancel, levelFlow_zero]

theorem hasDerivAt_value_levelFlow (y : c.total) (t : ℝ) :
    HasDerivAt (fun t => f (E.levelFlow t y)) (E.md.κ (f (E.levelFlow t y))) t := by
  refine (hasDerivAt_comp_curve f.contMDiff (E.isMIntegralCurve_levelFlow y) t).congr_deriv ?_
  change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (E.levelFlow t y)
    (E.levelRate (E.levelFlow t y) • ξ.toFun (E.levelFlow t y))) = _
  rw [map_smul]
  exact E.levelRate_mul_rate _

theorem value_levelFlow (y : c.total) (t : ℝ)
    (hy : f y ∈ Icc (E.md.c₁ - E.md.e0) (E.md.c₂ + E.md.e0))
    (ht : f y + t ∈ Icc (E.md.c₁ - E.md.e0) (E.md.c₂ + E.md.e0)) :
    f (E.levelFlow t y) = f y + t := by
  refine E.md.eq_add_of_hasDerivAt_κ (fun t => f (E.levelFlow t y)) (f y) (min t 0) (max t 0)
    (min_le_right _ _) (le_max_right _ _) (by
      rcases le_total t 0 with h | h
      · rw [min_eq_left h]
        exact ht.1
      · rw [min_eq_right h, add_zero]
        exact hy.1) (by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, add_zero]
        exact hy.2
      · rw [max_eq_left h]
        exact ht.2) (fun s _ => E.hasDerivAt_value_levelFlow y s) (by rw [levelFlow_zero]) t
    ⟨min_le_left _ _, le_max_left _ _⟩

theorem band (y : c.total) (hy : f y ∈ Icc E.md.c₁ E.md.c₂) :
    f y ∈ Ioo (0 : ℝ) 1 ∧ f y ∈ Icc (E.md.c₁ - E.md.e0) (E.md.c₂ + E.md.e0) ∧
      E.md.κ (f y) = 1 := by
  have he := E.md.e0_pos
  have hρsq : 0 < E.md.ρ ^ 2 := pow_pos E.md.ρ_pos 2
  have h2 : f y ∈ Icc (E.md.c₁ - E.md.e0) (E.md.c₂ + E.md.e0) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨⟨?_, ?_⟩, h2, E.md.κ_eq_one _ h2⟩
  · have : f p + E.md.ρ ^ 2 ≤ f y := hy.1
    linarith [E.hfp0]
  · have : f y ≤ f q - E.md.ρ ^ 2 := hy.2
    linarith [E.hfq1]

theorem levelRate_pos (y : c.total) (hy : f y ∈ Icc E.md.c₁ E.md.c₂) : 0 < E.levelRate y := by
  have hr : 0 < Rearrange.rate ξ y :=
    E.rate_pos_of_κ_ne_zero y (by rw [(E.band y hy).2.2]; exact one_ne_zero)
  change 0 < E.md.κ (f y) / Rearrange.rate ξ y
  rw [(E.band y hy).2.2]
  exact div_pos one_pos hr

theorem exists_levelFlow_eq_flow (y : c.total) (t : ℝ) (hy : f y ∈ Icc E.md.c₁ E.md.c₂)
    (ht : f y + t ∈ Icc E.md.c₁ E.md.c₂) :
    ∃ s, E.levelFlow t y = Rearrange.flow ξ s y := by
  have stay : ∀ s ∈ uIcc 0 t, f y + s ∈ Icc E.md.c₁ E.md.c₂ := by
    intro s hs
    have h2 : f y + s ∈ uIcc (f y + 0) (f y + t) := by
      rcases le_total 0 t with h | h
      · rw [uIcc_of_le h] at hs
        rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [uIcc_of_ge h] at hs
        rw [uIcc_of_ge (by linarith)]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [add_zero] at h2
    exact ordConnected_Icc.uIcc_subset hy ht h2
  have hs : ∀ s ∈ uIcc 0 t, f (E.levelFlow s y) ∈ Icc E.md.c₁ E.md.c₂ := by
    intro s hs
    have h1 := stay s hs
    have he := E.md.e0_pos
    rw [E.value_levelFlow y s (E.band y hy).2.1 ⟨by linarith [h1.1], by linarith [h1.2]⟩]
    exact h1
  have := exists_flow_eq_of_curve ξ (α := fun s => E.levelFlow s y) (g := E.levelRate)
    E.contMDiff_levelRate.continuous (t := t)
    ((E.isMIntegralCurve_levelFlow y).isMIntegralCurveOn _)
    (fun s hs' => ⟨E.levelRate_pos _ (hs s hs'), (E.band _ (hs s hs')).1⟩)
  simpa only [levelFlow_zero] using this

theorem exists_eq_flow_x (y : c.total) (hr : y ∈ ξ.rightHandSet p) (hl : y ∈ ξ.leftHandSet q) :
    ∃ s, y = Rearrange.flow ξ s (L.incl E.x) := by
  have hfc : Continuous f := f.contMDiff.continuous
  have hy : f y ∈ Ioo (0 : ℝ) 1 :=
    ⟨E.hfp0.trans_le (le_value_of_mem_rightHandSet ξ hr),
      (value_le_of_mem_leftHandSet ξ hl).trans_lt E.hfq1⟩
  have h1 := (Rearrange.mem_rightHandSet_iff ξ hy E.hpc).mp hr
  have h2 := (Rearrange.mem_leftHandSet_iff ξ hy E.hqc).mp hl
  have hcont : Continuous fun t => f (Rearrange.flow ξ t y) :=
    hfc.comp (Rearrange.continuous_flow_time ξ y)
  have l1 : ∀ᶠ t in atBot, f (Rearrange.flow ξ t y) < a :=
    ((hfc.tendsto p).comp h1).eventually (Iio_mem_nhds E.hpa.2)
  have l2 : ∀ᶠ t in atTop, a < f (Rearrange.flow ξ t y) :=
    ((hfc.tendsto q).comp h2).eventually (Ioi_mem_nhds E.hqa.1)
  obtain ⟨t1, ht1⟩ := l1.exists
  obtain ⟨t2, ht2⟩ := l2.exists
  obtain ⟨t, ht⟩ : ∃ t, f (Rearrange.flow ξ t y) = a :=
    mem_range_of_exists_le_of_exists_ge hcont ⟨t1, ht1.le⟩ ⟨t2, ht2.le⟩
  have : Rearrange.flow ξ t y ∈ range L.incl := by
    rw [L.range_eq]
    exact ht
  obtain ⟨x', hx'⟩ := this
  have hx'S : x' ∈ L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q := by
    refine ⟨?_, ?_⟩
    · change L.incl x' ∈ ξ.rightHandSet p
      rw [hx']
      exact mem_rightHandSet_flow ξ E.hpc hy hr t
    · change L.incl x' ∈ ξ.leftHandSet q
      rw [hx']
      exact mem_leftHandSet_flow ξ E.hqc hy hl t
  rw [E.hx, mem_singleton_iff] at hx'S
  refine ⟨-t, ?_⟩
  have : Rearrange.flow ξ t y = L.incl E.x := by rw [← hx', hx'S]
  rw [← this, Rearrange.flow_flow, neg_add_cancel, Rearrange.flow_zero]

theorem eq_levelFlow_of_curve (γ : ℝ → c.total) (T : ℝ) (hT : 0 ≤ T)
    (hγ : IsMIntegralCurveOn γ (fun y => -ξ.toFun y) (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, f (γ t) ∈ Icc E.md.c₁ E.md.c₂) :
    γ T = E.levelFlow (f (γ T) - f (γ 0)) (γ 0) := by
  have revcurve : ∀ {γ : ℝ → c.total} {X : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x},
      IsMIntegralCurve γ X → IsMIntegralCurve (fun t => γ (-t)) fun x => -X x := by
    intro γ X hγ
    have h := hγ.comp_mul (-1)
    have e1 : (γ ∘ fun t => t * -1) = fun t => γ (-t) := by
      funext t
      simp
    have e2 : ((-1 : ℝ) • X) = fun x => -X x := funext fun x => neg_one_smul ℝ (X x)
    rwa [e1, e2] at h
  obtain ⟨y, hy⟩ : ∃ y, y = γ 0 := ⟨_, rfl⟩
  have hyb : f y ∈ Icc E.md.c₁ E.md.c₂ := hy ▸ hb 0 (left_mem_Icc.mpr hT)
  rw [← hy]
  set g : c.total → ℝ := fun z => max (Rearrange.rate ξ z) 0
  have hgc : Continuous g := (Rearrange.contMDiff_rate ξ).continuous.max continuous_const
  have hgv : ∀ z, f z ∈ Icc E.md.c₁ E.md.c₂ → g z = Rearrange.rate ξ z := fun z _ =>
    max_eq_left (Rearrange.rate_nonneg ξ z)
  have hr : ∀ z, f z ∈ Icc E.md.c₁ E.md.c₂ → 0 < Rearrange.rate ξ z := fun z hz =>
    E.rate_pos_of_κ_ne_zero z (by rw [(E.band z hz).2.2]; exact one_ne_zero)
  obtain ⟨s, hs, h'⟩ := exists_flow_reparametrize (Φ := fun s => E.levelFlow (-s))
    (X := fun z => -Rearrange.scaled ξ E.levelRate z) (Y := fun z => -ξ.toFun z) (α := γ) (h := g)
    (a := T) (Rearrange.isSmoothField_neg E.isSmoothField_levelField)
    (Rearrange.isBoundaryTangent_neg E.isBoundaryTangent_levelField)
    (fun z => by rw [neg_zero, levelFlow_zero])
    (fun z => revcurve (E.isMIntegralCurve_levelFlow z)) hγ hgc hT (fun u hu => by
      rw [hgv _ (hb u hu)]
      exact hr _ (hb u hu)) (fun u hu => by
      have hz := hb u hu
      change g (γ u) • -(E.levelRate (γ u) • ξ.toFun (γ u)) = -ξ.toFun (γ u)
      rw [hgv _ hz, smul_neg, smul_smul, mul_comm, E.levelRate_mul_rate, (E.band _ hz).2.2,
        one_smul])
  rw [← hy] at h'
  have hf : f (γ T) = f y - s := by
    have hT' : f (γ T) ∈ Icc E.md.c₁ E.md.c₂ := hb T (right_mem_Icc.mpr hT)
    have h1 : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => f (E.levelFlow (-u) y))
        (-(E.md.κ (f (E.levelFlow (-u) y)))) u := by
      intro u _
      have hn : HasDerivAt (fun u : ℝ => -u) (-1) u := (hasDerivAt_id u).neg
      exact ((E.hasDerivAt_value_levelFlow y (-u)).comp u hn).congr_deriv (mul_neg_one _)
    have hanti : AntitoneOn (fun u => f (E.levelFlow (-u) y)) (Icc 0 s) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun u hu => (h1 u hu).continuousAt.continuousWithinAt)
        (f' := fun u => -(E.md.κ (f (E.levelFlow (-u) y))))
        (fun u hu => (h1 u (interior_subset hu)).hasDerivWithinAt) fun u _ => ?_
      exact neg_nonpos.mpr (E.md.κ_nonneg _)
    have hb' : ∀ u ∈ Icc 0 s, f (E.levelFlow (-u) y) ∈ Icc E.md.c₁ E.md.c₂ := by
      intro u hu
      have e0' : f (E.levelFlow (-0) y) = f y := by rw [neg_zero, levelFlow_zero]
      have es : f (E.levelFlow (-s) y) = f (γ T) := congrArg f h'
      have h2 := hanti (left_mem_Icc.mpr hs) hu hu.1
      have h3 := hanti hu (right_mem_Icc.mpr hs) hu.2
      simp only at h2 h3
      rw [e0'] at h2
      rw [es] at h3
      exact ⟨hT'.1.trans h3, h2.trans hyb.2⟩
    have hlin : ∀ u ∈ Icc 0 s, f (E.levelFlow (-u) y) = f y - u := by
      have hd : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => f (E.levelFlow (-u) y) + u) 0 u := by
        intro u hu
        have := (h1 u hu).add (hasDerivAt_id u)
        rw [(E.band _ (hb' u hu)).2.2, neg_add_cancel] at this
        exact this
      intro u hu
      have := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => f (E.levelFlow (-u) y) + u) (f' := fun _ => 0) (C := 0)
        (fun u hu => (hd u hu).hasDerivWithinAt) (fun _ _ => by rw [norm_zero])
        (left_mem_Icc.mpr hs) hu
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, neg_zero, levelFlow_zero, add_zero] at this
      linarith
    rw [← congrArg f h']
    exact hlin s (right_mem_Icc.mpr hs)
  have e : f (γ T) - f y = -s := by
    rw [hf]
    ring
  rw [e]
  exact h'.symm

end Ends

end Novikov.SmoothCobordism.Cancel
