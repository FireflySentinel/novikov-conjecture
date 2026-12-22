module

public import Novikov.SmoothCobordism.Rearrange.Orbits

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  (ξ : f.GradientLikeField) (a : ℝ)

def levelDomain : Set c.total :=
  {x | f x ∈ Ioo (0 : ℝ) 1 ∧ ∃ t, f (flow ξ t x) = a}

def levelTime (x : c.total) : ℝ :=
  Classical.epsilon fun t => f (flow ξ t x) = a

def levelPush (x : c.total) : c.total :=
  flow ξ (levelTime ξ a x) x

variable {ξ a}

theorem apply_levelPush {x : c.total} (hx : x ∈ levelDomain ξ a) : f (levelPush ξ a x) = a :=
  Classical.epsilon_spec hx.2

theorem notMem_criticalPoints_of_mem_levelDomain (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a)
    {x : c.total} (hx : x ∈ levelDomain ξ a) : x ∉ f.criticalPoints := by
  intro h
  obtain ⟨t, ht⟩ := hx.2
  rw [flow_criticalPoint ξ h] at ht
  exact hreg x h ht

theorem levelTime_eq (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {x : c.total}
    (hx : f x ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : f (flow ξ t x) = a) : levelTime ξ a x = t := by
  have hmem : x ∈ levelDomain ξ a := ⟨hx, t, ht⟩
  exact (strictMono_value_flow ξ hx (notMem_criticalPoints_of_mem_levelDomain hreg hmem)).injective
    ((apply_levelPush hmem).trans ht.symm)

theorem levelPush_eq_self (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) (ha : a ∈ Ioo (0 : ℝ) 1)
    {x : c.total} (hx : f x = a) : levelPush ξ a x = x := by
  have h : f (flow ξ 0 x) = a := by rw [flow_zero, hx]
  rw [levelPush, levelTime_eq hreg (hx ▸ ha) h, flow_zero]

theorem eventually_levelTime (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {x : c.total}
    (hx : x ∈ levelDomain ξ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, y ∈ levelDomain ξ a ∧ |levelTime ξ a y - levelTime ξ a x| < ε := by
  set t₀ := levelTime ξ a x with ht₀
  have hmono := strictMono_value_flow ξ hx.1 (notMem_criticalPoints_of_mem_levelDomain hreg hx)
  have h₀ : f (flow ξ t₀ x) = a := apply_levelPush hx
  have h₁ : f (flow ξ (t₀ - ε / 2) x) < a :=
    lt_of_lt_of_eq (hmono (by linarith : t₀ - ε / 2 < t₀)) h₀
  have h₂ : a < f (flow ξ (t₀ + ε / 2) x) :=
    lt_of_eq_of_lt h₀.symm (hmono (by linarith : t₀ < t₀ + ε / 2))
  have hc : ∀ s, Continuous fun y => f (flow ξ s y) := fun s =>
    f.contMDiff.continuous.comp (continuous_flow_point ξ s)
  have hI : ∀ᶠ y in 𝓝 x, f y ∈ Ioo (0 : ℝ) 1 :=
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.1)
  filter_upwards [(hc (t₀ - ε / 2)).continuousAt.eventually (gt_mem_nhds h₁),
    (hc (t₀ + ε / 2)).continuousAt.eventually (lt_mem_nhds h₂), hI] with y hy₁ hy₂ hy
  obtain ⟨t, ht, hta⟩ := intermediate_value_Ioo (by linarith : t₀ - ε / 2 ≤ t₀ + ε / 2)
    (f.contMDiff.continuous.comp (continuous_flow_time ξ y)).continuousOn ⟨hy₁, hy₂⟩
  have hmem : y ∈ levelDomain ξ a := ⟨hy, t, hta⟩
  refine ⟨hmem, ?_⟩
  rw [levelTime_eq hreg hy hta, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem isOpen_levelDomain (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) :
    IsOpen (levelDomain ξ a) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    (eventually_levelTime hreg hx one_pos).mono fun _ h => h.1

theorem continuousOn_levelTime (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) :
    ContinuousOn (levelTime ξ a) (levelDomain ξ a) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  exact (eventually_levelTime hreg hx hε).mono fun y h => by
    rw [Real.dist_eq]
    exact h.2

theorem continuousOn_levelPush (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) :
    ContinuousOn (levelPush ξ a) (levelDomain ξ a) :=
  (continuous_flow ξ).comp_continuousOn
    ((continuousOn_levelTime hreg).prodMk continuousOn_id)

theorem mem_levelDomain_or (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) (ha : a ∈ Ioo (0 : ℝ) 1)
    {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1) :
    x ∈ levelDomain ξ a ∨ (∃ p ∈ f.criticalPoints, f p < a ∧ x ∈ ξ.leftHandSet p) ∨
      ∃ p ∈ f.criticalPoints, a < f p ∧ x ∈ ξ.rightHandSet p := by
  by_cases h : ∃ t, f (flow ξ t x) = a
  · exact Or.inl ⟨hx, h⟩
  have hcont : Continuous fun t => f (flow ξ t x) :=
    f.contMDiff.continuous.comp (continuous_flow_time ξ x)
  have hxa : f (flow ξ 0 x) = f x := by rw [flow_zero]
  rcases lt_trichotomy (f x) a with hlt | heq | hgt
  · have hbelow : ∀ t, 0 ≤ t → f (flow ξ t x) < a := by
      intro t ht
      by_contra hge
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht hcont.continuousOn
        ⟨(hxa.trans_lt hlt).le, not_lt.mp hge⟩
      exact h ⟨s, hs⟩
    rcases tendsto_criticalPoint_or_tendsto_one ξ hx with ⟨p, hp, hlim⟩ | hlim
    · have hle : f p ≤ a :=
        le_of_tendsto ((f.contMDiff.continuous.tendsto p).comp hlim)
          ((eventually_ge_atTop 0).mono fun t ht => (hbelow t ht).le)
      exact Or.inr (Or.inl ⟨p, hp, lt_of_le_of_ne hle (hreg p hp),
        mem_leftHandSet_of_tendsto_flow ξ hx hp hlim⟩)
    · have hle : (1 : ℝ) ≤ a :=
        le_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht => (hbelow t ht).le)
      exact absurd ha.2 (not_lt.mpr hle)
  · exact absurd ⟨0, hxa.trans heq⟩ h
  · have habove : ∀ t, t ≤ 0 → a < f (flow ξ t x) := by
      intro t ht
      by_contra hle
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht hcont.continuousOn
        ⟨not_lt.mp hle, (lt_of_lt_of_eq hgt hxa.symm).le⟩
      exact h ⟨s, hs⟩
    have hx' : f.reverse x ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
    have hneg : ∀ {l : Filter c.total}, Tendsto (fun t => flow (c := c.reverse) (f := f.reverse) ξ.reverse t x) atTop l →
        Tendsto (fun t => flow ξ t x) atBot l := by
      intro l hl
      have h' := hl.comp tendsto_neg_atBot_atTop
      refine h'.congr fun t => ?_
      change flow (c := c.reverse) (f := f.reverse) ξ.reverse (-t) x = flow ξ t x
      rw [flow_reverse, neg_neg]
    rcases tendsto_criticalPoint_or_tendsto_one (c := c.reverse) (f := f.reverse) ξ.reverse hx' with ⟨p, hp, hlim⟩ | hlim
    · have hp' : p ∈ f.criticalPoints := by rwa [criticalPoints_reverse] at hp
      have hlim' := hneg hlim
      have hle : a ≤ f p :=
        ge_of_tendsto ((f.contMDiff.continuous.tendsto p).comp hlim')
          ((eventually_le_atBot 0).mono fun t ht => (habove t ht).le)
      exact Or.inr (Or.inr ⟨p, hp', lt_of_le_of_ne hle (hreg p hp').symm,
        (mem_rightHandSet_iff ξ hx hp').mpr hlim'⟩)
    · have h₀ : Tendsto (fun t => 1 - f (flow ξ t x)) atBot (𝓝 1) := by
        have h' := hlim.comp tendsto_neg_atBot_atTop
        refine h'.congr fun t => ?_
        change 1 - f (flow (c := c.reverse) (f := f.reverse) ξ.reverse (-t) x) = 1 - f (flow ξ t x)
        rw [flow_reverse, neg_neg]
      have h₁ : Tendsto (fun t => f (flow ξ t x)) atBot (𝓝 0) := by
        have h₂ := h₀.const_sub 1
        simpa only [sub_sub_cancel, sub_self] using h₂
      have hle : a ≤ (0 : ℝ) :=
        ge_of_tendsto h₁ ((eventually_le_atBot 0).mono fun t ht => (habove t ht).le)
      exact absurd ha.1 (not_lt.mpr hle)

end Novikov.SmoothCobordism.Slide
