module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Orbits
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Path
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Cover
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Interior
public import Novikov.SmoothCobordism.Slide.Orbit

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_birth_chart {X : Type*} [Zero X] [TopologicalSpace X] {S : Set X}
    {g₁ g₂ g₃ : c.MorseFunction} (η₁ : g₁.GradientLikeField) (ζ : g₂.GradientLikeField)
    (η₃ : g₃.GradientLikeField) {C : Set c.total} (hCc : IsClosed C)
    (hg₂pos : ∀ y ∈ C, g₂ y ∈ Ioo (0 : ℝ) 1) {P Q : c.total} (hPC : P ∈ C)
    (heq : EqOn g₂ g₁ Cᶜ) (hfield : ∀ y ∉ C, field ζ y = field η₁ y)
    (hζ₃ : ζ.toFun = η₃.toFun) (hg₂c : g₂.criticalPoints = g₁.criticalPoints ∪ {P, Q})
    (hQf : Q ∉ g₁.criticalPoints) (hQP : g₂ Q < g₂ P)
    (hold : ∀ r ∈ g₁.criticalPoints, ζ.rightHandSet r = η₁.rightHandSet r ∧
      Disjoint (η₁.rightHandSet r) C)
    (hc₃ : g₃.criticalPoints = g₂.criticalPoints) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ g₃.criticalPoints, g₃ r ≠ b) (β : X → c.total) {cv : ℝ}
    (hβ : ∀ w ∈ S, β w ∉ C ∧ g₁ (β w) = cv ∧ ∀ t ≤ (0 : ℝ), flow η₁ t (β w) ∉ C)
    (hCorb : ∀ y ∈ C, ∃ w ∈ S, ∃ τ, y = flow η₁ τ (β w))
    (y : c.total) (hy : g₃ y = b) (hyQ : y ∈ η₃.leftHandSet Q) :
    y ∈ hitSet ζ cv ∧ ∃ w ∈ S, hitPoint ζ cv y = β w ∧ hitPoint η₃ b (β w) = y := by
  have hQc : Q ∈ g₂.criticalPoints := by
    rw [hg₂c]
    exact Or.inr (Or.inr rfl)
  have hfield' : ∀ y ∉ C, field η₁ y = field ζ y := fun y hy => (hfield y hy).symm
  have hζfree : ∀ u, (∀ t, flow η₁ t u ∉ C) → ∀ t, flow ζ t u = flow η₁ t u := fun u hu t =>
    flow_eq_of_field_eq η₁ ζ hfield t fun τ _ => hu τ
  have hyI₃ : g₃ y ∈ Ioo (0 : ℝ) 1 := hy.symm ▸ hb
  have hyI₂ : g₂ y ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g₃ g₂ y).1 hyI₃
  have hyI₁ : g₁ y ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g₃ g₁ y).1 hyI₃
  have hync₃ : y ∉ g₃.criticalPoints := fun h => hreg y h hy
  have hync₂ : y ∉ g₂.criticalPoints := by rwa [hc₃] at hync₃
  have hync₁ : y ∉ g₁.criticalPoints := fun h => hync₂ (by
    rw [hg₂c]
    exact Or.inl h)
  have hyQζ : y ∈ ζ.leftHandSet Q := (leftHandSet_congr hζ₃.symm Q) ▸ hyQ
  have hlimQ := (mem_leftHandSet_iff ζ hyI₂ hQc).1 hyQζ
  have hfwd : ∀ y₁, g₁ y₁ ∈ Ioo (0 : ℝ) 1 → y₁ ∉ g₁.criticalPoints →
      (∀ t, flow η₁ t y₁ ∉ C) → Tendsto (fun t => flow ζ t y₁) atTop (𝓝 Q) → False := by
    intro y₁ hI hnc hfree ht
    have ht' : Tendsto (fun t => flow η₁ t y₁) atTop (𝓝 Q) := ht.congr fun t => hζfree y₁ hfree t
    rcases tendsto_criticalPoint_or_tendsto_one η₁ hI with ⟨q, hq, hlim⟩ | hlim
    · exact hQf (tendsto_nhds_unique ht' hlim ▸ hq)
    have h1 : Tendsto (fun t => g₂ (flow η₁ t y₁)) atTop (𝓝 (g₂ Q)) :=
      (g₂.contMDiff.continuous.tendsto Q).comp ht'
    have h2 : Tendsto (fun t => g₂ (flow η₁ t y₁)) atTop (𝓝 1) :=
      hlim.congr fun t => (heq (hfree t)).symm
    exact (mem_Ioo_of_mem_criticalPoints hQc).2.ne (tendsto_nhds_unique h1 h2)
  obtain ⟨m, hmpos, hm⟩ : ∃ m > 0, ∀ x ∈ C, m ≤ g₂ x := by
    obtain ⟨x, hx, hmin⟩ := hCc.isCompact.exists_isMinOn ⟨P, hPC⟩
      g₂.contMDiff.continuous.continuousOn
    exact ⟨g₂ x, (hg₂pos x hx).1, fun x' hx' => hmin hx'⟩
  have hback : Tendsto (fun t => g₂ (flow ζ t y)) atBot (𝓝 0) := by
    rcases tendsto_criticalPoint_or_tendsto_zero ζ hyI₂ with ⟨p, hp, hlim⟩ | hlim
    swap
    · exact hlim
    exfalso
    have hsm := strictMono_value_flow ζ hyI₂ hync₂
    have h1 : Tendsto (fun t => g₂ (flow ζ t y)) atBot (𝓝 (g₂ p)) :=
      (g₂.contMDiff.continuous.tendsto p).comp hlim
    have h2 : Tendsto (fun t => g₂ (flow ζ t y)) atTop (𝓝 (g₂ Q)) :=
      (g₂.contMDiff.continuous.tendsto Q).comp hlimQ
    have hpy : g₂ p < g₂ y := by
      have h3 := hsm.monotone.le_of_tendsto h1 (-1)
      have h4 := hsm (show (-1 : ℝ) < 0 by norm_num)
      simp only [flow_zero] at h4
      exact h3.trans_lt h4
    have hyq : g₂ y < g₂ Q := by
      have h3 := hsm.monotone.ge_of_tendsto h2 1
      have h4 := hsm (show (0 : ℝ) < 1 by norm_num)
      simp only [flow_zero] at h4
      exact h4.trans_le h3
    have hp' := hp
    rw [hg₂c] at hp'
    rcases hp' with hp1 | hpP | hpQ
    · have hyp : y ∈ η₁.rightHandSet p := by
        rw [← (hold p hp1).1]
        exact (mem_rightHandSet_iff ζ hyI₂ hp).2 hlim
      have hfree : ∀ t, flow η₁ t y ∉ C := fun t =>
        (hold p hp1).2.notMem_of_mem_left
          ((flow_mem_rightHandSet_iff (ξ := η₁) hyI₁ hp1 t).2 hyp)
      exact hfwd y hyI₁ hync₁ hfree hlimQ
    · rw [hpP] at hpy
      linarith
    · rw [mem_singleton_iff] at hpQ
      rw [hpQ] at hpy
      exact lt_irrefl _ (hpy.trans hyq)
  obtain ⟨t, htm, ht0⟩ := ((hback.eventually (eventually_lt_nhds hmpos)).and
    (eventually_le_atBot (0 : ℝ))).exists
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = flow ζ t y := ⟨_, rfl⟩
  have htm' : g₂ y₁ < m := by rwa [hy₁]
  have hy₁I₂ : g₂ y₁ ∈ Ioo (0 : ℝ) 1 := hy₁ ▸ value_flow_mem_Ioo ζ hyI₂ t
  have hy₁I₁ : g₁ y₁ ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g₂ g₁ _).1 hy₁I₂
  have hy₁nc : y₁ ∉ g₁.criticalPoints := fun h => flow_notMem_criticalPoints ζ hync₂ t (by
    rw [← hy₁, hg₂c]
    exact Or.inl h)
  have hy₁Q : Tendsto (fun s => flow ζ s y₁) atTop (𝓝 Q) := by
    refine (mem_leftHandSet_iff ζ hy₁I₂ hQc).1 ?_
    rw [hy₁]
    exact (flow_mem_leftHandSet_iff (ξ := ζ) hyI₂ hQc t).2 hyQζ
  have hbfree : ∀ s ≤ (0 : ℝ), flow ζ s y₁ ∉ C := by
    intro s hs hmem'
    have h1 := hm _ hmem'
    have h2 := monotone_value_flow ζ y₁ hs
    simp only [flow_zero] at h2
    exact absurd (h1.trans h2) (not_le.2 htm')
  have hbeq : ∀ s ≤ (0 : ℝ), flow η₁ s y₁ = flow ζ s y₁ := fun s hs =>
    flow_eq_of_field_eq ζ η₁ hfield' s fun τ hτ => by
      rw [uIcc_of_ge hs] at hτ
      exact hbfree τ hτ.2
  obtain ⟨w, hw, τ, e⟩ : ∃ w ∈ S, ∃ τ, y₁ = flow η₁ τ (β w) := by
    by_contra hno
    refine hfwd y₁ hy₁I₁ hy₁nc (fun s hm' => hno ?_) hy₁Q
    obtain ⟨w, hw, τ, e⟩ := hCorb _ hm'
    refine ⟨w, hw, -s + τ, ?_⟩
    rw [← flow_flow, ← e, flow_neg_flow]
  have hback' : β w = flow η₁ (-τ) y₁ := by rw [e, flow_neg_flow]
  have hseg : ∀ s ∈ uIcc 0 (-τ), flow η₁ s y₁ ∉ C := by
    intro s hs
    rcases le_total s 0 with h | h
    · rw [hbeq s h]
      exact hbfree s h
    rcases le_total 0 (-τ) with h1 | h1
    swap
    · rw [uIcc_of_ge h1] at hs
      have h0 : s = 0 := le_antisymm hs.2 h
      rw [h0, hbeq 0 le_rfl]
      exact hbfree 0 le_rfl
    rw [uIcc_of_le h1] at hs
    have e2 : flow η₁ s y₁ = flow η₁ (s + τ) (β w) := by rw [e, flow_flow]
    rw [e2]
    exact (hβ w hw).2.2 _ (by linarith [hs.2])
  have hβy : β w = flow ζ (-τ + t) y := by
    rw [← flow_flow, ← hy₁, hback']
    exact (flow_eq_of_field_eq η₁ ζ hfield (-τ) hseg).symm
  have hβg : g₂ (β w) = cv := (heq (hβ w hw).1).trans (hβ w hw).2.1
  have hhit : g₂ (flow ζ (-τ + t) y) = cv := by rw [← hβy, hβg]
  obtain ⟨h1, h2⟩ := hitPoint_eq_of_value ζ hyI₂ hync₂ hhit
  refine ⟨h1, w, hw, h2.trans hβy.symm, ?_⟩
  obtain ⟨s, hs⟩ := exists_flow_eq_flow (ξ := η₃) (η := ζ) hζ₃ hyI₃ (-τ + t)
  have hyhit := hitPoint_eq_self η₃ hb hreg hy
  rw [hβy, hs, (hitPoint_flow η₃ hyhit.1 s).2, hyhit.2]

end Novikov.SmoothCobordism.Slide
