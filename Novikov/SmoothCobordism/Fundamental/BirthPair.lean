module

public import Novikov.SmoothCobordism.Fundamental.BirthData
public import Novikov.SmoothCobordism.HandleSlide.Birth
public import Novikov.SmoothCobordism.Slide.LevelMarking
public import Novikov.SmoothCobordism.Slide.Orbit
public import Novikov.SmoothCobordism.Slide.Remove

@[expose] public section

noncomputable section

open Set Function Filter Topology
open Novikov.SmoothCobordism.HandleHomology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.RelativeCobordism

universe u

open MorseFunction MorseFunction.GradientLikeField Slide Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_birth_pair_of_nice [ConnectedSpace c.total] [Nonempty V] [Nonempty V'] {r : ℕ}
    (hr : 2 ≤ r) (hrk : r + 2 ≤ k) {ξ : f.GradientLikeField} (hξ : ξ.IsNice)
    (hlow : ∀ l < r, ξ.criticalOfIndex l = ∅) (hhigh : ∀ l, k < l → ξ.criticalOfIndex l = ∅) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (P Q : c.total), η.IsNice ∧
      (∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x) ∧
      g.criticalPoints = f.criticalPoints ∪ {P, Q} ∧ P ∉ f.criticalPoints ∧
      Q ∉ f.criticalPoints ∧
      (∀ y l, y ∈ η.criticalOfIndex l ↔
        y ∈ ξ.criticalOfIndex l ∨ y = P ∧ l = r + 2 ∨ y = Q ∧ l = r + 1) ∧
      (∀ z ∈ f.criticalPoints,
        η.leftHandSet z = ξ.leftHandSet z ∧ η.rightHandSet z = ξ.rightHandSet z) ∧
      (∃ y, η.rightHandSet Q ∩ η.leftHandSet P ∩ g ⁻¹' {niceLevel k (r + 2)} = {y}) ∧
      (∀ z ∈ ξ.criticalOfIndex r, Disjoint (η.rightHandSet z) (η.leftHandSet Q)) ∧
      ∃ C : Set c.total, IsClosed C ∧ (∀ y ∈ C, (cobordismModel (k + 1)).IsInteriorPoint y) ∧
        ∀ y ∉ C, η.toFun y = ξ.toFun y := by
  have : Nonempty c.total := ConnectedSpace.toNonempty
  obtain ⟨haI, hreg, x₀, Z, hx₀, hint, hZ, hx₀Z, hhand⟩ := exists_birth_data ξ hξ
    (hlow 0 (by omega)) (hhigh (k + 2) (by omega)) (j := r + 1) (by omega)
  set a := niceLevel k (r + 1 + 1) with ha
  obtain ⟨g₀, η₀, P, Q, C, hC, hCint, -, -, heq, hfield, hcrit, hP, hQ, hQa, haP, hidx, hold,
      hord, s₁, s₂, u₀, v₀, hs₁, hs₂, -, -, hmeet, -⟩ :=
    HandleSlide.exists_birth (p := r + 1) (m := k - r) (by omega) (by omega) f ξ haI hreg x₀ hx₀
      hint Z hZ hx₀Z hhand
  obtain ⟨g, η, hc, hη, hgidx, hnice, -, hbd⟩ := η₀.exists_nice (hord hξ.isOrdered)
  have hleft : ∀ p, η.leftHandSet p = η₀.leftHandSet p := leftHandSet_congr hη
  have hright : ∀ p, η.rightHandSet p = η₀.rightHandSet p := rightHandSet_congr hη
  have hindex : ∀ y l, y ∈ η.criticalOfIndex l ↔
      y ∈ ξ.criticalOfIndex l ∨ y = P ∧ l = r + 2 ∨ y = Q ∧ l = r + 1 := fun y l => by
    rw [hgidx]
    exact hidx y l
  have hPc : P ∈ g₀.criticalPoints := hcrit ▸ Or.inr (Or.inl rfl)
  have hQc : Q ∈ g₀.criticalPoints := hcrit ▸ Or.inr (Or.inr rfl)
  have hPg : P ∈ g.criticalPoints := hc ▸ hPc
  have hQg : Q ∈ g.criticalPoints := hc ▸ hQc
  have hPv : g P = niceValue k (r + 2) := hnice _ _ ((hindex P _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hQv : g Q = niceValue k (r + 1) := hnice _ _ ((hindex Q _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hQb : g Q < a := hQv ▸ niceValue_lt_niceLevel (r + 1)
  have hbP : a < g P := hPv ▸ niceLevel_lt_niceValue (r + 2)
  have hreg₀ : ∀ p ∈ g₀.criticalPoints, g₀ p ≠ a := by
    intro p hp
    rw [hcrit] at hp
    rcases hp with hp | rfl | rfl
    · rw [heq (hold p hp).1]
      exact hreg p hp
    · exact haP.ne'
    · exact hQa.ne
  have hcross : ∀ {h : c.MorseFunction} (ζ : h.GradientLikeField) {y : c.total},
      h y ∈ Ioo (0 : ℝ) 1 → P ∈ h.criticalPoints → Q ∈ h.criticalPoints → h Q < a → a < h P →
      y ∈ ζ.leftHandSet P → y ∈ ζ.rightHandSet Q → ∃ t, h (flow ζ t y) = a := by
    intro h ζ y hy hPh hQh hQ' hP' hl hr'
    have htop : Tendsto (fun t => h (flow ζ t y)) atTop (𝓝 (h P)) :=
      (h.contMDiff.continuous.tendsto P).comp ((mem_leftHandSet_iff ζ hy hPh).1 hl)
    have hbot : Tendsto (fun t => h (flow ζ t y)) atBot (𝓝 (h Q)) :=
      (h.contMDiff.continuous.tendsto Q).comp ((mem_rightHandSet_iff ζ hy hQh).1 hr')
    obtain ⟨t₁, ht₁⟩ := (htop.eventually (lt_mem_nhds hP')).exists
    obtain ⟨t₀, ht₀⟩ := (hbot.eventually (gt_mem_nhds hQ')).exists
    exact intermediate_value_univ t₀ t₁
      (h.contMDiff.continuous.comp (continuous_flow_time ζ y)) ⟨ht₀.le, ht₁.le⟩
  set z := s₁ u₀ with hz
  have hz₂ : z = s₂ v₀ := (hmeet u₀ v₀).2 ⟨rfl, rfl⟩
  have hz1 : z ∈ g₀ ⁻¹' {a} ∩ η₀.leftHandSet P := hs₁ ▸ mem_range_self u₀
  have hz2 : z ∈ g₀ ⁻¹' {a} ∩ η₀.rightHandSet Q := hs₂ ▸ hz₂ ▸ mem_range_self v₀
  have honly : ∀ y, g₀ y = a → y ∈ η₀.leftHandSet P → y ∈ η₀.rightHandSet Q → y = z := by
    intro y hy hl hr'
    have h₁ : y ∈ range s₁ := by
      rw [hs₁]
      exact ⟨hy, hl⟩
    have h₂ : y ∈ range s₂ := by
      rw [hs₂]
      exact ⟨hy, hr'⟩
    obtain ⟨w, hw⟩ := h₁
    obtain ⟨w', hw'⟩ := h₂
    rw [← hw, ((hmeet w w').1 (hw.trans hw'.symm)).1]
  have hz0 : g₀ z ∈ Ioo (0 : ℝ) 1 := by
    rw [show g₀ z = a from hz1.1]
    exact haI
  have hzg : g z ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g₀ g z).1 hz0
  have hzc : z ∉ g.criticalPoints := fun h => hreg₀ z (hc ▸ h) hz1.1
  have hzl : z ∈ η.leftHandSet P := (hleft P).symm ▸ hz1.2
  have hzr : z ∈ η.rightHandSet Q := (hright Q).symm ▸ hz2.2
  obtain ⟨t, ht⟩ := hcross η hzg hPg hQg hQb hbP hzl hzr
  have hone : ∃ y, η.rightHandSet Q ∩ η.leftHandSet P ∩ g ⁻¹' {a} = {y} := by
    refine ⟨flow η t z, Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨⟨?_, ?_⟩, ht⟩)⟩
    · obtain ⟨⟨hr', hl⟩, hyv⟩ := hy
      have hyg : g y ∈ Ioo (0 : ℝ) 1 := by
        rw [show g y = a from hyv]
        exact haI
      have hy0 : g₀ y ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g g₀ y).1 hyg
      rw [hleft] at hl
      rw [hright] at hr'
      obtain ⟨s, hs⟩ := hcross η₀ hy0 hPc hQc hQa haP hl hr'
      have hsz : flow η₀ s y = z := honly _ hs ((flow_mem_leftHandSet_iff (ξ := η₀) hy0 hPc s).2 hl)
        ((flow_mem_rightHandSet_iff (ξ := η₀) hy0 hQc s).2 hr')
      have hyz : y = flow η₀ (-s) z := by
        rw [← hsz, flow_flow, neg_add_cancel, flow_zero]
      obtain ⟨s', hs'⟩ := exists_flow_eq_flow (ξ := η) (η := η₀) hη.symm hzg (-s)
      have hys : y = flow η s' z := hyz.trans hs'
      have e : s' = t := by
        refine (strictMono_value_flow η hzg hzc).injective ?_
        rw [← hys, ht]
        exact hyv
      rw [mem_singleton_iff, hys, e]
    · exact (flow_mem_rightHandSet_iff (ξ := η) hzg hQg t).2 hzr
    · exact (flow_mem_leftHandSet_iff (ξ := η) hzg hPg t).2 hzl
  refine ⟨g, η, P, Q, hnice, ?_, hc.trans hcrit, hP, hQ, hindex, fun p hp =>
    ⟨(hleft p).trans (hold p hp).2.1, (hright p).trans (hold p hp).2.2.1⟩, hone,
    fun p hp => ?_, C, hC, hCint, fun y hy => (congrFun hη y).trans (hfield y hy)⟩
  · have h0 : ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g₀ x = f x := by
      refine eventually_of_mem (hC.isOpen_compl.mem_nhdsSet.2 fun x hx h => ?_) fun x hx => heq hx
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCint x h) hx
    filter_upwards [hbd, h0] with x h₁ h₂ using h₁.trans h₂
  · rw [hright, hleft, (hold p hp.1).2.2.1]
    refine disjoint_left.2 fun x hx hxQ => ?_
    have hxC : x ∉ C := disjoint_left.1 (hold p hp.1).2.2.2.2 hx
    have hfx : f x ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨(mem_Ioo_of_mem_criticalPoints hp.1).1.trans_le
        (le_apply_of_mem_rightHandSet' ξ hx), ?_⟩
      rw [← heq hxC]
      exact ((apply_le_of_mem_leftHandSet' η₀ hxQ).trans_lt hQa).trans haI.2
    have hgx : g₀ x ∈ Ioo (0 : ℝ) 1 := by
      rw [heq hxC]
      exact hfx
    have hstay : ∀ t, flow ξ t x ∉ C := fun t =>
      disjoint_left.1 (hold p hp.1).2.2.2.2 ((flow_mem_rightHandSet_iff (ξ := ξ) hfx hp.1 t).2 hx)
    have hsame : ∀ t, 0 ≤ t → flow ξ t x = flow η₀ t x := by
      intro t ht'
      have key := flow_eq_of_isMIntegralCurveOn_smul η₀ (α := fun s => flow ξ s x)
        (h := fun _ => 1) continuous_const ht' (fun s _ => by
          have h₁ := (isMIntegralCurve_flow ξ x s).hasMFDerivWithinAt (s := Icc 0 t)
          have e : Rearrange.field ξ (flow ξ s x) =
              (1 : ℝ) • Rearrange.field η₀ (flow ξ s x) := by
            rw [one_smul]
            change speed (f (flow ξ s x)) • ξ.toFun (flow ξ s x) =
              speed (g₀ (flow ξ s x)) • η₀.toFun (flow ξ s x)
            rw [heq (hstay s), hfield _ (hstay s)]
          rw [e] at h₁
          exact h₁)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, flow_zero]
        using key
    have hlim : Tendsto (fun t => flow ξ t x) atTop (𝓝 Q) :=
      ((mem_leftHandSet_iff η₀ hgx hQc).1 hxQ).congr' <| by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht' using (hsame t ht').symm
    rcases tendsto_criticalPoint_or_tendsto_one ξ hfx with ⟨w, hw, h⟩ | h
    · exact hQ (tendsto_nhds_unique hlim h ▸ hw)
    · have h₁ : Tendsto (fun t => g₀ (flow ξ t x)) atTop (𝓝 1) :=
        h.congr fun t => (heq (hstay t)).symm
      have h₂ := tendsto_nhds_unique h₁ ((g₀.contMDiff.continuous.tendsto Q).comp hlim)
      exact (hQa.trans haI.2).ne' h₂

end Novikov.SmoothCobordism.RelativeCobordism
