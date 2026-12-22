module

public import Novikov.SmoothCobordism.Fundamental.Basepoint

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_birth_data [Nonempty c.total] (ξ : f.GradientLikeField) (hξ : ξ.IsNice)
    (h₀ : ξ.criticalOfIndex 0 = ∅) (htop : ξ.criticalOfIndex (k + 2) = ∅) {j : ℕ} (hj : j ≤ k) :
    niceLevel k (j + 1) ∈ Ioo (0 : ℝ) 1 ∧
    (∀ r ∈ f.criticalPoints, f r ≠ niceLevel k (j + 1)) ∧
    ∃ (x₀ : c.total) (Z : Set c.total), f x₀ = niceLevel k (j + 1) ∧
      (cobordismModel (k + 1)).IsInteriorPoint x₀ ∧ IsClosed Z ∧ x₀ ∉ Z ∧
      ∀ y, f y = niceLevel k (j + 1) → ∀ r ∈ f.criticalPoints,
        y ∈ ξ.leftHandSet r ∨ y ∈ ξ.rightHandSet r → y ∈ Z := by
  set a := niceLevel k (j + 1) with ha
  have ha0 : 0 < a := (niceLevel_nonneg (k := k) j).trans_lt
    (niceLevel_strictMono (Nat.lt_succ_self j))
  have ha1 : a < 1 := by
    refine (niceLevel_strictMono (show j + 1 < k + 3 by omega)).trans_le
      (niceLevel_le_one le_rfl)
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, ha1⟩
  refine ⟨haI, fun r hr => hξ.ne_niceLevel hr _, ?_⟩
  obtain ⟨x₀, hx₀, hint, havoid⟩ := ξ.exists_generic_point h₀ htop haI
  have hxI : f x₀ ∈ Ioo (0 : ℝ) 1 := hx₀ ▸ haI
  set lo := niceLevel k 1 with hlo
  set hi := niceLevel k (k + 2) with hhi
  have hlo0 : 0 < lo := (niceLevel_nonneg (k := k) 0).trans_lt
    (niceLevel_strictMono (Nat.lt_succ_self 0))
  have hhi1 : hi < 1 := (niceLevel_strictMono (show k + 2 < k + 3 by omega)).trans_le
    (niceLevel_le_one le_rfl)
  have hidx : ∀ r (hr : r ∈ f.criticalPoints), 1 ≤ ξ.index r hr ∧ ξ.index r hr ≤ k + 1 := by
    intro r hr
    have hp : r ∈ ξ.criticalOfIndex (ξ.index r hr) := ⟨hr, rfl⟩
    have h2 := ξ.index_le r hr
    refine ⟨Nat.one_le_iff_ne_zero.2 fun h => ?_, Nat.lt_succ_iff.1 (lt_of_le_of_ne h2 fun h => ?_)⟩
    · rw [h, h₀] at hp
      exact hp
    · rw [h, htop] at hp
      exact hp
  have hvlo : ∀ r ∈ f.criticalPoints, lo ≤ f r := by
    intro r hr
    rw [hξ.value_eq hr]
    exact (niceLevel_strictMono.monotone (hidx r hr).1).trans (niceLevel_lt_niceValue _).le
  have hvhi : ∀ r ∈ f.criticalPoints, f r ≤ hi := by
    intro r hr
    rw [hξ.value_eq hr]
    exact (niceValue_lt_niceLevel _).le.trans
      (niceLevel_strictMono.monotone (Nat.succ_le_succ (hidx r hr).2))
  set Zd : Set c.total := ⋂ t : ℝ, {y | lo ≤ f (Rearrange.flow ξ t y)} with hZd
  set Zu : Set c.total := ⋂ t : ℝ, {y | f (Rearrange.flow ξ t y) ≤ hi} with hZu
  have hcont : ∀ t, Continuous fun y => f (Rearrange.flow ξ t y) := fun t =>
    f.contMDiff.continuous.comp (Rearrange.continuous_flow_point ξ t)
  have hZc : IsClosed (Zd ∪ Zu) :=
    (isClosed_iInter fun t => isClosed_le continuous_const (hcont t)).union
      (isClosed_iInter fun t => isClosed_le (hcont t) continuous_const)
  refine ⟨x₀, Zd ∪ Zu, hx₀, hint, hZc, ?_, fun y hy r hr h => ?_⟩
  · rintro (h | h)
    · rw [hZd, mem_iInter] at h
      rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero ξ hxI with ⟨p, hp, ht⟩ | ht
      · exact (havoid p hp).2 ((Rearrange.mem_rightHandSet_iff ξ hxI hp).2 ht)
      · exact absurd (ge_of_tendsto' ht h) (not_le.2 hlo0)
    · rw [hZu, mem_iInter] at h
      rcases Rearrange.tendsto_criticalPoint_or_tendsto_one ξ hxI with ⟨p, hp, ht⟩ | ht
      · exact (havoid p hp).1 ((Rearrange.mem_leftHandSet_iff ξ hxI hp).2 ht)
      · exact absurd (le_of_tendsto' ht h) (not_le.2 hhi1)
  · have hyI : f y ∈ Ioo (0 : ℝ) 1 := hy ▸ haI
    rcases h with h | h
    · refine Or.inr (mem_iInter.2 fun t => ?_)
      exact (Rearrange.value_le_of_tendsto_atTop
        ((Rearrange.mem_leftHandSet_iff ξ hyI hr).1 h) t).trans (hvhi r hr)
    · refine Or.inl (mem_iInter.2 fun t => ?_)
      exact (hvlo r hr).trans (Rearrange.le_value_of_tendsto_atBot
        ((Rearrange.mem_rightHandSet_iff ξ hyI hr).1 h) t)

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
