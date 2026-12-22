module

public import Novikov.SmoothCobordism.Fundamental.Nice

@[expose] public section

noncomputable section

open Set Function Filter Topology
open Novikov.SmoothCobordism.HandleHomology

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem IsNice.index_lt_of_value_lt {ξ : f.GradientLikeField} (hξ : ξ.IsNice) {p q : c.total}
    (hp : p ∈ f.criticalPoints) (hq : q ∈ f.criticalPoints) (h : f q < f p) :
    ξ.index q hq < ξ.index p hp := by
  rw [hξ.value_eq hp, hξ.value_eq hq] at h
  by_contra hle
  have : (ξ.index p hp : ℝ) ≤ ξ.index q hq := by exact_mod_cast not_lt.1 hle
  refine absurd h (not_lt.2 ?_)
  unfold niceValue
  gcongr

theorem IsNice.not_link_of_disjoint {ξ : f.GradientLikeField} (hξ : ξ.IsNice) {p : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex (l + 1)) (hlow : ∀ n < l, ξ.criticalOfIndex n = ∅)
    (h : ∀ q ∈ ξ.criticalOfIndex l,
      Disjoint (ξ.rightHandSet q ∩ f ⁻¹' {niceLevel k (l + 1)}) (ξ.leftHandSet p)) :
    ∀ q ∈ f.criticalPoints, ¬Rearrange.Link ξ q p := by
  intro q hq hL
  have hlt := ξ.value_lt_of_link hL
  obtain ⟨-, -, -, x, hx, hb, ht⟩ := hL
  have hi := hξ.index_lt_of_value_lt hp.1 hq hlt
  rw [hp.2] at hi
  have hql : ξ.index q hq = l := by
    refine le_antisymm (Nat.lt_succ_iff.1 hi) (not_lt.1 fun hn => ?_)
    exact (hlow _ hn).le (show q ∈ ξ.criticalOfIndex (ξ.index q hq) from ⟨hq, rfl⟩)
  have hfq : f q < niceLevel k (l + 1) := by
    rw [hξ.value_eq hq, hql]
    exact niceValue_lt_niceLevel l
  have hfp : niceLevel k (l + 1) < f p := by
    rw [hξ.value_eq hp.1, hp.2]
    exact niceLevel_lt_niceValue (l + 1)
  have hcont : Continuous fun t => f (Rearrange.flow ξ t x) :=
    f.contMDiff.continuous.comp (Rearrange.continuous_flow_time ξ x)
  have hbot : ∀ᶠ t in atBot, f (Rearrange.flow ξ t x) < niceLevel k (l + 1) :=
    ((f.contMDiff.continuous.tendsto q).comp hb).eventually (Iio_mem_nhds hfq)
  have htop : ∀ᶠ t in atTop, niceLevel k (l + 1) < f (Rearrange.flow ξ t x) :=
    ((f.contMDiff.continuous.tendsto p).comp ht).eventually (Ioi_mem_nhds hfp)
  obtain ⟨s, hs⟩ := hbot.exists
  obtain ⟨t, ht'⟩ := htop.exists
  obtain ⟨r, hr⟩ : ∃ r, f (Rearrange.flow ξ r x) = niceLevel k (l + 1) :=
    intermediate_value_univ s t hcont ⟨hs.le, ht'.le⟩
  have hy : f (Rearrange.flow ξ r x) ∈ Ioo (0 : ℝ) 1 := Rearrange.value_flow_mem_Ioo ξ hx r
  have hshift : ∀ (F : Filter ℝ), Tendsto (fun τ => τ + r) F F → ∀ z,
      Tendsto (fun τ => Rearrange.flow ξ τ x) F (𝓝 z) →
        Tendsto (fun τ => Rearrange.flow ξ τ (Rearrange.flow ξ r x)) F (𝓝 z) := by
    intro F hF z hz
    exact (hz.comp hF).congr fun τ => (Rearrange.flow_flow ξ τ r x).symm
  refine Set.disjoint_left.1 (h q ⟨hq, hql⟩) ⟨?_, hr⟩ ?_
  · exact (Rearrange.mem_rightHandSet_iff ξ hy hq).2
      (hshift atBot (tendsto_atBot_add_const_right _ r tendsto_id) q hb)
  · exact (Rearrange.mem_leftHandSet_iff ξ hy hp.1).2
      (hshift atTop (tendsto_atTop_add_const_right _ r tendsto_id) p ht)

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
