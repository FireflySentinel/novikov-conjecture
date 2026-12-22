module

public import Novikov.SmoothStructure.Handle.EngulfSphere
public import Novikov.SmoothStructure.Handle.EngulfCircle

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

theorem exists_engulf {k n q : ℕ} (h : k + n = q + 1 + 1) (hq : 3 ≤ q)
    {τ σ : DiffStructure (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))}
    (hτ : (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) id univ)
    (Γ : τ.Concordance σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (U : Opens ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hU : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      2 - δ < ‖w.1.1‖ ∨ (w.2 : ℝ) < δ → w ∈ U)
    (hΓ : Γ.total.restrict U = (τ.prod interval).restrict U)
    (K : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hK : IsCompact K) (hK2 : ∀ w ∈ K, ‖w.1.1‖ ≤ 2)
    (hK0 : ∀ w ∈ K, ‖w.1.1‖ = 2 ∨ w.2 = 0 → ‖w.1.2‖ < 2) :
    ∃ θ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      Γ.total.Smooth Γ.total θ ∧ Γ.total.Smooth Γ.total θ.symm ∧
      (∃ δ' > 0, ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
        2 - δ' ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ' → θ w = w) ∧
      (∀ w, (θ w).2 = 1 ↔ w.2 = 1) ∧
      (∃ R, ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
        R ≤ ‖w.1.2‖ → θ w = w) ∧
      (∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
        ‖w.1.1‖ < 2 ↔ ‖(θ w).1.1‖ < 2) ∧
      ∀ w ∈ K, ‖(θ.symm w).1.2‖ < 2 := by
  have core : ∃ θ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      Γ.total.Smooth Γ.total θ ∧ Γ.total.Smooth Γ.total θ.symm ∧
      (∃ C : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval),
        IsCompact C ∧ (∀ w ∈ C, ‖w.1.1‖ < 2 ∧ 0 < (w.2 : ℝ)) ∧ ∀ w ∉ C, θ w = w) ∧
      (∀ w, (θ w).2 = 1 ↔ w.2 = 1) ∧
      ∀ w ∈ K, ‖(θ.symm w).1.2‖ < 2 := by
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
    · refine ⟨Homeomorph.refl _, smooth_id_self _, smooth_id_self _,
        ⟨∅, isCompact_empty, fun w hw => hw.elim, fun _ _ => rfl⟩, fun _ => Iff.rfl,
        fun w _ => ?_⟩
      have : w.1.2 = 0 := Subsingleton.elim _ _
      change ‖w.1.2‖ < 2
      rw [this, norm_zero]
      exact two_pos
    · exact exists_engulf_circle h hq hτ hτ' Γ hδ hδ1 U hU hΓ K hK hK2 hK0
    · exact exists_engulf_sphere h hn hq hτ hτ' Γ hδ hδ1 U hU hΓ K hK hK2 hK0
  obtain ⟨θ, θs, θi, ⟨C, Cc, Cb, out⟩, top, Kc⟩ := core
  have nx : Continuous fun w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      × unitInterval => ‖w.1.1‖ := (continuous_fst.comp continuous_fst).norm
  have tc : Continuous fun w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      × unitInterval => (w.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  obtain ⟨d, d0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ w ∈ C, ‖w.1.1‖ < 2 - d ∧ d < (w.2 : ℝ) := by
    rcases C.eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, fun w hw => by
        rw [e] at hw
        exact hw.elim⟩
    obtain ⟨a, ha, mx⟩ := Cc.exists_isMaxOn e nx.continuousOn
    obtain ⟨b, hb, mn⟩ := Cc.exists_isMinOn e tc.continuousOn
    have p : 0 < 2 - ‖a.1.1‖ := sub_pos.2 (Cb a ha).1
    have r : 0 < (b.2 : ℝ) := (Cb b hb).2
    refine ⟨min ((2 - ‖a.1.1‖) / 2) ((b.2 : ℝ) / 2), lt_min (half_pos p) (half_pos r),
      fun w hw => ?_⟩
    have u : ‖w.1.1‖ ≤ ‖a.1.1‖ := mx hw
    have v : (b.2 : ℝ) ≤ w.2 := mn hw
    have s := min_le_left ((2 - ‖a.1.1‖) / 2) ((b.2 : ℝ) / 2)
    have t := min_le_right ((2 - ‖a.1.1‖) / 2) ((b.2 : ℝ) / 2)
    constructor <;> linarith
  obtain ⟨R, hR⟩ := Cc.exists_bound_of_continuousOn
    (continuous_snd.comp continuous_fst).continuousOn
  have inC : ∀ w ∈ C, θ w ∈ C := by
    intro w hw
    by_contra k
    have e := out (θ w) k
    rw [θ.injective e] at k
    exact k hw
  refine ⟨θ, θs, θi, ⟨d, d0, fun w hw => out w fun c => ?_⟩, top,
    ⟨R + 1, fun w hw => out w fun c => ?_⟩, fun w => ?_, Kc⟩
  · have a := hd w c
    rcases hw with hw | hw <;> linarith [a.1, a.2]
  · have a : ‖w.1.2‖ ≤ R := hR w c
    linarith
  · by_cases c : w ∈ C
    · exact iff_of_true (Cb w c).1 (Cb _ (inC w c)).1
    · rw [out w c]

end Novikov
