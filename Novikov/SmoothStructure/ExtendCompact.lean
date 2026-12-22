module

public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter

namespace Novikov

theorem exists_homeomorph_extend_compact {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {j : Y → X} (hj : IsOpenEmbedding j) (φ : Y ≃ₜ Y) {K : Set Y}
    (hK : IsCompact K) (h : ∀ y ∉ K, φ y = y) :
    ∃ H : X ≃ₜ X, (∀ y, H (j y) = j (φ y)) ∧ ∀ x ∉ j '' K, H x = x := by
  classical
  have h' : ∀ y ∉ K, φ.symm y = y := fun y hy => by
    conv_lhs => rw [← h y hy]
    exact φ.symm_apply_apply y
  let f : (Y ≃ₜ Y) → X → X := fun ψ x => if hx : x ∈ range j then j (ψ hx.choose) else x
  have fj : ∀ (ψ : Y ≃ₜ Y) y, f ψ (j y) = j (ψ y) := by
    intro ψ y
    have hy : j y ∈ range j := mem_range_self y
    have e : hy.choose = y := hj.injective hy.choose_spec
    simp only [f, dite_eq_left hy, e]
  have fc : ∀ (ψ : Y ≃ₜ Y) x, x ∉ range j → f ψ x = x := fun ψ x hx => dite_eq_right hx
  have fK : ∀ (ψ : Y ≃ₜ Y), (∀ y ∉ K, ψ y = y) → ∀ x ∉ j '' K, f ψ x = x := by
    intro ψ hψ x hx
    by_cases hr : x ∈ range j
    · obtain ⟨y, rfl⟩ := hr
      rw [fj, hψ y fun k => hx ⟨y, k, rfl⟩]
    · exact fc ψ x hr
  have inv : ∀ ψ : Y ≃ₜ Y, LeftInverse (f ψ.symm) (f ψ) := by
    intro ψ x
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [fj, fj, ψ.symm_apply_apply]
    · rw [fc _ _ hx, fc _ _ hx]
  have closed : IsClosed (j '' K) := (hK.image hj.continuous).isClosed
  have cont : ∀ ψ : Y ≃ₜ Y, (∀ y ∉ K, ψ y = y) → Continuous (f ψ) := by
    intro ψ hψ
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      have : ContinuousAt (f ψ ∘ j) y := by
        have e : f ψ ∘ j = j ∘ ψ := funext (fj ψ)
        rw [e]
        exact (hj.continuous.comp ψ.continuous).continuousAt
      exact hj.continuousAt_iff.1 this
    · have n : x ∉ j '' K := fun ⟨y, _, e⟩ => hx ⟨y, e⟩
      refine continuousAt_id.congr ?_
      filter_upwards [closed.isOpen_compl.mem_nhds n] with z hz
      exact (fK ψ hψ z hz).symm
  have inv' : LeftInverse (f φ) (f φ.symm) := by
    have := inv φ.symm
    rwa [φ.symm_symm] at this
  exact ⟨⟨⟨f φ, f φ.symm, inv φ, inv'⟩, cont φ h, cont φ.symm h'⟩, fj φ, fK φ h⟩

end Novikov
