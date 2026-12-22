module

public import Novikov.LefschetzDuality.Poincare

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  {hf : IsQuotientCoveringMap f π} {N : ℕ} {μ : OrientationFamily M N}

lemma nonempty_boundedConvexHomeomorph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set F) (hU : IsOpen U) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) : Nonempty (F ≃ₜ U) := by
  have hi : (interior U).Nonempty := hU.interior_eq.symm ▸ hne
  obtain ⟨e, he, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  rw [hU.interior_eq] at he
  exact ⟨Homeomorph.unitBall.trans ((e.image U).trans (Homeomorph.setCongr he)).symm⟩

variable [T2Space M]

lemma dual_chart_convex (c : OpenPartialHomeomorph M (Fin N → ℝ)) {B : Set (Fin N → ℝ)}
    (hB : BoundedConvexOpen B) (hBt : B ⊆ c.target) : Dual R hf μ (c.symm '' B) := by
  by_cases hne : B.Nonempty
  · obtain ⟨e₁⟩ := nonempty_boundedConvexHomeomorph B hB.1 hB.2.1 hB.2.2 hne
    let e₂ : B ≃ₜ c.symm '' B := c.symm.homeomorphOfImageSubsetSource hBt rfl
    obtain ⟨S⟩ := exists_sheet hf (c.symm '' B) (e₁.trans e₂)
    exact dual_sheet S (c.isOpen_image_symm_of_subset_target hB.1 hBt)
  · rw [not_nonempty_iff_eq_empty.mp hne, image_empty]
    exact dual_empty

lemma dual_chart_open [LocallyCompactSpace M] (c : OpenPartialHomeomorph M (Fin N → ℝ))
    {O : Set (Fin N → ℝ)} (hO : IsOpen O) (hOt : O ⊆ c.target) :
    Dual R hf μ (c.symm '' O) := by
  let P (A : Set M) := ∃ B : Set (Fin N → ℝ), BoundedConvexOpen B ∧ B ⊆ c.target ∧ A = c.symm '' B
  have hP : ∀ A, P A → IsOpen A ∧ Dual R hf μ A := by
    rintro A ⟨B, hB, hBt, rfl⟩
    exact ⟨c.isOpen_image_symm_of_subset_target hB.1 hBt, dual_chart_convex c hB hBt⟩
  have hPi : ∀ A B, P A → P B → P (A ∩ B) := by
    rintro _ _ ⟨B₁, h₁, t₁, rfl⟩ ⟨B₂, h₂, t₂, rfl⟩
    refine ⟨B₁ ∩ B₂, boundedConvexOpen_inter h₁ h₂, inter_subset_left.trans t₁, ?_⟩
    exact (c.symm.injOn.image_inter t₁ t₂).symm
  have e : c.symm '' O =
      ⋃ B : {B : Set (Fin N → ℝ) // BoundedConvexOpen B ∧ B ⊆ O}, c.symm '' B.1 := by
    conv_lhs => rw [open_union_boundedConvexOpen O hO]
    exact image_iUnion
  rw [e]
  exact dual_biUnion P hP hPi _ fun B => ⟨B.1, B.2.1, B.2.2.trans hOt, rfl⟩

lemma dual_open [ChartedSpace (Fin N → ℝ) M] {V : Set M} (hV : IsOpen V) : Dual R hf μ V := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin N → ℝ) M
  have hchart : ∀ A : Set M, (IsOpen A ∧ ∃ x : M, A ⊆ (chartAt (Fin N → ℝ) x).source) →
      IsOpen A ∧ Dual R hf μ A := by
    rintro A ⟨hA, x, hx⟩
    set c := chartAt (Fin N → ℝ) x with hc
    refine ⟨hA, ?_⟩
    have e : c.symm '' (c '' A) = A := c.symm_image_image_of_subset_source hx
    rw [← e]
    exact dual_chart_open c (c.isOpen_image_of_subset_source hA hx)
      (image_subset_iff.mpr fun y hy => c.map_source (hx hy))
  have hcov : (⋃ x : M, (chartAt (Fin N → ℝ) x).source ∩ V) = V := by
    rw [← iUnion_inter]
    refine inter_eq_right.mpr fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩
  rw [← hcov]
  refine dual_biUnion (fun A => IsOpen A ∧ ∃ x : M, A ⊆ (chartAt (Fin N → ℝ) x).source) hchart
    (fun A B hA hB => ⟨hA.1.inter hB.1, hA.2.imp fun x h => inter_subset_left.trans h⟩)
    _ fun x => ⟨(chartAt (Fin N → ℝ) x).open_source.inter hV, x, inter_subset_left⟩

lemma dual_univ [ChartedSpace (Fin N → ℝ) M] : Dual R hf μ (univ : Set M) :=
  dual_open isOpen_univ

end Novikov.LefschetzDuality
