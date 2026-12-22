module

public import Novikov.TopologicalBordism.Embedding
public import Novikov.Microbundle.Statements

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

theorem exists_normalMicrobundle_euclidean (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin d → ℝ) M] :
    ∃ (k : ℕ) (i : M → Fin (d + k) → ℝ),
      0 < k ∧ IsClosedEmbedding i ∧ Nonempty (NormalMicrobundle (range i) k) := by
  obtain ⟨N, e, he⟩ := exists_isClosedEmbedding_euclidean_of_compact d M
  let pad : (Fin N → ℝ) → Fin (N + (d + 1)) → ℝ := fun v => Fin.append v 0
  have hpad : IsClosedEmbedding pad := by
    have h : Function.LeftInverse
        (fun (w : Fin (N + (d + 1)) → ℝ) i => w (Fin.castAdd (d + 1) i)) pad :=
      fun v => funext fun i => Fin.append_left _ _ i
    have hc : Continuous pad := by
      refine continuous_pi fun i => ?_
      induction i using Fin.addCases with
      | left i =>
        simp only [pad, Fin.append_left]
        exact continuous_apply i
      | right j =>
        simp only [pad, Fin.append_right]
        exact continuous_const
    exact h.isClosedEmbedding
      (continuous_pi fun i => continuous_apply (Fin.castAdd (d + 1) i)) hc
  let e' : M → Fin (N + (d + 1)) → ℝ := pad ∘ e
  have he' : IsClosedEmbedding e' := hpad.comp he
  let h := he'.isEmbedding.toHomeomorph
  let _ : ChartedSpace (Fin d → ℝ) (range e') :=
    { atlas := (fun c => h.symm.transOpenPartialHomeomorph c) '' atlas (Fin d → ℝ) M
      chartAt := fun x => h.symm.transOpenPartialHomeomorph (chartAt (Fin d → ℝ) (h.symm x))
      mem_chart_source := fun x => mem_chart_source (Fin d → ℝ) (h.symm x)
      chart_mem_atlas := fun x => mem_image_of_mem _ (chart_mem_atlas _ _) }
  have : IsEmpty (Subtype.val '' (∅ : Set (range e')) : Set (Fin (N + (d + 1)) → ℝ)) := by
    rw [image_empty]
    exact isEmpty_coe_sort.mpr rfl
  let γ : NormalMicrobundle (Subtype.val '' (∅ : Set (range e')) : Set (Fin (N + (d + 1)) → ℝ))
      (N + (d + 1) - d) :=
    { total := ∅
      isOpen_total := isOpen_empty
      bundle :=
        { sectionMap := ⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩
          projection := ⟨fun z => (notMem_empty _ z.property).elim,
            continuous_of_discreteTopology⟩
          projection_section := fun x => isEmptyElim x
          localCoordinates := fun x => isEmptyElim x }
      section_eq := fun x => isEmptyElim x }
  obtain ⟨s, ξ, -⟩ := normalMicrobundle_stable_existence (m := d) (w := N + (d + 1))
    he'.isClosed_range (C := ∅) (U := ∅) isClosed_empty isOpen_empty subset_rfl γ
  let a : (Fin (N + (d + 1)) → ℝ) × (Fin s → ℝ) ≃ₜ (Fin (d + (N + (d + 1) - d + s)) → ℝ) :=
    (NormalMicrobundle.appendHomeomorph (N + (d + 1)) s).trans
      (Homeomorph.piCongrLeft (Y := fun _ => ℝ)
        (finCongr (show N + (d + 1) + s = d + (N + (d + 1) - d + s) by omega)))
  let i : M → Fin (d + (N + (d + 1) - d + s)) → ℝ := fun x => a (e' x, 0)
  have hz : IsClosedEmbedding fun w : Fin (N + (d + 1)) → ℝ => (w, (0 : Fin s → ℝ)) :=
    Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  have hi : IsClosedEmbedding i := a.isClosedEmbedding.comp (hz.comp he')
  have hr : a '' (range e' ×ˢ ({0} : Set (Fin s → ℝ))) = range i := by
    ext y
    constructor
    · rintro ⟨⟨w, t⟩, ⟨⟨x, rfl⟩, ht⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(e' x, 0), ⟨mem_range_self x, rfl⟩, rfl⟩
  exact ⟨N + (d + 1) - d + s, i, by omega, hi, ⟨hr ▸ ξ.transport a⟩⟩

theorem isEuclideanNeighborhoodRetract_of_compactManifold (d : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (Fin d → ℝ) M] :
    IsEuclideanNeighborhoodRetract M := by
  obtain ⟨k, i, -, hi, ⟨ν⟩⟩ := exists_normalMicrobundle_euclidean d M
  let h := hi.isEmbedding.toHomeomorph
  refine ⟨d + k, ν.total, ν.isOpen_total,
    ⟨fun x => ⟨i x, ν.subset_total (mem_range_self x)⟩, hi.continuous.subtype_mk _⟩,
    ⟨fun z => h.symm (ν.bundle.projection z),
      h.symm.continuous.comp ν.bundle.projection.continuous⟩, fun x => ?_⟩
  have e : (⟨i x, ν.subset_total (mem_range_self x)⟩ : ν.total) =
      ν.bundle.sectionMap ⟨i x, mem_range_self x⟩ :=
    Subtype.ext (ν.section_eq ⟨i x, mem_range_self x⟩).symm
  change h.symm (ν.bundle.projection ⟨i x, _⟩) = x
  rw [e, ν.bundle.projection_section]
  exact h.symm_apply_apply x

end Novikov
