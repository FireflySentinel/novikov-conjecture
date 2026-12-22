module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

theorem exists_trivialization_along {E₀ E B₀ B H : Type*} [TopologicalSpace E₀]
    [TopologicalSpace E] [TopologicalSpace B₀] [TopologicalSpace B] [TopologicalSpace H]
    (ι : E₀ → E) (hι : IsOpenEmbedding ι) (j : B₀ → B) (hj : IsOpenEmbedding j)
    (e : OpenPartialHomeomorph E₀ (B₀ × H)) (a₀ : E₀) (ha : a₀ ∈ e.source) :
    ∃ e' : OpenPartialHomeomorph E (B × H), ι a₀ ∈ e'.source ∧
      ∀ z ∈ e'.source, ∃ a ∈ e.source, ι a = z ∧ e' z = (j (e a).1, (e a).2) := by
  have : Nonempty E₀ := ⟨a₀⟩
  have : Nonempty (B₀ × H) := ⟨e a₀⟩
  have hp : IsOpenEmbedding (Prod.map j (id : H → H)) := hj.prodMap IsOpenEmbedding.id
  let α := hι.toOpenPartialHomeomorph ι
  let β := hp.toOpenPartialHomeomorph (Prod.map j (id : H → H))
  have hα (a : E₀) : α.symm (ι a) = a := hι.toOpenPartialHomeomorph_left_inv ι
  have hs (a : E₀) : ι a ∈ (α.symm.trans (e.trans β)).source ↔ a ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · rintro ⟨-, h⟩
      rw [mem_preimage, hα, OpenPartialHomeomorph.trans_source] at h
      exact h.1
    · intro h
      refine ⟨?_, ?_⟩
      · rw [OpenPartialHomeomorph.symm_source]
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact mem_range_self a
      · rw [mem_preimage, hα, OpenPartialHomeomorph.trans_source]
        refine ⟨h, ?_⟩
        change e a ∈ β.source
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
        exact mem_univ _
  refine ⟨α.symm.trans (e.trans β), (hs a₀).mpr ha, fun z hz => ?_⟩
  have hr : z ∈ range ι := by
    rw [OpenPartialHomeomorph.trans_source] at hz
    have h := hz.1
    rw [OpenPartialHomeomorph.symm_source] at h
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  obtain ⟨a, rfl⟩ := hr
  refine ⟨a, (hs a).mp hz, rfl, ?_⟩
  change β (e (α.symm (ι a))) = _
  rw [hα]
  rfl

end Novikov
