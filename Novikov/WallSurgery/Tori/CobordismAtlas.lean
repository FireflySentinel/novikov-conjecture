module

public import Novikov.WallSurgery.Normal.Glue

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal

universe u w

theorem exists_isManifold_of_family {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type w} [TopologicalSpace X]
    {ι : Type*} {M : ι → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] (j : ∀ i, M i → X) (hj : ∀ i, IsOpenEmbedding (j i))
    (hcover : ∀ x, ∃ i, x ∈ range (j i))
    (h : ∀ i i' (x : M i) (y : M i'), j i x = j i' y → ∃ g : M i → M i',
      ContMDiffAt I I ∞ g x ∧ ∀ᶠ x' in 𝓝 x, j i' (g x') = j i x') :
    ∃ (_ : ChartedSpace H X) (_ : IsManifold I ∞ X), ∀ i, IsLocalDiffeomorph I I ∞ (j i) := by
  set A : Set (OpenPartialHomeomorph X H) :=
    {e | ∃ (i : ι) (_ : Nonempty (M i)) (c : OpenPartialHomeomorph (M i) H),
      c ∈ atlas H (M i) ∧ e = pushChart (hj i) c} with hA
  have mem : ∀ (i : ι) (x : M i), haveI : Nonempty (M i) := ⟨x⟩
      j i x ∈ (pushChart (hj i) (chartAt H x)).source := fun i x => by
    have : Nonempty (M i) := ⟨x⟩
    refine ⟨?_, ?_⟩
    · change j i x ∈ ((hj i).toOpenPartialHomeomorph (j i)).target
      rw [(hj i).toOpenPartialHomeomorph_target]
      exact mem_range_self _
    · change ((hj i).toOpenPartialHomeomorph (j i)).symm (j i x) ∈ (chartAt H x).source
      rw [(hj i).toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source H x
  have hex : ∀ x : X, ∃ e ∈ A, x ∈ e.source := fun x => by
    obtain ⟨i, y, rfl⟩ := hcover x
    exact ⟨_, ⟨i, ⟨y⟩, _, chart_mem_atlas H y, rfl⟩, mem i y⟩
  choose e he hxe using hex
  let cs : ChartedSpace H X :=
    { atlas := A
      chartAt := e
      mem_chart_source := hxe
      chart_mem_atlas := he }
  have trans : ∀ a ∈ A, ∀ b ∈ A,
      ContMDiffOn I I ∞ (a.symm.trans b) (a.symm.trans b).source := by
    rintro _ ⟨i, _, c, hc, rfl⟩ _ ⟨i', _, c', hc', rfl⟩
    exact contMDiffOn_pushChart_transition (hj i) (hj i') (fun x y => h i i' x y) hc hc'
  have : HasGroupoid X (contDiffGroupoid ∞ I) := ⟨fun {a b} ha hb =>
    mem_contDiffGroupoid_of_contMDiffOn _ (trans a ha b hb) (trans b hb a ha)⟩
  have hX : IsManifold I ∞ X := IsManifold.mk' I ∞ X
  exact ⟨cs, hX, fun i => isLocalDiffeomorph_of_pushChart (hj i) fun c hc =>
    ⟨i, inferInstance, c, hc, rfl⟩⟩

end Novikov.WallSurgery.Tori
