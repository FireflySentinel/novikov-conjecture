module

public import Novikov.SmoothCobordism.Basic

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

theorem exists_equiv_of_three_pieces {A B C Y Y' : Type*} {a : A → Y} {b : B → Y} {c : C → Y}
    {a' : A → Y'} {b' : B → Y'} {c' : C → Y'} (ha : Injective a) (hb : Injective b)
    (hc : Injective c) (ha' : Injective a') (hb' : Injective b') (hc' : Injective c')
    (hab : ∀ x y, a x = b y ↔ a' x = b' y) (hac : ∀ x z, a x = c z ↔ a' x = c' z)
    (hbc : ∀ y z, b y = c z ↔ b' y = c' z) (h : range a ∪ range b ∪ range c = univ)
    (h' : range a' ∪ range b' ∪ range c' = univ) :
    ∃ e : Y ≃ Y', (∀ x, e (a x) = a' x) ∧ (∀ y, e (b y) = b' y) ∧ ∀ z, e (c z) = c' z := by
  have key : ∀ y : Y, ∃ y' : Y', (∀ x, a x = y → a' x = y') ∧ (∀ x, b x = y → b' x = y') ∧
      ∀ x, c x = y → c' x = y' := by
    intro y
    have hy : y ∈ range a ∪ range b ∪ range c := h ▸ mem_univ y
    rcases hy with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · exact ⟨a' x, fun _ e => by rw [ha e], fun w e => ((hab x w).mp e.symm).symm,
        fun w e => ((hac x w).mp e.symm).symm⟩
    · exact ⟨b' x, fun w e => (hab w x).mp e, fun _ e => by rw [hb e],
        fun w e => ((hbc x w).mp e.symm).symm⟩
    · exact ⟨c' x, fun w e => (hac w x).mp e, fun w e => (hbc w x).mp e,
        fun _ e => by rw [hc e]⟩
  have key' : ∀ y' : Y', ∃ y : Y, (∀ x, a' x = y' → a x = y) ∧ (∀ x, b' x = y' → b x = y) ∧
      ∀ x, c' x = y' → c x = y := by
    intro y'
    have hy : y' ∈ range a' ∪ range b' ∪ range c' := h' ▸ mem_univ y'
    rcases hy with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · exact ⟨a x, fun _ e => by rw [ha' e], fun w e => ((hab x w).mpr e.symm).symm,
        fun w e => ((hac x w).mpr e.symm).symm⟩
    · exact ⟨b x, fun w e => (hab w x).mpr e, fun _ e => by rw [hb' e],
        fun w e => ((hbc x w).mpr e.symm).symm⟩
    · exact ⟨c x, fun w e => (hac w x).mpr e, fun w e => (hbc w x).mpr e,
        fun _ e => by rw [hc' e]⟩
  choose f hfa hfb hfc using key
  choose g hga hgb hgc using key'
  have fa : ∀ x, f (a x) = a' x := fun x => (hfa _ x rfl).symm
  have fb : ∀ x, f (b x) = b' x := fun x => (hfb _ x rfl).symm
  have fc : ∀ x, f (c x) = c' x := fun x => (hfc _ x rfl).symm
  have ga : ∀ x, g (a' x) = a x := fun x => (hga _ x rfl).symm
  have gb : ∀ x, g (b' x) = b x := fun x => (hgb _ x rfl).symm
  have gc : ∀ x, g (c' x) = c x := fun x => (hgc _ x rfl).symm
  refine ⟨⟨f, g, fun y => ?_, fun y' => ?_⟩, fa, fb, fc⟩
  · have hy : y ∈ range a ∪ range b ∪ range c := h ▸ mem_univ y
    rcases hy with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · rw [fa, ga]
    · rw [fb, gb]
    · rw [fc, gc]
  · have hy : y' ∈ range a' ∪ range b' ∪ range c' := h' ▸ mem_univ y'
    rcases hy with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · rw [ga, fa]
    · rw [gb, fb]
    · rw [gc, fc]

theorem contMDiffAt_of_comp_isLocalDiffeomorphAt {E H E' H' E'' H'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
    {f : M → N} {g : N → P} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x)
    (hg : ContMDiffAt I K ∞ (g ∘ f) x) : ContMDiffAt J K ∞ g (f x) := by
  have h₁ : ContMDiffAt J I ∞ hf.localInverse (f x) :=
    hf.contMDiffOn_localInverse.contMDiffAt
      (hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source)
  have h₂ : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  rw [← h₂] at hg
  refine (hg.comp (f x) h₁).congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse_eventuallyEq_right] with y hy
  change g y = g (f (hf.localInverse y))
  rw [show f (hf.localInverse y) = y from hy]

theorem Surgery.exists_diffeomorph {n q m : ℕ} {V V' V'' : CompactManifold.{u} (manifoldModel n)}
    {T : SurgeryTube V q m} (h : Surgery T V') (h' : Surgery T V'') :
    ∃ Φ : V' ≃ₘ⟮manifoldModel n, manifoldModel n⟯ V'',
      (∀ a, Φ (h.old a) = h'.old a) ∧ ∀ z, Φ (h.new z) = h'.new z := by
  have cover : ∀ {Z : CompactManifold.{u} (manifoldModel n)} (g : Surgery T Z),
      range g.old ∪ range g.new ∪ range (PEmpty.elim : PEmpty.{u + 1} → Z) = univ := by
    intro Z g
    rw [range_eq_empty (PEmpty.elim : PEmpty.{u + 1} → Z), union_empty]
    exact g.covers
  obtain ⟨e, ea, eb, -⟩ := exists_equiv_of_three_pieces (a := h.old) (a' := h'.old) (b := h.new)
    (b' := h'.new) (c := (PEmpty.elim : PEmpty.{u + 1} → V'))
    (c' := (PEmpty.elim : PEmpty.{u + 1} → V''))
    h.old_isSmoothOpenEmbedding.isOpenEmbedding.injective
    h.new_isSmoothOpenEmbedding.isOpenEmbedding.injective (fun x => x.elim)
    h'.old_isSmoothOpenEmbedding.isOpenEmbedding.injective
    h'.new_isSmoothOpenEmbedding.isOpenEmbedding.injective (fun x => x.elim)
    (fun a z => (h.old_eq_new a z.1 z.2).trans (h'.old_eq_new a z.1 z.2).symm)
    (fun _ z => z.elim) (fun _ z => z.elim) (cover h) (cover h')
  have smooth : ∀ {Z Z' : CompactManifold.{u} (manifoldModel n)} (g : Surgery T Z)
      (g' : Surgery T Z') (f : Z → Z'), (∀ a, f (g.old a) = g'.old a) →
      (∀ z, f (g.new z) = g'.new z) → ContMDiff (manifoldModel n) (manifoldModel n) ∞ f := by
    intro Z Z' g g' f fa fb y
    have hy : y ∈ range g.old ∪ range g.new := g.covers ▸ mem_univ y
    rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine contMDiffAt_of_comp_isLocalDiffeomorphAt
        (g.old_isSmoothOpenEmbedding.isLocalDiffeomorph x) ?_
      rw [show f ∘ g.old = g'.old from funext fa]
      exact g'.old_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff x
    · refine contMDiffAt_of_comp_isLocalDiffeomorphAt
        (g.new_isSmoothOpenEmbedding.isLocalDiffeomorph x) ?_
      rw [show f ∘ g.new = g'.new from funext fb]
      exact g'.new_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff x
  refine ⟨⟨e, smooth h h' e ea eb, smooth h' h e.symm (fun a => ?_) fun z => ?_⟩, ea, eb⟩
  · rw [← ea, e.symm_apply_apply]
  · rw [← eb, e.symm_apply_apply]

end Novikov.SmoothCobordism
