module

public import Novikov.SmoothStructure.Product.Structure

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N M' N' : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace M']
  [TopologicalSpace N']

theorem exists_glue {ι : Type*} (W : ι → Opens M) (cov : ∀ x, ∃ i, x ∈ W i)
    (ρ : ∀ i, DiffStructure I (W i))
    (compat : ∀ i j,
      (ρ i).comap (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (ρ j).comap (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j))
          (Opens.isOpenEmbedding_of_le inf_le_right)) :
    ∃ σ : DiffStructure I M, ∀ i, σ.restrict (W i) = ρ i := by
  let S : Set (OpenPartialHomeomorph M H) :=
    {e | ∃ (i : ι) (_ : Nonempty (W i)) (c : OpenPartialHomeomorph (W i) H), c ∈ (ρ i).atlas ∧
      e = ((W i).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
        c}
  have key : ∀ e ∈ S, ∀ e' ∈ S, e.symm.trans e' ∈ contDiffGroupoid ∞ I := by
    rintro _ ⟨i, _, c, hc, rfl⟩ _ ⟨j, _, c', hc', rfl⟩
    set a := (W i).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : W i → M) with ha
    set b := (W j).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : W j → M) with hb
    refine (contDiffGroupoid ∞ I).locality fun y hy => ?_
    have asrc : a.source = univ := by simp [ha]
    have bsrc : b.source = univ := by simp [hb]
    have btgt : b.target = (W j : Set M) := by simp [hb]
    have bl : ∀ w : W j, b.symm w = w := fun w => b.left_inv (by rw [bsrc]; trivial)
    set s := c.target ∩ c.symm ⁻¹' (Subtype.val ⁻¹' (W j : Set M)) with hs
    have so : IsOpen s :=
      c.isOpen_inter_preimage_symm ((W j).isOpen.preimage continuous_subtype_val)
    have zj : ((c.symm y : W i) : M) ∈ W j := by
      have h1 : a (c.symm y) ∈ b.target := hy.2.1
      rwa [btgt] at h1
    refine ⟨s, so, ⟨hy.1.1, zj⟩, ?_⟩
    have o₁ : IsOpenEmbedding (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i)) :=
      Opens.isOpenEmbedding_of_le inf_le_left
    have o₂ : IsOpenEmbedding (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j)) :=
      Opens.isOpenEmbedding_of_le inf_le_right
    have : Nonempty (W i ⊓ W j : Opens M) := ⟨⟨_, (c.symm y).2, zj⟩⟩
    set k₁ := o₁.toOpenPartialHomeomorph
      (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i)) with hk₁
    set k₂ := o₂.toOpenPartialHomeomorph
      (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j)) with hk₂
    have m₁ := (ρ i).mem_atlas_comap o₁ hc
    have m₂ := (ρ j).mem_atlas_comap o₂ hc'
    have eq : (ρ i).comap _ o₁ = (ρ j).comap _ o₂ := compat i j
    rw [← eq] at m₂
    have h := ((ρ i).comap _ o₁).compatible _ m₁ _ m₂
    rw [← hk₁, ← hk₂] at h
    have k₁src : k₁.source = univ := by simp [hk₁]
    have k₂src : k₂.source = univ := by simp [hk₂]
    have k₁tgt : ∀ w : W i, w ∈ k₁.target ↔ (w : M) ∈ W j := by
      intro w
      rw [hk₁, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      constructor
      · rintro ⟨u, rfl⟩
        exact u.2.2
      · exact fun hw => ⟨⟨w, w.2, hw⟩, rfl⟩
    have k₁r : ∀ (w : W i) (hw : (w : M) ∈ W j), k₁.symm w = ⟨w, w.2, hw⟩ := by
      intro w hw
      exact k₁.left_inv (x := ⟨w, w.2, hw⟩) (by rw [k₁src]; trivial)
    refine (contDiffGroupoid ∞ I).mem_of_eqOnSource h ⟨?_, fun x hx => ?_⟩
    · ext x
      rw [OpenPartialHomeomorph.restr_source' _ _ so]
      change ((x ∈ c.target ∧ c.symm x ∈ a.source) ∧ (a (c.symm x) ∈ b.target ∧
          b.symm (a (c.symm x)) ∈ c'.source)) ∧ (x ∈ c.target ∧ (c.symm x : M) ∈ W j) ↔
        (x ∈ c.target ∧ c.symm x ∈ k₁.target) ∧
          (k₁.symm (c.symm x) ∈ k₂.source ∧ k₂ (k₁.symm (c.symm x)) ∈ c'.source)
      rw [asrc, btgt, k₂src, k₁tgt]
      constructor
      · rintro ⟨⟨-, -, h2⟩, hx, hj⟩
        change b.symm ((c.symm x : W i) : M) ∈ c'.source at h2
        rw [bl ⟨_, hj⟩] at h2
        rw [k₁r _ hj]
        exact ⟨⟨hx, hj⟩, mem_univ _, h2⟩
      · rintro ⟨⟨hx, hj⟩, -, h2⟩
        rw [k₁r _ hj] at h2
        refine ⟨⟨⟨hx, mem_univ _⟩, hj, ?_⟩, hx, hj⟩
        change b.symm ((c.symm x : W i) : M) ∈ c'.source
        rw [bl ⟨_, hj⟩]
        exact h2
    · have hj : (c.symm x : M) ∈ W j := by
        have := hx.2
        rw [interior_eq_iff_isOpen.2 so] at this
        exact this.2
      change c' (b.symm ((c.symm x : W i) : M)) = c' (k₂ (k₁.symm (c.symm x)))
      rw [bl ⟨_, hj⟩, k₁r _ hj]
      rfl
  have covS : ∀ x : M, ∃ e ∈ S, x ∈ e.source := by
    intro x
    obtain ⟨i, hx⟩ := cov x
    obtain ⟨c, hc, hxc⟩ := (ρ i).cover ⟨x, hx⟩
    have : Nonempty (W i) := ⟨⟨x, hx⟩⟩
    set a := (W i).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : W i → M) with ha
    refine ⟨a.symm.trans c, ⟨i, this, c, hc, rfl⟩, ?_, ?_⟩
    · simp [ha, hx]
    · have : a.symm x = ⟨x, hx⟩ := a.left_inv (x := ⟨x, hx⟩) (by simp [ha])
      change a.symm x ∈ c.source
      rwa [this]
  let _ : ChartedSpace H M :=
    { atlas := S
      chartAt := fun x => (covS x).choose
      mem_chart_source := fun x => (covS x).choose_spec.2
      chart_mem_atlas := fun x => (covS x).choose_spec.1 }
  have : HasGroupoid M (contDiffGroupoid ∞ I) := ⟨fun he he' => key _ he _ he'⟩
  have := IsManifold.mk' I ∞ M
  refine ⟨ofChartedSpace I M, fun i => ?_⟩
  cases isEmpty_or_nonempty (W i)
  · exact Subsingleton.elim _ _
  refine (eq_of_cover (ρ i).atlas (fun c hc => ?_) subset_rfl (ρ i).cover)
  rw [restrict, mem_atlas_comap_iff]
  exact IsManifold.subset_maximalAtlas (I := I) (n := ∞) ⟨i, inferInstance, c, hc, rfl⟩

theorem eq_of_restrict_cover {σ τ : DiffStructure I M} {ι : Type*} (W : ι → Opens M)
    (cov : ∀ x, ∃ i, x ∈ W i) (h : ∀ i, σ.restrict (W i) = τ.restrict (W i)) : σ = τ := by
  refine eq_of_cover {c | c ∈ σ.atlas ∧ c ∈ τ.atlas} (fun c hc => hc.1) (fun c hc => hc.2)
    fun x => ?_
  obtain ⟨i, hx⟩ := cov x
  have hv : IsOpenEmbedding (Subtype.val : W i → M) := (W i).isOpen.isOpenEmbedding_subtypeVal
  have : Nonempty (W i) := ⟨⟨x, hx⟩⟩
  obtain ⟨c, hc, hxc⟩ := (σ.restrict (W i)).cover ⟨x, hx⟩
  have m1 := (mem_atlas_comap_iff σ hv c).1 hc
  have hc' : c ∈ (τ.restrict (W i)).atlas := h i ▸ hc
  have m2 := (mem_atlas_comap_iff τ hv c).1 hc'
  refine ⟨_, ⟨m1, m2⟩, ?_, ?_⟩
  · simp [hx]
  · have e : (hv.toOpenPartialHomeomorph Subtype.val).symm x = ⟨x, hx⟩ :=
      (hv.toOpenPartialHomeomorph Subtype.val).left_inv (x := ⟨x, hx⟩) (by simp)
    change (hv.toOpenPartialHomeomorph Subtype.val).symm x ∈ c.source
    rwa [e]

end Novikov.DiffStructure
