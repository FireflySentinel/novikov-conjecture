module

public import Novikov.SmoothStructure.Smooth

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.Concordance

open DiffStructure

theorem contMDiffOn_vector_of_smoothOn {E H X F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace X] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : DiffStructure I X) (f : X → F) (s : Set X)
    (hs : IsOpen s) (h : σ.SmoothOn (ofChartedSpace 𝓘(ℝ, F) F) f s) :
    letI := σ.chartedSpace
    ContMDiffOn I 𝓘(ℝ, F) ∞ f s := by
  set τ := ofChartedSpace 𝓘(ℝ, F) F with hτ
  have k := (σ.smoothOn_iff τ f s hs).1 h
  have r : OpenPartialHomeomorph.refl F ∈ τ.atlas := by
    change _ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ F
    exact IsManifold.subset_maximalAtlas (by simp)
  let _ := σ.chartedSpace
  have := σ.isManifold
  intro x hx
  obtain ⟨e, he, xe⟩ := σ.cover x
  have me : e ∈ IsManifold.maximalAtlas I ∞ X := IsManifold.subset_maximalAtlas he
  have g := k.2 e he _ r
  set S := I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' (s ∩ f ⁻¹' (OpenPartialHomeomorph.refl F).source))
    ∩ range I with hS
  have a : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (f ∘ e.symm ∘ I.symm) S := g.contMDiffOn
  have b : ContMDiffOn I 𝓘(ℝ, E) ∞ (I ∘ e) (e.source ∩ s) := by
    exact (I.contMDiff (n := ∞)).comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas me).mono inter_subset_left)
  have m : MapsTo (I ∘ e) (e.source ∩ s) S := by
    intro y hy
    refine ⟨?_, mem_range_self _⟩
    change I.symm (I (e y)) ∈ e.target ∩ e.symm ⁻¹' (s ∩ f ⁻¹' univ)
    rw [I.left_inv]
    refine ⟨e.map_source hy.1, ?_, mem_univ _⟩
    rw [e.left_inv hy.1]
    exact hy.2
  have c : ContMDiffOn I 𝓘(ℝ, F) ∞ f (e.source ∩ s) := by
    refine (a.comp b m).congr fun y hy => ?_
    change f y = f (e.symm (I.symm (I (e y))))
    rw [I.left_inv, e.left_inv hy.1]
  exact (c.contMDiffAt ((e.open_source.inter hs).mem_nhds ⟨xe, hx⟩)).contMDiffWithinAt

theorem contMDiffOn_of_vector_smoothOn {E H X F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace X] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : DiffStructure I X) (f : F → X) (s : Set F)
    (hs : IsOpen s) (h : (ofChartedSpace 𝓘(ℝ, F) F).SmoothOn σ f s) :
    letI := σ.chartedSpace
    ContMDiffOn 𝓘(ℝ, F) I ∞ f s := by
  set τ := ofChartedSpace 𝓘(ℝ, F) F with hτ
  have k := (τ.smoothOn_iff σ f s hs).1 h
  have r : OpenPartialHomeomorph.refl F ∈ τ.atlas := by
    change _ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ F
    exact IsManifold.subset_maximalAtlas (by simp)
  let _ := σ.chartedSpace
  have := σ.isManifold
  intro x hx
  obtain ⟨e, he, xe⟩ := σ.cover (f x)
  have me : e ∈ IsManifold.maximalAtlas I ∞ X := IsManifold.subset_maximalAtlas he
  have g := k.2 _ r e he
  have o : IsOpen (s ∩ f ⁻¹' e.source) := k.1.isOpen_inter_preimage hs e.open_source
  have a : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (I ∘ e ∘ f) (s ∩ f ⁻¹' e.source) := by
    have c := g.contMDiffOn
    refine c.mono fun y hy => ?_
    exact ⟨⟨mem_univ _, hy.1, hy.2⟩, mem_range_self _⟩
  have m : ContMDiffOn 𝓘(ℝ, F) I ∞ f (s ∩ f ⁻¹' e.source) := by
    have b : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.symm ∘ I.symm) (I '' e.target) := by
      refine (contMDiffOn_symm_of_mem_maximalAtlas me).comp
        ((I.contMDiffOn_symm (n := ∞)).mono (image_subset_range _ _)) ?_
      rintro _ ⟨z, hz, rfl⟩
      change I.symm (I z) ∈ e.target
      rwa [I.left_inv]
    refine (b.comp a fun y hy => ⟨e (f y), e.map_source hy.2, rfl⟩).congr fun y hy => ?_
    change f y = e.symm (I.symm (I (e (f y))))
    rw [I.left_inv, e.left_inv hy.2]
  exact (m.contMDiffAt (o.mem_nhds ⟨hx, xe⟩)).contMDiffWithinAt

end Novikov.Concordance
