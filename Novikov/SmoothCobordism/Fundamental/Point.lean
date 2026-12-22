module

public import Novikov.SmoothCobordism.HandleHomology
public import Novikov.SmoothCobordism.HandleSlide.Point

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_point_avoiding [Nonempty c.total] (f : c.MorseFunction) {ι : Type*} [Finite ι]
    (d : ι → ℕ) (hd : ∀ i, d i ≤ k + 1) (F : ∀ i, EuclideanSpace ℝ (Fin (d i)) → c.total)
    (U : ∀ i, Set (EuclideanSpace ℝ (Fin (d i)))) (hU : ∀ i, IsOpen (U i))
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d i))) (cobordismModel (k + 1)) ∞
      (F i) (U i)) :
    ∃ x₀ : c.total, f x₀ ∈ Ioo (0 : ℝ) 1 ∧ (cobordismModel (k + 1)).IsInteriorPoint x₀ ∧
      ∀ i, x₀ ∉ F i '' U i := by
  set I := cobordismModel (k + 1) with hI
  obtain ⟨y₀, hy₀⟩ := (HandleSlide.dense_value_mem_Ioo f).nonempty
  set ψ := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) y₀ with hψdef
  have hψ : ψ ∈ IsManifold.maximalAtlas I ∞ c.total := IsManifold.chart_mem_maximalAtlas y₀
  have hy₀s : y₀ ∈ ψ.source := mem_chart_source _ y₀
  set P : Set c.total := {x | f x ∈ Ioo (0 : ℝ) 1} with hP
  have hPo : IsOpen P := isOpen_Ioo.preimage f.contMDiff.continuous
  set T := I.symm ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' P) with hT
  have hTo : IsOpen T := (ψ.isOpen_inter_preimage_symm hPo).preimage I.continuous_symm
  set W := interior (range I) ∩ T with hW
  have hWo : IsOpen W := isOpen_interior.inter hTo
  have hWne : W.Nonempty := by
    have h₁ : I (ψ y₀) ∈ closure (interior (range I)) :=
      I.range_subset_closure_interior (mem_range_self _)
    have h₂ : I (ψ y₀) ∈ T := by
      rw [hT, mem_preimage, I.left_inv]
      refine ⟨ψ.map_source hy₀s, ?_⟩
      rw [mem_preimage, ψ.left_inv hy₀s]
      exact hy₀
    obtain ⟨w, hw₁, hw₂⟩ := mem_closure_iff.1 h₁ T hTo h₂
    exact ⟨w, hw₂, hw₁⟩
  have hbad : ∀ i, dimH (ψ.extend I '' (F i '' (U i ∩ F i ⁻¹' ψ.source))) ≤ (k + 1 : ℕ) := by
    intro i
    rw [image_image]
    have hUo : IsOpen (U i ∩ F i ⁻¹' ψ.source) :=
      (hF i).continuousOn.isOpen_inter_preimage (hU i) ψ.open_source
    refine (HandleSlide.dimH_image_le_of_contMDiffOn hUo ?_).trans (by exact_mod_cast hd i)
    exact (ψ.contMDiffOn_extend hψ).comp ((hF i).mono inter_subset_left) fun _ h => h.2
  have hdim : dimH (⋃ i, ψ.extend I '' (F i '' (U i ∩ F i ⁻¹' ψ.source))) < (k + 2 : ℕ) := by
    refine lt_of_le_of_lt (b := ((k + 1 : ℕ) : ENNReal)) ?_ (by exact_mod_cast Nat.lt_succ_self _)
    rw [dimH_iUnion]
    exact iSup_le hbad
  have hnot : ¬ W ⊆ ⋃ i, ψ.extend I '' (F i '' (U i ∩ F i ⁻¹' ψ.source)) := by
    intro h
    have h₁ : dimH W = (k + 2 : ℕ) := by
      rw [Real.dimH_of_nonempty_interior (by rwa [hWo.interior_eq]), Module.finrank_prod,
        Module.finrank_fin_fun, finrank_euclideanSpace_fin]
    exact (h₁.symm.le.trans (dimH_mono h)).not_gt hdim
  obtain ⟨w, hwW, hwB⟩ := not_subset.1 hnot
  have hwt : w ∈ (ψ.extend I).target := by
    rw [ψ.extend_target]
    exact ⟨hwW.2.1, interior_subset hwW.1⟩
  have hxs : (ψ.extend I).symm w ∈ ψ.source := by
    have h := (ψ.extend I).map_target hwt
    rwa [ψ.extend_source] at h
  have hxe : ψ.extend I ((ψ.extend I).symm w) = w := (ψ.extend I).right_inv hwt
  refine ⟨(ψ.extend I).symm w, hwW.2.2, ?_, fun i ⟨z, hz, h⟩ =>
    hwB (mem_iUnion.2 ⟨i, _, ⟨z, ⟨hz, ?_⟩, h⟩, hxe⟩)⟩
  · refine (MorseExistence.isInteriorPoint_iff_of_maximalAtlas hψ hxs).2 ?_
    rw [hxe]
    exact hwW.1
  · rw [mem_preimage, h]
    exact hxs

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction
