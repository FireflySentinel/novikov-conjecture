module

public import Novikov.WallSurgery.Tori.Normal.DoubleGlueFrame

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)

variable {k n r m K : ℕ} {y : StructureRep k n}
  [ChartedSpace (Fin (k + n) → ℝ) (Double y)]
  [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)]

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem exists_local_inverse {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (Fin (k + n) → ℝ) Z] [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ Z]
    {f : Z → Double y}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ f) (a : Z)
    {φ : OpenPartialHomeomorph (Double y) (Fin (k + n) → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y))
    (ha : f a ∈ φ.source) :
    ∃ (W : Set (Fin (k + n) → ℝ)) (χ : (Fin (k + n) → ℝ) → Z), IsOpen W ∧
      ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ χ W ∧
      (∀ z ∈ W, f (χ z) = φ.symm z) ∧
      ∀ᶠ a' in 𝓝 a, φ (f a') ∈ W ∧ f a' ∈ φ.source ∧ χ (φ (f a')) = a' := by
  set L := (hf a).localInverse with hL
  set W := φ.target ∩ φ.symm ⁻¹' L.source with hW
  have Wo : IsOpen W := φ.isOpen_inter_preimage_symm (hf a).localInverse_open_source
  have sm : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ φ.symm W :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left
  have inv : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (L ∘ φ.symm) W :=
    (hf a).contMDiffOn_localInverse.comp sm fun z hz => hz.2
  refine ⟨W, L ∘ φ.symm, Wo, inv, fun z hz => (hf a).localInverse_right_inv hz.2, ?_⟩
  have c : ContinuousAt f a := (hf a).contMDiffAt.continuousAt
  filter_upwards [c.preimage_mem_nhds (φ.open_source.mem_nhds ha),
    c.preimage_mem_nhds ((hf a).localInverse_open_source.mem_nhds (hf a).localInverse_mem_source),
    (hf a).localInverse_eventuallyEq_left] with a' h1 h2 h3
  have h4 : φ.symm (φ (f a')) = f a' := φ.left_inv h1
  refine ⟨⟨φ.map_source h1, ?_⟩, h1, ?_⟩
  · change φ.symm (φ (f a')) ∈ L.source
    rw [h4]
    exact h2
  · change L (φ.symm (φ (f a'))) = a'
    rw [h4]
    exact h3

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem mfderiv_local_inverse {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (Fin (k + n) → ℝ) Z] [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ Z]
    {f : Z → Double y}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ f)
    {φ : OpenPartialHomeomorph (Double y) (Fin (k + n) → ℝ)}
    {W : Set (Fin (k + n) → ℝ)} {χ : (Fin (k + n) → ℝ) → Z} (Wo : IsOpen W)
    (hχ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ χ W)
    (hfχ : ∀ z ∈ W, f (χ z) = φ.symm z) {z : Fin (k + n) → ℝ} (hz : z ∈ W)
    (v : Fin (k + n) → ℝ) :
    (show Fin (k + n) → ℝ from
      mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm z v) =
    mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) f (χ z)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v) := by
  have e : f ∘ χ =ᶠ[𝓝 z] φ.symm := by
    filter_upwards [Wo.mem_nhds hz] with z' h
    exact hfχ z' h
  have c := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + n) → ℝ)) z
    ((hf (χ z)).mdifferentiableAt (by simp))
    ((hχ.contMDiffAt (Wo.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [e.mfderiv_eq] at c
  exact DFunLike.congr_fun c v

end Novikov.WallSurgery.Tori
