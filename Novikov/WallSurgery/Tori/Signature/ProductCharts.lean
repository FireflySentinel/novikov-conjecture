module

public import Novikov.ProjectiveProductPontryagin
public import Novikov.SmoothPontryagin
public import Novikov.WallSurgery.Tori.Normal.TorusManifold

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open PontryaginDef

variable {d₁ r d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d₁ → ℝ) X]
  [IsManifold 𝓘(ℝ, Fin d₁ → ℝ) ∞ X]

@[reducible] def familyCharts {Z : Type} [TopologicalSpace Z]
    (c : Z → OpenPartialHomeomorph Z (Fin d₁ → ℝ)) (hc : ∀ x, x ∈ (c x).source) :
    ChartedSpace (Fin d₁ → ℝ) Z :=
  ⟨range c, c, hc, fun x => mem_range_self x⟩

@[reducible] def torusProductCharts {Z : Type} [TopologicalSpace Z] (h : d₁ + r = d)
    (c : Z → OpenPartialHomeomorph Z (Fin d₁ → ℝ)) (hc : ∀ x, x ∈ (c x).source) :
    ChartedSpace (Fin d → ℝ) (Z × Torus r) :=
  letI := familyCharts c hc
  productChartedSpace h (X := Z) (Y := Torus r)

omit [IsManifold 𝓘(ℝ, Fin d₁ → ℝ) ∞ X] in
theorem isManifold_familyCharts (c : X → OpenPartialHomeomorph X (Fin d₁ → ℝ))
    (hc : ∀ x, x ∈ (c x).source)
    (hs : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d₁ → ℝ) ∞ X) :
    @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d₁ → ℝ) ∞ X _ (familyCharts c hc) := by
  refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d₁ → ℝ) ∞ X _ (familyCharts c hc)
    fun a b ha hb => ?_
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
    range_id, inter_univ, Function.comp_id, Function.id_comp, OpenPartialHomeomorph.coe_trans] using
    contDiffOn_chartTransition (hs x) (hs y)

omit [IsManifold 𝓘(ℝ, Fin d₁ → ℝ) ∞ X] in
theorem isManifold_torusProductCharts (h : d₁ + r = d)
    (c : X → OpenPartialHomeomorph X (Fin d₁ → ℝ)) (hc : ∀ x, x ∈ (c x).source)
    (hs : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d₁ → ℝ) ∞ X) :
    @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) ∞ (X × Torus r) _ (torusProductCharts h c hc) := by
  have hm := isManifold_familyCharts c hc hs
  have hT : IsManifold 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) := isSmoothAtlas_torusManifold r
  exact @productChartedSpace_isManifold d₁ r d h X (Torus r) _ _ (familyCharts c hc) _ hm hT

end Novikov.WallSurgery.Tori
