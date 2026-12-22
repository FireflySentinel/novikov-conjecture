module

public import Novikov.WallSurgery.Tori.Signature.ProductCharts

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open PontryaginDef

variable {d₁ r d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d₁ → ℝ) X]
  [IsManifold 𝓘(ℝ, Fin d₁ → ℝ) ∞ X]

theorem contMDiff_torusProduct_id (h : d₁ + r = d)
    (c : X → OpenPartialHomeomorph X (Fin d₁ → ℝ)) (hc : ∀ x, x ∈ (c x).source)
    (hs : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d₁ → ℝ) ∞ X) :
    @ContMDiff ℝ _ _ _ _ _ _ (𝓘(ℝ, Fin d₁ → ℝ).prod 𝓘(ℝ, Fin r → ℝ)) (X × Torus r) _ _ _ _ _ _ _
      𝓘(ℝ, Fin d → ℝ) (X × Torus r) _ (torusProductCharts h c hc) ∞ id := by
  let := torusProductCharts h c hc
  have hP : @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) ∞ (X × Torus r) _
      (torusProductCharts h c hc) := isManifold_torusProductCharts h c hc hs
  have hT : IsManifold 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) := isSmoothAtlas_torusManifold r
  intro x
  let c₀ := chartAt (Fin d₁ → ℝ) x.1
  let t := torusBaseChart (torusBase x.2)
  let a := c₀.prod t
  have ha : a ∈ @IsManifold.maximalAtlas ℝ _ _ _ _ _ _
      (𝓘(ℝ, Fin d₁ → ℝ).prod 𝓘(ℝ, Fin r → ℝ)) ∞ (X × Torus r) _ (prodChartedSpace _ _ _ _) :=
    IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.subset_maximalAtlas (mem_range_self _))
  have hx : x ∈ a.source := ⟨mem_chart_source _ _, mem_torusBaseChart_source _⟩
  let b := productAtlasChart h (c x.1) t
  have hb : b ∈ @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) ∞ (X × Torus r) _
      (torusProductCharts h c hc) :=
    IsManifold.subset_maximalAtlas
      (mem_image2_of_mem (mem_range_self x.1) (mem_range_self x.2))
  have hx' : x ∈ b.source := ⟨hc x.1, mem_torusBaseChart_source x.2⟩
  refine (contMDiffAt_iff_of_mem_maximalAtlas ha hb hx hx').mpr ⟨continuous_id.continuousAt, ?_⟩
  have mem : c₀ x.1 ∈ (c₀.symm.trans (c x.1)).source := by
    refine ⟨c₀.map_source (mem_chart_source _ _), ?_⟩
    change c₀.symm (c₀ x.1) ∈ (c x.1).source
    rw [c₀.left_inv (mem_chart_source (Fin d₁ → ℝ) x.1)]
    exact hc x.1
  have key : ContDiffAt ℝ ∞ (fun u : (Fin d₁ → ℝ) × (Fin r → ℝ) =>
      productModelEquiv h ((c₀.symm.trans (c x.1)) u.1, t (t.symm u.2))) (a x) := by
    refine (productModelEquiv h).contDiff.contDiffAt.comp _ (ContDiffAt.prodMk ?_ ?_)
    · have sm : ContDiffAt ℝ ∞ (c₀.symm.trans (c x.1)) (c₀ x.1) :=
        (contDiffOn_chartTransition (IsManifold.chart_mem_maximalAtlas _) (hs x.1)).contDiffAt
          ((c₀.symm.trans (c x.1)).open_source.mem_nhds mem)
      exact sm.fst'
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      have v : ∀ᶠ u in 𝓝 (a x), u.2 ∈ t.target :=
        continuousAt_snd.preimage_mem_nhds (t.open_target.mem_nhds (a.map_source hx).2)
      filter_upwards [v] with u hu
      exact t.right_inv hu
  exact key.contDiffWithinAt

end Novikov.WallSurgery.Tori
