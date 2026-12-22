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

theorem contMDiff_torusProduct_fst (h : d₁ + r = d)
    (c : X → OpenPartialHomeomorph X (Fin d₁ → ℝ)) (hc : ∀ x, x ∈ (c x).source)
    (hs : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d₁ → ℝ) ∞ X) :
    @ContMDiff ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) (X × Torus r) _ (torusProductCharts h c hc) _ _ _ _ _
      𝓘(ℝ, Fin d₁ → ℝ) X _ _ ∞ Prod.fst := by
  let := torusProductCharts h c hc
  have hP : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (X × Torus r) := isManifold_torusProductCharts h c hc hs
  intro x
  let e := productAtlasChart h (c x.1) (torusBaseChart (torusBase x.2))
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ (X × Torus r) :=
    IsManifold.subset_maximalAtlas
      (mem_image2_of_mem (mem_range_self x.1) (mem_range_self x.2))
  have hx : x ∈ e.source := ⟨hc x.1, mem_torusBaseChart_source x.2⟩
  let e' := chartAt (Fin d₁ → ℝ) x.1
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d₁ → ℝ) ∞ X :=
    IsManifold.chart_mem_maximalAtlas _
  refine (contMDiffAt_iff_of_mem_maximalAtlas he he' hx (mem_chart_source _ _)).mpr
    ⟨continuous_fst.continuousAt, ?_⟩
  have mem : (c x.1) x.1 ∈ ((c x.1).symm.trans e').source := by
    refine ⟨(c x.1).map_source (hc x.1), ?_⟩
    change (c x.1).symm (c x.1 x.1) ∈ e'.source
    rw [(c x.1).left_inv (hc x.1)]
    exact mem_chart_source (Fin d₁ → ℝ) x.1
  have key : ContDiffAt ℝ ∞ (((c x.1).symm.trans e') ∘
      fun u => ((productModelEquiv h).symm u).1) (e x) := by
    refine ContDiffAt.comp _ ?_ (contDiff_fst.comp (productModelEquiv h).symm.contDiff).contDiffAt
    have v : ((productModelEquiv h).symm (e x)).1 = (c x.1) x.1 :=
      congrArg Prod.fst ((productModelEquiv h).symm_apply_apply _)
    change ContDiffAt ℝ ∞ _ ((productModelEquiv h).symm (e x)).1
    rw [v]
    exact (contDiffOn_chartTransition (hs x.1) he').contDiffAt
      (((c x.1).symm.trans e').open_source.mem_nhds mem)
  exact key.contDiffWithinAt

omit [IsManifold 𝓘(ℝ, Fin d₁ → ℝ) ∞ X] in
theorem contMDiff_torusProduct_snd (h : d₁ + r = d)
    (c : X → OpenPartialHomeomorph X (Fin d₁ → ℝ)) (hc : ∀ x, x ∈ (c x).source)
    (hs : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d₁ → ℝ) ∞ X) :
    @ContMDiff ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) (X × Torus r) _ (torusProductCharts h c hc) _ _ _ _ _
      𝓘(ℝ, Fin r → ℝ) (Torus r) _ _ ∞ Prod.snd := by
  let := torusProductCharts h c hc
  have hP : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (X × Torus r) := isManifold_torusProductCharts h c hc hs
  have hT : IsManifold 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) := isSmoothAtlas_torusManifold r
  intro x
  let e := productAtlasChart h (c x.1) (torusBaseChart (torusBase x.2))
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ (X × Torus r) :=
    IsManifold.subset_maximalAtlas
      (mem_image2_of_mem (mem_range_self x.1) (mem_range_self x.2))
  have hx : x ∈ e.source := ⟨hc x.1, mem_torusBaseChart_source x.2⟩
  let e' := torusBaseChart (torusBase x.2)
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) :=
    IsManifold.subset_maximalAtlas (mem_range_self _)
  refine (contMDiffAt_iff_of_mem_maximalAtlas he he' hx (mem_torusBaseChart_source _)).mpr
    ⟨continuous_snd.continuousAt, ?_⟩
  have key : ContDiffAt ℝ ∞ (fun u => ((productModelEquiv h).symm u).2) (e x) :=
    (contDiff_snd.comp (productModelEquiv h).symm.contDiff).contDiffAt
  refine key.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with u hu
    exact e'.right_inv hu.2
  · exact e'.right_inv (e.map_source hx).2

theorem contMDiff_torusProduct_split (h : d₁ + r = d)
    (c : X → OpenPartialHomeomorph X (Fin d₁ → ℝ)) (hc : ∀ x, x ∈ (c x).source)
    (hs : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d₁ → ℝ) ∞ X) :
    @ContMDiff ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) (X × Torus r) _ (torusProductCharts h c hc) _ _ _ _ _
      (𝓘(ℝ, Fin d₁ → ℝ).prod 𝓘(ℝ, Fin r → ℝ)) (X × Torus r) _ _ ∞ id := by
  let := torusProductCharts h c hc
  exact (contMDiff_torusProduct_fst h c hc hs).prodMk (contMDiff_torusProduct_snd h c hc hs)

end Novikov.WallSurgery.Tori
