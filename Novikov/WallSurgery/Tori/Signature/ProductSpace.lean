module

public import Novikov.WallSurgery.Tori.Signature.ProductSmooth
public import Novikov.WallSurgery.Tori.Signature.ProductSmoothInv
public import Novikov.WallSurgery.Tori.Signature.ProductOrientation

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem isSmoothChart_torusManifold {r : ℕ} (t : Torus r) :
    IsSmoothChart (torusManifold r) (torusBaseChart (torusBase t)) := by
  change torusBaseChart (torusBase t) ∈
    @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) _ (torusChartedSpace r)
  have : IsManifold 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) := isSmoothAtlas_torusManifold r
  exact IsManifold.subset_maximalAtlas (mem_range_self t)

theorem exists_torusProductSpace {d₁ r d : ℕ} (h : d₁ + r = d) (hd₁ : 0 < d₁)
    (N : ClosedOrientedManifold.{0} d₁) (hN : IsSmoothAtlas N) :
    ∃ (P : ClosedOrientedManifold.{0} d) (Φ : P.space ≃ₜ N.space × Torus r),
      IsSmoothAtlas P ∧
      ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓘(ℝ, Fin d₁ → ℝ).prod 𝓘(ℝ, Fin r → ℝ)) ∞ Φ ∧
      ContMDiff (𝓘(ℝ, Fin d₁ → ℝ).prod 𝓘(ℝ, Fin r → ℝ)) 𝓘(ℝ, Fin d → ℝ) ∞ Φ.symm ∧
      ∀ a : OpenPartialHomeomorph N.space (Fin d₁ → ℝ), IsSmoothChart N a → ∀ t : Torus r,
        IsSmoothChart P (Φ.transOpenPartialHomeomorph
          (productAtlasChart h a (torusBaseChart (torusBase t)))) := by
  have hm : IsManifold 𝓘(ℝ, Fin d₁ → ℝ) ∞ N.space := hN
  have trans (a b : OpenPartialHomeomorph N.space (Fin d₁ → ℝ)) (ha : IsSmoothChart N a)
      (hb : IsSmoothChart N b) : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source :=
    contDiffOn_chartTransition ha hb
  obtain ⟨c, hc, hs, pos'⟩ : ∃ (c : N.space → OpenPartialHomeomorph N.space (Fin d₁ → ℝ))
      (hc : ∀ x, x ∈ (c x).source), (∀ x, IsSmoothChart N (c x)) ∧
        @PositivelyOriented d₁ N.space _ (familyCharts c hc) := by
    obtain ⟨cs, hcs, hpos⟩ := exists_positive_smooth_atlas hd₁ N hN
    refine ⟨fun x => @chartAt (Fin d₁ → ℝ) _ N.space _ cs x, fun x => cs.mem_chart_source x,
      fun x => hcs _ (cs.chart_mem_atlas x), ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hpos _ (cs.chart_mem_atlas x) _ (cs.chart_mem_atlas y)
  let N' : ClosedOrientedManifold.{0} d₁ :=
    { space := N.space
      hausdorff := N.hausdorff
      compact := N.compact
      secondCountable := N.secondCountable
      charts := familyCharts c hc
      fundamentalClass := N.fundamentalClass
      localOrientation := N.localOrientation }
  have hN' : IsSmoothAtlas N' := isManifold_familyCharts c hc hs
  have smoothN' (a : OpenPartialHomeomorph N.space (Fin d₁ → ℝ)) (ha : IsSmoothChart N a) :
      IsSmoothChart N' a :=
    (isSmoothChart_iff_contDiffOn N' a).mpr fun b hb => by
      obtain ⟨x, rfl⟩ := hb
      exact ⟨trans (c x) a (hs x) ha, trans a (c x) ha (hs x)⟩
  let T := torusManifold r
  have hT : IsSmoothAtlas T := isSmoothAtlas_torusManifold r
  have positive : @PositivelyOriented d (N.space × Torus r) _ (torusProductCharts h c hc) := by
    have h₁ : @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d₁ → ℝ) ∞ N.space _ (familyCharts c hc) :=
      isManifold_familyCharts c hc hs
    have h₂ : IsManifold 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) := hT
    exact @productChartedSpace_positive d₁ r d h N.space (Torus r) _ _ (familyCharts c hc) _ h₁ h₂
      pos' (torus_positivelyOriented r)
  have fundamental : ∃ z : integralHomology (topologicalProduct N'.space T.space) d,
      ∀ x : topologicalProduct N'.space T.space,
        ∃ f : localIntegralHomology (topologicalProduct N'.space T.space) x d ≃ₗ[ℤ] ℤ,
          f (localIntegralHomologyMap (topologicalProduct N'.space T.space) x d z) = 1 := by
    let : ChartedSpace (Fin d → ℝ) (topologicalProduct N'.space T.space) :=
      torusProductCharts h c hc
    have := N.hausdorff
    have := N.compact
    have : T2Space (topologicalProduct N'.space T.space) :=
      inferInstanceAs (T2Space (N.space × Torus r))
    have : CompactSpace (topologicalProduct N'.space T.space) :=
      inferInstanceAs (CompactSpace (N.space × Torus r))
    exact exists_orientedIntegralFundamentalClass d (topologicalProduct N'.space T.space) positive
  obtain ⟨z, hz⟩ := fundamental
  let P := productOrientedManifold h N' T z hz
  let Φ : P.space ≃ₜ N.space × Torus r := Homeomorph.refl _
  have hP : IsSmoothAtlas P := isManifold_torusProductCharts h c hc hs
  have c₃ : ContMDiff (𝓘(ℝ, Fin d₁ → ℝ).prod 𝓘(ℝ, Fin r → ℝ)) 𝓘(ℝ, Fin d → ℝ) ∞
      (fun x : N.space × Torus r => (Φ.symm x : P.space)) :=
    contMDiff_torusProduct_id h c hc hs
  refine ⟨P, Φ, hP, ?_, ?_, fun a ha t => ?_⟩
  · exact contMDiff_torusProduct_split h c hc hs
  · exact c₃
  have : IsManifold 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) := hT
  have e : Φ.transOpenPartialHomeomorph (productAtlasChart h a (torusBaseChart (torusBase t))) =
      productAtlasChart h a (torusBaseChart (torusBase t)) :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) rfl
  rw [e]
  exact isSmoothChart_product (M := N') (N := T) h z hz (smoothN' a ha)
    (isSmoothChart_torusManifold t)

end Novikov.WallSurgery.Tori
