module

public import Novikov.HomotopySphere.Framed.Cobordant.MainBase

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u


open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

namespace CobordantStep

set_option maxHeartbeats 40000000

theorem hs₁lc {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    let b₁ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((B (i₁ x)).comp
      (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    ∀ (_ : Continuous b₁),
    let S := (appendCoordinates n (n + 2));
    ∀ (_ : ∀ x : M₁.space, chartAt (Fin n → ℝ) x ∈
      IsManifold.maximalAtlas (closedModel n) ∞ M₁.space),
    let e₁ : M₁.space ≃ₜ range E.j₁ := ((E.contMDiff_j₁.continuous.isClosedEmbedding E.injective_j₁).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range E.j₁) := e₁.compactSpace;
    let N₁ := (transported M₁ e₁);
    let s₁ : M₁.space → ℤ := (fun x =>
    chartSign N₁ (transportChart M₁ e₁ (chartAt (Fin n → ℝ) x)) (e₁ x)
        (mem_transportChart_source M₁ e₁ (mem_chart_source _ x)) *
      (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ (chartAt (Fin n → ℝ) x) x)
        (b₁ x)) : ℤ));
    ∀ (_ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ (x : M₁.space)
      (hx : x ∈ φ.source), s₁ x =
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ x) (mem_transportChart_source M₁ e₁ hx) *
          (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x)) : ℤ)),
    ∀ (_ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ x ∈ φ.source,
      Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x) ≠ 0),
    IsLocallyConstant s₁ := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ E _ _ _ _ b₁ hb₁c S hmax e₁ N₁ _ hs₁φ hΔ₁
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => ?_
  set φ := chartAt (Fin n → ℝ) x₀ with hφ
  have hx₀ : x₀ ∈ φ.source := mem_chart_source _ x₀
  set φ' := transportChart M₁ e₁ φ with hφ'
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ hx : x ∈ φ.source,
      chartSign N₁ φ' (e₁ x) (mem_transportChart_source M₁ e₁ hx) =
        chartSign N₁ φ' (e₁ x₀) (mem_transportChart_source M₁ e₁ hx₀) := by
    have h2 := (IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_chartSign N₁ φ')
      ⟨e₁ x₀, mem_transportChart_source M₁ e₁ hx₀⟩
    have hopen : IsOpen φ'.source := φ'.open_source
    have h3 : ∀ᶠ z in 𝓝 (e₁ x₀), ∀ hz : z ∈ φ'.source,
        chartSign N₁ φ' z hz =
          chartSign N₁ φ' (e₁ x₀) (mem_transportChart_source M₁ e₁ hx₀) := by
      rw [← (hopen.isOpenEmbedding_subtypeVal).map_nhds_eq ⟨e₁ x₀,
        mem_transportChart_source M₁ e₁ hx₀⟩, Filter.eventually_map]
      filter_upwards [h2] with z hz _
      exact hz
    filter_upwards [e₁.continuous.continuousAt.eventually h3] with x hx hxs
    exact hx _
  have h5 : ∀ᶠ x in 𝓝 x₀, (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x)
      (b₁ x)) : ℤ) = SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x₀) (b₁ x₀)) := by
    have hc : ContinuousOn (fun x => Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x))
        φ.source :=
      Framed.continuousOn_splitDet (Framed.continuousOn_chartDeriv E.contMDiff_j₁ (hmax x₀))
        hb₁c.continuousOn
    have hca := hc.continuousAt (φ.open_source.mem_nhds hx₀)
    rcases lt_or_gt_of_ne (hΔ₁ φ (hmax x₀) x₀ hx₀) with h | h
    · filter_upwards [hca.eventually_lt_const h] with x hx
      rw [sign_neg hx, sign_neg h]
    · filter_upwards [hca.eventually_const_lt h] with x hx
      rw [sign_pos hx, sign_pos h]
  filter_upwards [h1, h5, φ.open_source.mem_nhds hx₀] with x h1x h5x hx
  rw [hs₁φ φ (hmax x₀) x hx, hs₁φ φ (hmax x₀) x₀ hx₀]
  exact congrArg₂ (· * ·) (h1x hx) h5x

end CobordantStep

end Novikov.HomotopySphere
