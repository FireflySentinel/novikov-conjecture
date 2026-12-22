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

theorem hnormal {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    ∀ (_ : ∀ a b : (Fin (n + (n + 2)) → ℝ) × ℝ, ⟪T a, T b⟫ =
      ⟪(EuclideanSpace.equiv (Fin (n + (n + 2))) ℝ).symm a.1,
        (EuclideanSpace.equiv (Fin (n + (n + 2))) ℝ).symm b.1⟫ + a.2 * b.2),
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let tV : (AmbientSpace (n + (n + 2))) →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ (Fin (n + (n + 2)) → ℝ) ℝ).comp
      (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    ∀ (_ : ∀ u : (AmbientSpace (n + (n + 2))), T (yV u, tV u) = u),
    ∀ (_ : ∀ a, yV (T a) = a.1),
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
      (w : c.total) (j : X → Fin (n + (n + 2)) → ℝ) (x : X),
      (∀ u : (AmbientSpace (n + (n + 2))), u ∈ LinearMap.range (D w).toLinearMap ↔
        yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x)) →
      ∀ a ∈ (LinearMap.range (D w).toLinearMap)ᗮ, tV a = 0 := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ _ T hinner _ tV hTyt hyT _ D X _ _ w j x h a ha
  have h1 : T (0, 1) ∈ LinearMap.range (D w).toLinearMap := by
    rw [h, hyT]
    exact ⟨0, map_zero _⟩
  have h2 := ha _ h1
  rw [← hTyt a, hinner] at h2
  have h3 : (EuclideanSpace.equiv (Fin (n + (n + 2))) ℝ).symm (0 : Fin (n + (n + 2)) → ℝ) = 0 :=
    map_zero _
  change ⟪(EuclideanSpace.equiv (Fin (n + (n + 2))) ℝ).symm (0 : Fin (n + (n + 2)) → ℝ), _⟫ +
    1 * tV a = 0 at h2
  rwa [h3, inner_zero_left, zero_add, one_mul] at h2

theorem htransport {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    let S := (appendCoordinates n (n + 2));
    let e₁ : M₁.space ≃ₜ range E.j₁ := ((E.contMDiff_j₁.continuous.isClosedEmbedding E.injective_j₁).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range E.j₁) := e₁.compactSpace;
    let N₁ := (transported M₁ e₁);
    ∀ (φ ψ : OpenPartialHomeomorph M₁.space (Fin n → ℝ)),
      φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space →
      ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space →
      ∀ (x : M₁.space) (hx : x ∈ φ.source) (hx' : x ∈ ψ.source),
        chartSign N₁ (transportChart M₁ e₁ ψ) (e₁ x) (mem_transportChart_source M₁ e₁ hx') *
          (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ ψ x) (b₁ x)) : ℤ) =
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ x) (mem_transportChart_source M₁ e₁ hx) *
          (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x)) : ℤ) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ E _ _ _ _ _ _ e₁ N₁
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  intro φ ψ hφ hψ x hx hx'
  have ht := det_chartTransition_ne_zero hφ hψ hx hx'
  have hfun : ((transportChart M₁ e₁ φ).symm.trans (transportChart M₁ e₁ ψ) :
      (Fin n → ℝ) → (Fin n → ℝ)) = φ.symm.trans ψ := by
    funext w
    change ψ (e₁.symm (e₁ (φ.symm w))) = ψ (φ.symm w)
    rw [e₁.symm_apply_apply]
  have hpt : transportChart M₁ e₁ φ (e₁ x) = φ x := by
    change φ (e₁.symm (e₁ x)) = φ x
    rw [e₁.symm_apply_apply]
  have hdet : fderiv ℝ ((transportChart M₁ e₁ φ).symm.trans (transportChart M₁ e₁ ψ))
      (transportChart M₁ e₁ φ (e₁ x)) = fderiv ℝ (φ.symm.trans ψ) (φ x) := by
    rw [hfun, hpt]
  have hsgn := chartSign_of_fderiv_transition N₁ (transportChart M₁ e₁ φ)
    (transportChart M₁ e₁ ψ) (e₁ x) (mem_transportChart_source M₁ e₁ hx)
    (mem_transportChart_source M₁ e₁ hx') _ hdet ht
  refine mul_sign_eq_of_det ?_ _ _ hsgn
  rw [Framed.chartDeriv_transition E.contMDiff_j₁ hφ hψ hx hx', Framed.splitDet_comp_left]

end CobordantStep

end Novikov.HomotopySphere
