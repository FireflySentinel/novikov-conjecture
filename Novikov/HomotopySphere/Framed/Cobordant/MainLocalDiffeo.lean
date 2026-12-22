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

theorem htubeld {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : (∞ : WithTop ℕ∞) ≠ 0),
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    ∀ (b' : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (ρ : ℝ),
    ∀ (_ : ∀ p : M₁.space × (Fin (n + 2) → ℝ), E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2) ∈ Framed.cubeInterior (n + (n + 2))),
    ∀ (_ : ∀ x v, ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, x ∈ φ.source → φ.source ∈ 𝓝 x →
      Function.Injective (fderiv ℝ (fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) => E.j₁ (φ.symm q.1) + b' (φ.symm q.1) (Framed.cubeBox (n + 2) 0 ρ q.2)) (φ x, v))),
    let Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2));
    let cc := ((isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2))));
    let tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p => cc.symm (Ψ p));
    ∀ (_ : IsOpenEmbedding tube),
    ∀ (_ : ∀ y ∈ Framed.cubeInterior (n + (n + 2)), ContDiffAt ℝ ∞ cc.symm y),
    ∀ (_ : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube),
    ∀ (_ : ∀ x : M₁.space, chartAt (Fin n → ℝ) x ∈
      IsManifold.maximalAtlas (closedModel n) ∞ M₁.space),
    ∀ (_ : ∀ (x : M₁.space) (v : Fin (n + 2) → ℝ),
      ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, x ∈ φ.source →
      ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) => Ψ (φ.symm q.1, q.2))
        (φ x, v)),
    ∀ (_ : ∀ (y : Fin (n + (n + 2)) → ℝ), y ∈ Framed.cubeInterior (n + (n + 2)) →
      Function.Injective (fderiv ℝ cc.symm y)),
    IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf _ _ _ E _ _ hΨc hΨd Ψ cc _ htubee hccs htubes hmax hΨchart hcubeR
  set T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := ambientEquiv (n + (n + 2))
  set f : c.total → (AmbientSpace (n + (n + 2))) := fun w => T (E.embed w)
  refine Framed.isLocalDiffeomorph_of_isOpenEmbedding rfl htubee htubes fun x v => ?_
  refine ⟨chartAt (Fin n → ℝ) x, hmax x, mem_chart_source _ x, ?_⟩
  set φ := chartAt (Fin n → ℝ) x with hφ
  have hx : x ∈ φ.source := mem_chart_source _ x
  have h1 := (hΨchart x v φ (hmax x) hx).differentiableAt h1inf
  have hΨx : Ψ (φ.symm (φ x), v) = Ψ (x, v) := by rw [φ.left_inv hx]
  have h2 : DifferentiableAt ℝ cc.symm (Ψ (φ.symm (φ x), v)) := by
    rw [hΨx]
    exact (hccs _ (hΨc (x, v))).differentiableAt h1inf
  have h3 := h2.hasFDerivAt.comp (f := fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) =>
    Ψ (φ.symm q.1, q.2)) (φ x, v) h1.hasFDerivAt
  change Function.Injective (fderiv ℝ (cc.symm ∘ fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) =>
    Ψ (φ.symm q.1, q.2)) (φ x, v))
  rw [h3.fderiv]
  refine (hcubeR _ ?_).comp (hΨd x v φ (hmax x) hx (φ.open_source.mem_nhds hx))
  rw [hΨx]
  exact hΨc (x, v)

theorem hΔ₀shear {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (_ : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (_ : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ j₀),
    ∀ (_ : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x v = 0 → v = 0),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    let H₀ : M₀.space → (AmbientSpace (n + (n + 2))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) := (fun x =>
    (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))).comp
      ((fderiv ℝ F.datum.map (j₀ x)).comp yV));
    let Dv : M₀.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    fderiv ℝ (fun v => F.cubeTube (x, v)) 0);
    ∀ (_ : ∀ x a, fderiv ℝ F.datum.map (j₀ x) (Dv x a) = a),
    ∀ (_ : ∀ x v, fderiv ℝ F.datum.map (j₀ x)
      (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x v) = 0),
    let Had : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun x =>
    ContinuousLinearMap.adjoint (H₀ x));
    let A₀ : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun x =>
    (Had x).comp (Ring.inverse (Framed.gram (Had x))));
    let b₀ : M₀.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((A₀ x).comp (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    let S := (appendCoordinates n (n + 2));
    ∀ (_ : ∀ y a, fderiv ℝ F.datum.map (j₀ y) (b₀ y a) = a),
    ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀.space, ∀ y ∈ φ.source,
      Framed.splitDet S (Framed.chartDeriv j₀ φ y) (b₀ y) =
        Framed.splitDet S (Framed.chartDeriv j₀ φ y) (Dv y) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro j₀ hj₀ hj₀d _ _ _ _ Dv hDmapDv hDmapj _ _ b₀ _ hb₀A φ hφ y hy
  set C := Framed.chartDeriv j₀ φ y with hC
  set L := fderiv ℝ F.datum.map (j₀ y) with hL
  have hCinj : Function.Injective C := Framed.injective_chartDeriv hj₀ hj₀d hφ hy
  have hLC : ∀ a, L (C a) = 0 := by
    intro a
    obtain ⟨v, rfl⟩ := Framed.surjective_mfderiv_chart hφ hy a
    rw [hC, Framed.chartDeriv_comp_mfderiv hj₀ hφ hy]
    exact hDmapj y v
  have hLsurj : Surjective L.toLinearMap := fun a => ⟨Dv y a, hDmapDv y a⟩
  have hker : LinearMap.range C.toLinearMap = LinearMap.ker L.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact hLC a
    · have h := L.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hLsurj, finrank_top, finrank_fin_fun, finrank_fin_fun] at h
      rw [LinearMap.finrank_range_of_inj (show Function.Injective C.toLinearMap from hCinj),
        finrank_fin_fun]
      omega
  obtain ⟨Λ, hΛ⟩ := C.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hCinj)
  set A : (Fin (n + 2) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    Λ.toContinuousLinearMap.comp (b₀ y - Dv y) with hA
  have h : b₀ y = Dv y + C.comp A := by
    refine ContinuousLinearMap.ext fun a => ?_
    have hm : b₀ y a - Dv y a ∈ LinearMap.ker L.toLinearMap := by
      change L (b₀ y a - Dv y a) = 0
      rw [map_sub, hb₀A, hDmapDv, sub_self]
    rw [← hker] at hm
    obtain ⟨w, hw⟩ := hm
    have hΛw : Λ (C w) = w := LinearMap.congr_fun hΛ w
    change b₀ y a = Dv y a + C (Λ (b₀ y a - Dv y a))
    rw [← hw]
    change b₀ y a = Dv y a + C (Λ (C w))
    rw [hΛw]
    change b₀ y a = Dv y a + C.toLinearMap w
    rw [hw, add_sub_cancel]
  rw [h, Framed.splitDet_shear]

end CobordantStep

end Novikov.HomotopySphere
