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

theorem hcov {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let tV : (AmbientSpace (n + (n + 2))) →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ (Fin (n + (n + 2)) → ℝ) ℝ).comp
      (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    let P : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w => (LinearMap.range (D w).toLinearMap)ᗮ.starProjection);
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₀ (x, s)) = (j₀ x, s.1 0)),
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₁ (x, s)) = (E.j₁ x, 1 - s.1 0)),
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    ∀ (_ : ∀ x, j₀ x ∈ F.datum.dom),
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    let b₁ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((B (i₁ x)).comp
      (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    ∀ (b' : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (ρ : ℝ),
    let Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2));
    let cc := ((isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2))));
    let tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p => cc.symm (Ψ p));
    ∀ (htubee : IsOpenEmbedding tube),
    ∀ (htubeld : IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube),
    let δ' : ℝ := (E.δ / 2);
    ∀ (hpositive : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det),
    let G : FramedEmbedding M₁ (n + 2) := (⟨tube, ⟨htubee, htubeld⟩, hpositive⟩);
    ∀ (_ : ∀ x, E.j₁ x ∈ G.datum.dom),
    let L1 : M₁.space → (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun x =>
    fderiv ℝ G.datum.map (E.j₁ x));
    let cρ : ℝ := (2 * ρ * (1 / 4));
    let γ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun t x =>
    (L1 x).comp (b₁ x + t • (b' x - b₁ x)));
    let θ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun l x =>
    if l ≤ 1 / 2 then γ (2 * l) x
    else ((2 - 2 * l) * cρ⁻¹ + (2 * l - 1)) • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ));
    let lam : EuclideanHalfSpace 1 → ℝ := (fun s => max (min (s.1 0 / δ') 1) 0);
    let κc : c.total → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun w =>
    ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) + extend E.collar₁
      (fun q => θ (lam q.2) q.1 - ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 w);
    let LB : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + 2) → ℝ) := (fun w =>
    (ek : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (Fin (n + 2) → ℝ)).comp
      ((Framed.leftInverseMap (B w)).comp (P w)));
    let L : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + 2) → ℝ) := (fun w => (κc w).comp (LB w));
    ∀ (κ : ℝ),
    ∀ (_ : ∀ w, tV (f w) = (E.embed w).2),
    ∀ (_ : ∀ w, yV (f w) = (E.embed w).1),
    ∀ (τ₀ : ℝ),
    ∀ (_ : ∀ w, tV (f w) < τ₀ → ∃ x s, s.1 0 < E.δ / 4 ∧ E.collar₀ (x, s) = w ∧ ‖L w - L (i₀ x)‖ ≤ κ / 2),
    ∀ (τ₁ : ℝ),
    ∀ (_ : ∀ w, 1 - tV (f w) < τ₁ → ∃ x s, s.1 0 < E.δ / 4 ∧ E.collar₁ (x, s) = w ∧ ‖L w - L (i₁ x)‖ ≤ κ / 2),
    let τ : ℝ := (min (min τ₀ τ₁) (1 / 4) / 2);
    ∀ (_ : 0 < τ),
    ∀ (_ : τ + τ ≤ τ₀),
    ∀ (_ : τ + τ ≤ τ₁),
    let Kint : Set c.total := (
    {w | τ ≤ tV (f w) ∧ tV (f w) ≤ 1 - τ});
    ∀ (Oi : Kint → Set (AmbientSpace (n + (n + 2)))),
    ∀ (t : Finset Kint),
    ∀ (_ : Kint ⊆ ⋃ y ∈ t, f ⁻¹' Oi y),
    let O : Bool ⊕ t → Set (AmbientSpace (n + (n + 2))) := (fun i => match i with
    | Sum.inl false => {z | yV z ∈ F.datum.dom ∧ |tV z| < τ}
    | Sum.inl true => {z | yV z ∈ G.datum.dom ∧ |tV z - 1| < τ}
    | Sum.inr y => Oi y.1 ∩ {z | τ / 2 < tV z ∧ tV z < 1 - τ / 2});
    ∀ w, ∃ i, f w ∈ O i := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ E _ yV tV f _ _ hcoll₀ hcoll₁ _ hj₀dom _ _ _ _ _ _ _ _ _ _ _ G hj₁dom _ _ _ _ _ _ _ _
    _ htVf hyVf _ hτ₀c _ hτ₁c τ hτ hτ0 hτ1 Kint _ _ ht _ w
  rcases lt_or_ge (tV (f w)) τ with h0 | h0
  · obtain ⟨x, s, hs, hw, -⟩ := hτ₀c w (by linarith only [h0, hτ0, hτ])
    have hmem : yV (f w) ∈ F.datum.dom := by
      rw [hyVf, ← hw, hcoll₀ x s (hs.trans (by linarith only [E.δ_pos]))]
      exact hj₀dom x
    have habs : |tV (f w)| < τ := by
      rw [abs_of_nonneg (by
        rw [htVf]
        exact (E.snd_mem w).1)]
      exact h0
    exact ⟨Sum.inl false, hmem, habs⟩
  rcases lt_or_ge (1 - τ) (tV (f w)) with h1 | h1
  · obtain ⟨x, s, hs, hw, -⟩ := hτ₁c w (by linarith only [h1, hτ1, hτ])
    have h2 : tV (f w) ≤ 1 := by
      rw [htVf]
      exact (E.snd_mem w).2
    have hmem : yV (f w) ∈ G.datum.dom := by
      rw [hyVf, ← hw, hcoll₁ x s (hs.trans (by linarith only [E.δ_pos]))]
      exact hj₁dom x
    have habs : |tV (f w) - 1| < τ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)]
      linarith only [h1]
    exact ⟨Sum.inl true, hmem, habs⟩
  · have hwK : w ∈ Kint := ⟨h0, h1⟩
    obtain ⟨y, hy⟩ := mem_iUnion.1 (ht hwK)
    obtain ⟨hyt, hwy⟩ := mem_iUnion.1 hy
    exact ⟨Sum.inr ⟨y, hyt⟩, hwy, by linarith only [h0, hτ], by linarith only [h1, hτ]⟩

theorem hest {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let tV : (AmbientSpace (n + (n + 2))) →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ (Fin (n + (n + 2)) → ℝ) ℝ).comp
      (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    let P : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w => (LinearMap.range (D w).toLinearMap)ᗮ.starProjection);
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₀ (x, s)) = (j₀ x, s.1 0)),
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₁ (x, s)) = (E.j₁ x, 1 - s.1 0)),
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → ∀ u : (AmbientSpace (n + (n + 2))),
      u ∈ LinearMap.range (D (E.collar₀ (x, s))).toLinearMap ↔
        yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x)),
    ∀ (_ : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
      (w : c.total) (j : X → Fin (n + (n + 2)) → ℝ) (x : X),
      (∀ u : (AmbientSpace (n + (n + 2))), u ∈ LinearMap.range (D w).toLinearMap ↔
        yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x)) →
      ∀ a ∈ (LinearMap.range (D w).toLinearMap)ᗮ, tV a = 0),
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    let b₁ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((B (i₁ x)).comp
      (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    ∀ (b' : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (ρ : ℝ),
    let Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2));
    let cc := ((isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2))));
    let tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p => cc.symm (Ψ p));
    ∀ (htubee : IsOpenEmbedding tube),
    ∀ (htubeld : IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube),
    let δ' : ℝ := (E.δ / 2);
    ∀ (hpositive : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det),
    let G : FramedEmbedding M₁ (n + 2) := (⟨tube, ⟨htubee, htubeld⟩, hpositive⟩);
    let L1 : M₁.space → (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun x =>
    fderiv ℝ G.datum.map (E.j₁ x));
    let cρ : ℝ := (2 * ρ * (1 / 4));
    let γ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun t x =>
    (L1 x).comp (b₁ x + t • (b' x - b₁ x)));
    let θ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun l x =>
    if l ≤ 1 / 2 then γ (2 * l) x
    else ((2 - 2 * l) * cρ⁻¹ + (2 * l - 1)) • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ));
    let lam : EuclideanHalfSpace 1 → ℝ := (fun s => max (min (s.1 0 / δ') 1) 0);
    let κc : c.total → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun w =>
    ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) + extend E.collar₁
      (fun q => θ (lam q.2) q.1 - ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 w);
    let LB : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + 2) → ℝ) := (fun w =>
    (ek : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (Fin (n + 2) → ℝ)).comp
      ((Framed.leftInverseMap (B w)).comp (P w)));
    let L : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + 2) → ℝ) := (fun w => (κc w).comp (LB w));
    ∀ (_ : ∀ w u, P w u ∈ (LinearMap.range (D w).toLinearMap)ᗮ),
    ∀ (_ : ∀ x u, L (i₀ x) u = fderiv ℝ F.datum.map (j₀ x) (yV u)),
    ∀ (_ : ∀ x u, L (i₁ x) u = L1 x (yV u)),
    ∀ (κ : ℝ),
    ∀ (_ : ∀ w, yV (f w) = (E.embed w).1),
    ∀ (τ₀ : ℝ),
    ∀ (_ : ∀ w, tV (f w) < τ₀ → ∃ x s, s.1 0 < E.δ / 4 ∧ E.collar₀ (x, s) = w ∧ ‖L w - L (i₀ x)‖ ≤ κ / 2),
    ∀ (τ₁ : ℝ),
    ∀ (_ : ∀ w, 1 - tV (f w) < τ₁ → ∃ x s, s.1 0 < E.δ / 4 ∧ E.collar₁ (x, s) = w ∧ ‖L w - L (i₁ x)‖ ≤ κ / 2),
    ∀ (η₀ : ℝ),
    ∀ (_ : ∀ x (u : AmbientSpace (n + (n + 2))), ‖u‖ < η₀ →
      ‖F.datum.map (j₀ x + yV u) - fderiv ℝ F.datum.map (j₀ x) (yV u)‖ ≤ κ / 2 * ‖u‖),
    ∀ (η₁ : ℝ),
    ∀ (_ : ∀ x (u : AmbientSpace (n + (n + 2))), ‖u‖ < η₁ →
      ‖G.datum.map (E.j₁ x + yV u) - fderiv ℝ G.datum.map (E.j₁ x) (yV u)‖ ≤ κ / 2 * ‖u‖),
    let τ : ℝ := (min (min τ₀ τ₁) (1 / 4) / 2);
    ∀ (_ : τ + τ ≤ τ₀),
    ∀ (_ : τ + τ ≤ τ₁),
    let Kint : Set c.total := (
    {w | τ ≤ tV (f w) ∧ tV (f w) ≤ 1 - τ});
    ∀ (Oi : Kint → Set (AmbientSpace (n + (n + 2)))),
    ∀ (Gi : Kint → (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ),
    ∀ (ηi : Kint → ℝ),
    ∀ (_ : ∀ y, ∀ w u, P w u = u → ‖u‖ < ηi y → f w + u ∈ Oi y → ‖Gi y (f w + u) - L w u‖ ≤ κ * ‖u‖),
    ∀ (t : Finset Kint),
    let O : Bool ⊕ t → Set (AmbientSpace (n + (n + 2))) := (fun i => match i with
    | Sum.inl false => {z | yV z ∈ F.datum.dom ∧ |tV z| < τ}
    | Sum.inl true => {z | yV z ∈ G.datum.dom ∧ |tV z - 1| < τ}
    | Sum.inr y => Oi y.1 ∩ {z | τ / 2 < tV z ∧ tV z < 1 - τ / 2});
    let Gs : Bool ⊕ t → (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ := (fun i => match i with
    | Sum.inl false => fun z => F.datum.map (yV z)
    | Sum.inl true => fun z => G.datum.map (yV z)
    | Sum.inr y => Gi y.1);
    let ηmin : ℝ := (min (min η₀ η₁) (τ / (‖tV‖ + 1)));
    ∀ (ηs : ℝ),
    ∀ (_ : ηs ≤ ηmin),
    ∀ (_ : ∀ y ∈ t, ηs ≤ ηi y),
    ∀ (_ : ∀ u : (AmbientSpace (n + (n + 2))), ‖u‖ < ηs → |tV u| < τ),
    ∀ i w u, P w u = u → ‖u‖ < ηs → f w + u ∈ O i →
      ‖Gs i (f w + u) - L w u‖ ≤ κ * ‖u‖ := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro i₀ i₁ j₀ E _ yV tV f D _ hcoll₀ hcoll₁ htan₀ hnormal _ _ _ _ _ _ _ _ _ _ _ _ G L1 _ _ _ _ _
    _ L hPmem hLi₀ hLi₁ κ hyVf τ₀ hτ₀c τ₁ hτ₁c _ hest₀ _ hest₁ _ hτ0 hτ1 _ _ _ _ hesti _ _ _ _ _
    hηsm hηsi htVu
  rintro ((_ | _) | y) w u hu hn hz
  · have h1 : tV (f w) < τ₀ := by
      have h2 := hz.2
      rw [map_add] at h2
      have h3 := htVu u hn
      rw [abs_lt] at h2 h3
      linarith only [h2.2, h3.1, hτ0]
    obtain ⟨x, s, hs, hw, hL'⟩ := hτ₀c w h1
    have hsδ : s.1 0 < E.δ := hs.trans (by linarith only [E.δ_pos])
    have hun : u ∈ (LinearMap.range (D w).toLinearMap)ᗮ := hu ▸ hPmem w u
    have htu : tV u = 0 := by
      refine hnormal w j₀ x (fun a => ?_) u hun
      rw [← hw]
      exact htan₀ x s hsδ a
    have hyz : yV (f w + u) = j₀ x + yV u := by
      rw [map_add, hyVf, ← hw, hcoll₀ x s hsδ]
    change ‖F.datum.map (yV (f w + u)) - L w u‖ ≤ κ * ‖u‖
    rw [hyz]
    have h4 := hest₀ x u (hn.trans_le (hηsm.trans ((min_le_left _ _).trans (min_le_left _ _))))
    have h5 : ‖(L w - L (i₀ x)) u‖ ≤ κ / 2 * ‖u‖ :=
      ((L w - L (i₀ x)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))
    rw [sub_apply, hLi₀] at h5
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (fderiv ℝ F.datum.map (j₀ x) (yV u)) _).trans ?_
    rw [norm_sub_rev (fderiv ℝ F.datum.map (j₀ x) (yV u))]
    linarith only [h4, h5]
  · have h1 : 1 - tV (f w) < τ₁ := by
      have h2 := hz.2
      rw [map_add] at h2
      have h3 := htVu u hn
      rw [abs_lt] at h2 h3
      linarith only [h2.1, h3.2, hτ1]
    obtain ⟨x, s, hs, hw, hL'⟩ := hτ₁c w h1
    have hsδ : s.1 0 < E.δ := hs.trans (by linarith only [E.δ_pos])
    have hyz : yV (f w + u) = E.j₁ x + yV u := by
      rw [map_add, hyVf, ← hw, hcoll₁ x s hsδ]
    change ‖G.datum.map (yV (f w + u)) - L w u‖ ≤ κ * ‖u‖
    rw [hyz]
    have h4 := hest₁ x u (hn.trans_le (hηsm.trans ((min_le_left _ _).trans (min_le_right _ _))))
    have h5 : ‖(L w - L (i₁ x)) u‖ ≤ κ / 2 * ‖u‖ :=
      ((L w - L (i₁ x)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))
    rw [sub_apply, hLi₁] at h5
    refine (norm_sub_le_norm_sub_add_norm_sub _ (L1 x (yV u)) _).trans ?_
    rw [norm_sub_rev (L1 x (yV u))]
    change ‖G.datum.map (E.j₁ x + yV u) - L1 x (yV u)‖ ≤ κ / 2 * ‖u‖ at h4
    linarith only [h4, h5]
  · exact hesti y.1 w u hu (hn.trans_le (hηsi y.1 y.2)) hz.1

end CobordantStep

end Novikov.HomotopySphere
