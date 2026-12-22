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

theorem honly₀ {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    ∀ (_ : ∀ a, yV (T a) = a.1),
    ∀ (_ : ∀ a, tV (T a) = a.2),
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (_ : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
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
    ∀ (hpositive : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det),
    let G : FramedEmbedding M₁ (n + 2) := (⟨tube, ⟨htubee, htubeld⟩, hpositive⟩);
    ∀ (τ₀ : ℝ),
    ∀ (τ₁ : ℝ),
    let τ : ℝ := (min (min τ₀ τ₁) (1 / 4) / 2);
    ∀ (_ : 0 < τ),
    ∀ (_ : τ ≤ 1 / 8),
    let Kint : Set c.total := (
    {w | τ ≤ tV (f w) ∧ tV (f w) ≤ 1 - τ});
    ∀ (Oi : Kint → Set (AmbientSpace (n + (n + 2)))),
    ∀ (Gi : Kint → (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ),
    ∀ (t : Finset Kint),
    let O : Bool ⊕ t → Set (AmbientSpace (n + (n + 2))) := (fun i => match i with
    | Sum.inl false => {z | yV z ∈ F.datum.dom ∧ |tV z| < τ}
    | Sum.inl true => {z | yV z ∈ G.datum.dom ∧ |tV z - 1| < τ}
    | Sum.inr y => Oi y.1 ∩ {z | τ / 2 < tV z ∧ tV z < 1 - τ / 2});
    let Gs : Bool ⊕ t → (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ := (fun i => match i with
    | Sum.inl false => fun z => F.datum.map (yV z)
    | Sum.inl true => fun z => G.datum.map (yV z)
    | Sum.inr y => Gi y.1);
    ∀ (ηs : ℝ),
    ∀ (U : Set (AmbientSpace (n + (n + 2)))),
    ∀ (Γ : (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ),
    ∀ (_ : ∀ z ∈ U, ∀ j, (∀ i, z ∈ O i → i = j) → Γ z = Gs j z),
    ∀ (_ : U ⊆ ⋃ i, O i),
    let W' : Set ((Fin (n + (n + 2)) → ℝ) × ℝ) := (T ⁻¹' (U ∩ thickening ηs (range f)));
    let G' : (Fin (n + (n + 2)) → ℝ) × ℝ → Fin (n + 2) → ℝ := (fun p => Γ (T p));
    ∀ y : Fin (n + (n + 2)) → ℝ, (y, (0 : ℝ)) ∈ W' →
      G' (y, 0) = F.datum.map y ∧ y ∈ F.datum.dom := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ _ T yV tV hyT htT _ _ _ _ _ _ _ _ _ _ _ _ _ _ hτ hτ4 _ _ _ _ O _ _ _ Γ honly hUO _ _ y
    hy
  have htz : tV (T (y, 0)) = 0 := htT _
  have hj : ∀ i, T (y, 0) ∈ O i → i = Sum.inl false := by
    rintro ((_ | _) | z) hi
    · rfl
    · have h := hi.2
      rw [htz, zero_sub, abs_neg, abs_one] at h
      linarith only [h, hτ4]
    · have h := hi.2.1
      rw [htz] at h
      linarith only [h, hτ]
  have h1 := honly (T (y, 0)) hy.1 (Sum.inl false) hj
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hUO hy.1)
  have h2 := hj i hi
  subst h2
  have h3 := hi.1
  rw [hyT] at h3
  refine ⟨?_, h3⟩
  change Γ (T (y, 0)) = F.datum.map y
  rw [h1]
  change F.datum.map (yV (T (y, 0))) = _
  rw [hyT]

theorem honly₁ {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    ∀ (_ : ∀ a, yV (T a) = a.1),
    ∀ (_ : ∀ a, tV (T a) = a.2),
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (_ : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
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
    ∀ (hpositive : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det),
    let G : FramedEmbedding M₁ (n + 2) := (⟨tube, ⟨htubee, htubeld⟩, hpositive⟩);
    ∀ (τ₀ : ℝ),
    ∀ (τ₁ : ℝ),
    let τ : ℝ := (min (min τ₀ τ₁) (1 / 4) / 2);
    ∀ (_ : 0 < τ),
    ∀ (_ : τ ≤ 1 / 8),
    let Kint : Set c.total := (
    {w | τ ≤ tV (f w) ∧ tV (f w) ≤ 1 - τ});
    ∀ (Oi : Kint → Set (AmbientSpace (n + (n + 2)))),
    ∀ (Gi : Kint → (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ),
    ∀ (t : Finset Kint),
    let O : Bool ⊕ t → Set (AmbientSpace (n + (n + 2))) := (fun i => match i with
    | Sum.inl false => {z | yV z ∈ F.datum.dom ∧ |tV z| < τ}
    | Sum.inl true => {z | yV z ∈ G.datum.dom ∧ |tV z - 1| < τ}
    | Sum.inr y => Oi y.1 ∩ {z | τ / 2 < tV z ∧ tV z < 1 - τ / 2});
    let Gs : Bool ⊕ t → (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ := (fun i => match i with
    | Sum.inl false => fun z => F.datum.map (yV z)
    | Sum.inl true => fun z => G.datum.map (yV z)
    | Sum.inr y => Gi y.1);
    ∀ (ηs : ℝ),
    ∀ (U : Set (AmbientSpace (n + (n + 2)))),
    ∀ (Γ : (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ),
    ∀ (_ : ∀ z ∈ U, ∀ j, (∀ i, z ∈ O i → i = j) → Γ z = Gs j z),
    ∀ (_ : U ⊆ ⋃ i, O i),
    let W' : Set ((Fin (n + (n + 2)) → ℝ) × ℝ) := (T ⁻¹' (U ∩ thickening ηs (range f)));
    let G' : (Fin (n + (n + 2)) → ℝ) × ℝ → Fin (n + 2) → ℝ := (fun p => Γ (T p));
    ∀ y : Fin (n + (n + 2)) → ℝ, (y, (1 : ℝ)) ∈ W' →
      G' (y, 1) = G.datum.map y ∧ y ∈ G.datum.dom := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ _ T yV tV hyT htT _ _ _ _ _ _ _ _ _ _ G _ _ _ hτ hτ4 _ _ _ _ O _ _ _ Γ honly hUO _ _ y
    hy
  have htz : tV (T (y, 1)) = 1 := htT _
  have hj : ∀ i, T (y, 1) ∈ O i → i = Sum.inl true := by
    rintro ((_ | _) | z) hi
    · have h := hi.2
      rw [htz, abs_one] at h
      linarith only [h, hτ4]
    · rfl
    · have h := hi.2.2
      rw [htz] at h
      linarith only [h, hτ]
  have h1 := honly (T (y, 1)) hy.1 (Sum.inl true) hj
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hUO hy.1)
  have h2 := hj i hi
  subst h2
  have h3 := hi.1
  rw [hyT] at h3
  refine ⟨?_, h3⟩
  change Γ (T (y, 1)) = G.datum.map y
  rw [h1]
  change G.datum.map (yV (T (y, 1))) = _
  rw [hyT]

end CobordantStep

end Novikov.HomotopySphere
