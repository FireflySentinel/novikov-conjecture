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

theorem hLi₀ {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    let P : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w => (LinearMap.range (D w).toLinearMap)ᗮ.starProjection);
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    let H₀ : M₀.space → (AmbientSpace (n + (n + 2))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) := (fun x =>
    (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))).comp
      ((fderiv ℝ F.datum.map (j₀ x)).comp yV));
    ∀ (_ : ∀ x, ∀ t ∈ LinearMap.range (D (i₀ x)).toLinearMap, H₀ x t = 0),
    let Had : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun x =>
    ContinuousLinearMap.adjoint (H₀ x));
    let A₀ : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun x =>
    (Had x).comp (Ring.inverse (Framed.gram (Had x))));
    ∀ (_ : ∀ x a, H₀ x (A₀ x a) = a),
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    ∀ (_ : ∀ x, B (i₀ x) = A₀ x),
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
    ∀ (_ : ∀ w u, P w u = u → B w (Framed.leftInverseMap (B w) u) = u),
    ∀ (_ : ∀ w u, u ∈ (LinearMap.range (D w).toLinearMap)ᗮ → P w u = u),
    ∀ (_ : ∀ w u, u - P w u ∈ LinearMap.range (D w).toLinearMap),
    ∀ (_ : ∀ w u, P w u ∈ (LinearMap.range (D w).toLinearMap)ᗮ),
    ∀ (_ : ∀ w u, LB w u = LB w (P w u)),
    ∀ (_ : ∀ x, κc (i₀ x) = ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)),
    ∀ x u, L (i₀ x) u = fderiv ℝ F.datum.map (j₀ x) (yV u) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro i₀ _ j₀ _ _ yV _ _ P ek _ hH₀tan _ A₀ hHA B hB₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ κc LB _ hLBB
    hPfix hPdec hPmem hLBadd hκ₀ x u
  change κc (i₀ x) (LB (i₀ x) u) = _
  rw [hκ₀, hLBadd]
  have hrhs : fderiv ℝ F.datum.map (j₀ x) (yV u) =
      fderiv ℝ F.datum.map (j₀ x) (yV (P (i₀ x) u)) := by
    have h := hH₀tan x _ (hPdec (i₀ x) u)
    change ek.symm (fderiv ℝ F.datum.map (j₀ x) (yV (u - P (i₀ x) u))) = 0 at h
    have h' := ek.symm.injective (h.trans (map_zero ek.symm).symm)
    rw [map_sub, map_sub, sub_eq_zero] at h'
    exact h'
  rw [hrhs]
  have hmem := hLBB (i₀ x) (P (i₀ x) u) (hPfix _ _ (hPmem _ _))
  set a := Framed.leftInverseMap (B (i₀ x)) (P (i₀ x) u) with ha
  change ek (Framed.leftInverseMap (B (i₀ x)) (P (i₀ x) (P (i₀ x) u))) = _
  rw [hPfix _ _ (hPmem _ _), ← ha, ← hmem, hB₀]
  have h := congrArg ek (hHA x a)
  change ek (ek.symm (fderiv ℝ F.datum.map (j₀ x) (yV (A₀ x a)))) = ek a at h
  rw [ek.apply_symm_apply] at h
  exact h.symm

theorem hLi₁ {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    let P : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w => (LinearMap.range (D w).toLinearMap)ᗮ.starProjection);
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    ∀ (_ : ∀ x (u : (AmbientSpace (n + (n + 2)))), u ∈ LinearMap.range (D (i₁ x)).toLinearMap ↔
      yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) E.j₁ x)),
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
    ∀ (_ : ∀ x v, L1 x (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) E.j₁ x v) = 0),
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
    ∀ (_ : ∀ w u, P w u = u → B w (Framed.leftInverseMap (B w) u) = u),
    ∀ (_ : ∀ w u, u ∈ (LinearMap.range (D w).toLinearMap)ᗮ → P w u = u),
    ∀ (_ : ∀ w u, u - P w u ∈ LinearMap.range (D w).toLinearMap),
    ∀ (_ : ∀ w u, P w u ∈ (LinearMap.range (D w).toLinearMap)ᗮ),
    ∀ (_ : ∀ w u, LB w u = LB w (P w u)),
    ∀ (_ : ∀ x, κc (i₁ x) = (L1 x).comp (b₁ x)),
    ∀ x u, L (i₁ x) u = L1 x (yV u) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ i₁ _ _ _ yV _ _ P ek htan₁0 B b₁ _ _ _ _ _ _ _ _ _ _ L1 _ hL1j _ _ _ κc LB _ hLBB hPfix
    hPdec hPmem hLBadd hκ₁ x u
  change κc (i₁ x) (LB (i₁ x) u) = _
  rw [hκ₁, hLBadd]
  have hrhs : L1 x (yV u) = L1 x (yV (P (i₁ x) u)) := by
    have h := (htan₁0 x _).1 (hPdec (i₁ x) u)
    obtain ⟨v, hv⟩ := h
    have h' := hL1j x v
    rw [hv, map_sub, map_sub, sub_eq_zero] at h'
    exact h'
  rw [hrhs]
  have hmem := hLBB (i₁ x) (P (i₁ x) u) (hPfix _ _ (hPmem _ _))
  set a := Framed.leftInverseMap (B (i₁ x)) (P (i₁ x) u) with ha
  change L1 x (b₁ x (ek (Framed.leftInverseMap (B (i₁ x)) (P (i₁ x) (P (i₁ x) u))))) = _
  rw [hPfix _ _ (hPmem _ _), ← ha, ← hmem]
  change L1 x (yV (B (i₁ x) (ek.symm (ek a)))) = _
  rw [ek.symm_apply_apply]

end CobordantStep

end Novikov.HomotopySphere
