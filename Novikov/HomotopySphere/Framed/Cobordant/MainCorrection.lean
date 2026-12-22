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

theorem hγinj {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    ∀ (b' : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (ρ : ℝ),
    ∀ (_ : ∀ x, ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, x ∈ φ.source → ∀ t ∈ Icc (0 : ℝ) 1,
      Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x + t • (b' x - b₁ x)) ≠ 0),
    let Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2));
    let cc := ((isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2))));
    let tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p => cc.symm (Ψ p));
    ∀ (htubee : IsOpenEmbedding tube),
    ∀ (_ : ∀ x : M₁.space, chartAt (Fin n → ℝ) x ∈
      IsManifold.maximalAtlas (closedModel n) ∞ M₁.space),
    ∀ (htubeld : IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube),
    ∀ (hpositive : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det),
    let G : FramedEmbedding M₁ (n + 2) := (⟨tube, ⟨htubee, htubeld⟩, hpositive⟩);
    let L1 : M₁.space → (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun x =>
    fderiv ℝ G.datum.map (E.j₁ x));
    let cρ : ℝ := (2 * ρ * (1 / 4));
    ∀ (_ : 0 < cρ),
    ∀ (_ : ∀ x a, L1 x (b' x a) = cρ⁻¹ • a),
    ∀ (_ : ∀ x v, L1 x (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) E.j₁ x v) = 0),
    let γ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun t x =>
    (L1 x).comp (b₁ x + t • (b' x - b₁ x)));
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Function.Injective (γ t x) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ E _ _ _ _ b₁ _ b' _ hline _ _ _ _ hmax _ _ _ L1 cρ hcρ0 hL1b' hL1j _ t ht x
  set φ := chartAt (Fin n → ℝ) x with hφ
  have hx : x ∈ φ.source := mem_chart_source _ x
  set C := Framed.chartDeriv E.j₁ φ x with hC
  have hCinj : Function.Injective C :=
    Framed.injective_chartDeriv E.contMDiff_j₁ E.immersion_j₁ (hmax x) hx
  have hLC : ∀ a, L1 x (C a) = 0 := by
    intro a
    obtain ⟨v, rfl⟩ := Framed.surjective_mfderiv_chart (hmax x) hx a
    rw [hC, Framed.chartDeriv_comp_mfderiv E.contMDiff_j₁ (hmax x) hx]
    exact hL1j x v
  have hLsurj : Surjective (L1 x).toLinearMap := fun a => ⟨b' x (cρ • a), by
    change L1 x (b' x (cρ • a)) = a
    rw [hL1b', smul_smul, inv_mul_cancel₀ hcρ0.ne', one_smul]⟩
  have hker : LinearMap.range C.toLinearMap = LinearMap.ker (L1 x).toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact hLC a
    · have h := (L1 x).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hLsurj, finrank_top, finrank_fin_fun, finrank_fin_fun] at h
      rw [LinearMap.finrank_range_of_inj (show Function.Injective C.toLinearMap from hCinj),
        finrank_fin_fun]
      omega
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have hm : (b₁ x + t • (b' x - b₁ x)) a ∈ LinearMap.ker (L1 x).toLinearMap := ha
  rw [← hker] at hm
  obtain ⟨w, hw⟩ := hm
  have h := (Framed.splitDet_ne_zero_iff.1 (hline x φ (hmax x) hx t ht)) (-w) a (by
    rw [map_neg]
    change -C w + _ = 0
    rw [show C w = (b₁ x + t • (b' x - b₁ x)) a from hw, neg_add_cancel])
  exact h.2

theorem hθc {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    ∀ (b' : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (ρ : ℝ),
    ∀ (_ : ContMDiff (closedModel n) 𝓘(ℝ, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)) ∞ b'),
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
    let L1 : M₁.space → (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun x =>
    fderiv ℝ G.datum.map (E.j₁ x));
    let cρ : ℝ := (2 * ρ * (1 / 4));
    ∀ (_ : Continuous L1),
    let γ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun t x =>
    (L1 x).comp (b₁ x + t • (b' x - b₁ x)));
    let θ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun l x =>
    if l ≤ 1 / 2 then γ (2 * l) x
    else ((2 - 2 * l) * cρ⁻¹ + (2 * l - 1)) • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ));
    ∀ (_ : ∀ x, γ 1 x = cρ⁻¹ • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)),
    Continuous fun p : ℝ × M₁.space => θ p.1 p.2 := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ _ _ _ _ _ _ hb₁c b' _ hb's _ _ _ _ _ _ _ _ _ hL1c γ _ hγ1
  have hb'c : Continuous b' := hb's.continuous
  refine continuous_if_le continuous_fst continuous_const ?_ ?_ ?_
  · refine Continuous.continuousOn ?_
    exact (hL1c.comp continuous_snd).clm_comp ((hb₁c.comp continuous_snd).add
      ((continuous_const.mul continuous_fst).smul
        ((hb'c.comp continuous_snd).sub (hb₁c.comp continuous_snd))))
  · exact (((continuous_const.sub (continuous_const.mul continuous_fst)).mul
      continuous_const).add ((continuous_const.mul continuous_fst).sub
        continuous_const)).smul continuous_const |>.continuousOn
  · intro p hp
    have h1 : (2 : ℝ) * p.1 = 1 := by linarith only [hp]
    change γ (2 * p.1) p.2 = _
    rw [h1, hγ1, show (2 : ℝ) - 1 = 1 by norm_num, sub_self, add_zero, one_mul]

theorem hκ₀ {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₀ (x, s)) = (j₀ x, s.1 0)),
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₁ (x, s)) = (E.j₁ x, 1 - s.1 0)),
    ∀ (_ : (halfLine 0 le_rfl).1 0 < E.δ),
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
    ∀ (_ : 0 < δ'),
    ∀ (_ : δ' < E.δ),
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
    ∀ (_ : ∀ x, θ 1 x = ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)),
    let κc : c.total → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := (fun w =>
    ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) + extend E.collar₁
      (fun q => θ (lam q.2) q.1 - ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 w);
    ∀ x, κc (i₀ x) = ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro i₀ _ _ E _ _ hcoll₀ hcoll₁ hz₀ _ _ _ _ _ _ _ _ _ _ δ' hδ'0 hδ'lt _ _ _ _ _ θ lam hθ1 _ x
  change _ + extend E.collar₁ (fun q => θ (lam q.2) q.1 -
    ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 (i₀ x) = _
  by_cases h : i₀ x ∈ range E.collar₁
  · obtain ⟨⟨y, s⟩, h⟩ := h
    rw [← h, E.isSmooth₁.isOpenEmbedding.injective.extend_apply, add_sub_cancel]
    have hs : δ' ≤ s.1 0 := by
      refine le_of_not_gt fun hs => ?_
      have h1 := congrArg (fun w => (E.embed w).2) h
      change (E.embed (E.collar₁ (y, s))).2 = (E.embed (i₀ x)).2 at h1
      rw [hcoll₁ y s (hs.trans hδ'lt), ← E.collar₀_zero x, hcoll₀ x _ hz₀] at h1
      change 1 - s.1 0 = 0 at h1
      have := E.δ_lt
      linarith only [h1, hs, this, hδ'lt]
    have h1 : lam s = 1 := by
      change max (min (s.1 0 / δ') 1) 0 = 1
      rw [min_eq_right ((one_le_div hδ'0).2 hs), max_eq_left zero_le_one]
    change θ (lam s) y = _
    rw [h1, hθ1]
  · rw [extend_apply' _ _ _ h]
    exact add_zero _

end CobordantStep

end Novikov.HomotopySphere
