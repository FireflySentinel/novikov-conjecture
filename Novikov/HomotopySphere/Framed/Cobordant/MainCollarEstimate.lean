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

theorem hend {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    ∀ (_ : Continuous L),
    ∀ (κ : ℝ),
    ∀ (_ : 0 < κ / 2),
    ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X]
      (cl : X × EuclideanHalfSpace 1 → c.total), Continuous cl → ∀ (i : X → c.total),
      (∀ x, cl (x, halfLine 0 le_rfl) = i x) → ∀ (height : c.total → ℝ), Continuous height →
      (∀ w, 0 ≤ height w) → (∀ w, height w = 0 → w ∈ range i) →
      (∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → height (cl (x, s)) = s.1 0) →
      IsOpenMap cl →
      ∃ τ > (0 : ℝ), ∀ w, height w < τ → ∃ x s, s.1 0 < E.δ / 4 ∧ cl (x, s) = w ∧
        ‖L w - L (i x)‖ ≤ κ / 2 := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L hLc κ hκ2 X _ _ cl hcl i hi
    height hhc hh0 hhz hhcl hopen
  obtain ⟨r, hr, hsmall⟩ := Framed.exists_height_radius (X := X)
    (U := {q | ‖L (cl q) - L (cl (q.1, halfLine 0 le_rfl))‖ < κ / 2})
    (isOpen_lt ((hLc.comp hcl).sub (hLc.comp (hcl.comp
      (continuous_fst.prodMk continuous_const)))).norm continuous_const)
    fun x => by
      change ‖L (cl (x, halfLine 0 le_rfl)) - L (cl (x, halfLine 0 le_rfl))‖ < κ / 2
      rw [sub_self, norm_zero]
      exact hκ2
  set r' := min (r / 2) (E.δ / 4) with hr'
  have hr'0 : 0 < r' := lt_min (half_pos hr) (div_pos E.δ_pos (by norm_num))
  set O := cl '' {q | q.2.1 0 < r'} with hO
  have hex : ∃ τ > (0 : ℝ), ∀ w, height w < τ → w ∈ O := by
    have hOo : IsOpen O := hopen _ (isOpen_lt
      (Framed.continuous_height.comp continuous_snd) continuous_const)
    have hKc : IsCompact Oᶜ := hOo.isClosed_compl.isCompact
    rcases (Oᶜ : Set c.total).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun w _ => not_not.1 fun h => (he ▸ h : w ∈ (∅ : Set c.total))⟩
    · obtain ⟨w₀, hw₀, hmin⟩ := hKc.exists_isMinOn hne hhc.continuousOn
      refine ⟨height w₀, lt_of_le_of_ne (hh0 _) fun h => hw₀ ?_,
        fun w hw => not_not.1 fun h => (hmin h).not_gt hw⟩
      obtain ⟨x, hx⟩ := hhz w₀ h.symm
      exact ⟨(x, halfLine 0 le_rfl), hr'0, (hi x).trans hx⟩
  obtain ⟨τ, hτ, hτO⟩ := hex
  refine ⟨τ, hτ, fun w hw => ?_⟩
  obtain ⟨⟨x, s⟩, hs, rfl⟩ := hτO w hw
  have hs' : s.1 0 < r' := hs
  refine ⟨x, s, hs'.trans_le (min_le_right _ _), rfl, ?_⟩
  have h := hsmall x s (le_of_lt (hs'.trans_le ((min_le_left _ _).trans (by linarith only [hr]))))
  rw [← hi x]
  exact h.le

theorem hlocal {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    ∀ (_ : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) ∞ f),
    ∀ (_ : Function.Injective f),
    ∀ (_ : Continuous f),
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    let P : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w => (LinearMap.range (D w).toLinearMap)ᗮ.starProjection);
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
    ∀ (_ : ∀ y : c.total, y ∉ (manifoldModel (n + 1)).boundary c.total →
      ∃ r > (0 : ℝ), ball (extChartAt (manifoldModel (n + 1)) y y) r ⊆
          (extChartAt (manifoldModel (n + 1)) y).target ∩
            interior (range (manifoldModel (n + 1))) ∧
        ∀ a ∈ ball (extChartAt (manifoldModel (n + 1)) y y) r,
          (extChartAt (manifoldModel (n + 1)) y).symm a ∉
            (manifoldModel (n + 1)).boundary c.total),
    ∀ (_ : ∀ (y : c.total) (a : Fin (n + 1) → ℝ),
      a ∈ (extChartAt (manifoldModel (n + 1)) y).target ∩
        interior (range (manifoldModel (n + 1))) →
      DifferentiableAt ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a ∧
      LinearMap.range (fderiv ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a).toLinearMap =
        LinearMap.range (D ((extChartAt (manifoldModel (n + 1)) y).symm a)).toLinearMap ∧
      Function.Injective (fderiv ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a)),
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
    ∀ (_ : Continuous L),
    ∀ (_ : ∀ w u, u ∈ LinearMap.range (D w).toLinearMap → L w u = 0),
    ∀ (κ : ℝ),
    ∀ (_ : κ > 0),
    ∀ (τ₀ : ℝ),
    ∀ (τ₁ : ℝ),
    let τ : ℝ := (min (min τ₀ τ₁) (1 / 4) / 2);
    let Kint : Set c.total := (
    {w | τ ≤ tV (f w) ∧ tV (f w) ≤ 1 - τ});
    ∀ (_ : ∀ y ∈ Kint, y ∉ (manifoldModel (n + 1)).boundary c.total),
    ∀ y : Kint, ∃ (O : Set (AmbientSpace (n + (n + 2)))) (Gy : (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ) (η' : ℝ), IsOpen O ∧
      f y.1 ∈ O ∧ 0 < η' ∧ ContinuousOn Gy O ∧
      ∀ w u, P w u = u → ‖u‖ < η' → f w + u ∈ O → ‖Gy (f w + u) - L w u‖ ≤ κ * ‖u‖ := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ _ _ _ _ f hfs hfinj hfc _ P _ _ _ _ _ _ _ _ _ _ _ hchartint hparamD _ _ _ _ _ _ _ _ _
    L hLc hLzero _ hκ _ _ _ _ hKintb
  rintro ⟨y, hy⟩
  obtain ⟨r, hr, hball, -⟩ := hchartint y (hKintb y hy)
  set ψ := extChartAt (manifoldModel (n + 1)) y with hψ
  set Ab := ball (ψ y) r with hAb
  have hgc : ContDiffOn ℝ 1 (f ∘ ψ.symm) Ab :=
    ((contMDiffOn_iff_contDiffOn.1 (hfs.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm y))).mono fun a ha => (hball ha).1).of_le
      (by exact_mod_cast le_top)
  have hpc : ContinuousOn ψ.symm Ab :=
    (continuousOn_extChartAt_symm (I := manifoldModel (n + 1)) y).mono fun a ha => (hball ha).1
  have hψy : ψ.symm (ψ y) = y := extChartAt_to_inv y
  have hpo : ∀ Bs ⊆ Ab, IsOpen Bs → ψ y ∈ Bs → ψ.symm '' Bs ∈ 𝓝 (ψ.symm (ψ y)) := by
    intro Bs hBs hBo hyB
    rw [hψy]
    have h1 : (chartAt (ManifoldHalfSpace (n + 1)) y).source ∩
        chartAt (ManifoldHalfSpace (n + 1)) y ⁻¹' (manifoldModel (n + 1) ⁻¹' Bs) ∈ 𝓝 y := by
      refine ((chartAt (ManifoldHalfSpace (n + 1)) y).isOpen_inter_preimage
        (hBo.preimage (manifoldModel (n + 1)).continuous)).mem_nhds
          ⟨mem_chart_source _ y, ?_⟩
      exact hyB
    refine Filter.mem_of_superset h1 fun w hw => ?_
    have hw' : w ∈ ψ.source := by
      rw [hψ, extChartAt_source]
      exact hw.1
    exact ⟨ψ w, hw.2, ψ.left_inv hw'⟩
  have hay : ψ y ∈ Ab := mem_ball_self hr
  have hLg : ∀ a ∈ Ab, (L (ψ.symm a)).comp (fderiv ℝ (f ∘ ψ.symm) a) = 0 := by
    intro a ha
    refine ContinuousLinearMap.ext fun v => ?_
    change L (ψ.symm a) (fderiv ℝ (f ∘ ψ.symm) a v) = 0
    refine hLzero _ _ ?_
    rw [← (hparamD y a (hball ha)).2.1]
    exact ⟨v, rfl⟩
  obtain ⟨O, Gy, η', hOo, hgO, hη', hGc, -, hestO⟩ := Framed.exists_local_normal_map hfc hfinj
    (Q := P) hLc (p := ψ.symm) (g := f ∘ ψ.symm) (a₀ := ψ y) (A := Ab) isOpen_ball hay hgc
    (fun _ _ => rfl) hpc hpo (hparamD y (ψ y) (hball hay)).2.2 hLg hκ
  refine ⟨O, Gy, η', hOo, ?_, hη', hGc, hestO⟩
  rwa [Function.comp_apply, hψy] at hgO

end CobordantStep

end Novikov.HomotopySphere
