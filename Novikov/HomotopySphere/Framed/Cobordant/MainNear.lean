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

theorem hnear {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : (∞ : WithTop ℕ∞) ≠ 0),
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (_ : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ j₀),
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    ∀ (_ : ∀ a b : (Fin (n + (n + 2)) → ℝ) × ℝ, ⟪T a, T b⟫ =
      ⟪(EuclideanSpace.equiv (Fin (n + (n + 2))) ℝ).symm a.1,
        (EuclideanSpace.equiv (Fin (n + (n + 2))) ℝ).symm b.1⟫ + a.2 * b.2),
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let tV : (AmbientSpace (n + (n + 2))) →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ (Fin (n + (n + 2)) → ℝ) ℝ).comp
      (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    ∀ (_ : ∀ u : (AmbientSpace (n + (n + 2))), T (yV u, tV u) = u),
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (_ : Continuous f),
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    let P : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w => (LinearMap.range (D w).toLinearMap)ᗮ.starProjection);
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₀ (x, s)) = (j₀ x, s.1 0)),
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₁ (x, s)) = (E.j₁ x, 1 - s.1 0)),
    ∀ (_ : (halfLine 0 le_rfl).1 0 < E.δ),
    ∀ (_ : ∀ x (u : (AmbientSpace (n + (n + 2)))), u ∈ LinearMap.range (D (i₀ x)).toLinearMap ↔
      yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x)),
    ∀ (_ : ∀ x (u : (AmbientSpace (n + (n + 2)))), u ∈ LinearMap.range (D (i₁ x)).toLinearMap ↔
      yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) E.j₁ x)),
    ∀ (_ : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    ∀ (b' : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (ρ : ℝ),
    let Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2));
    let cc := ((isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2))));
    let tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p => cc.symm (Ψ p));
    ∀ (_ : IsOpenEmbedding tube),
    ∀ (_ : IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube),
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
    ∀ (_ : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det),
    ∀ (_ : ∀ w u, u ∈ (LinearMap.range (D w).toLinearMap)ᗮ → P w u = u),
    ∀ (ηs : ℝ),
    ∀ z : (AmbientSpace (n + (n + 2))), z ∈ thickening ηs (range f) → 0 ≤ tV z → tV z ≤ 1 →
      ∃ w u, P w u = u ∧ ‖u‖ < ηs ∧ z = f w + u := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf _ i₁ j₀ hj₀ E T hinner yV tV hTyt f hfc D P hcoll₀ hcoll₁ hz₀ htan₀0 htan₁0 B b' ρ _ _
    tube htubee htubeld hchartint hparamD hpositive hPfix _
  set ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := EuclideanSpace.equiv (Fin (n + 2)) ℝ
  set b₁ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) :=
    fun x =>
    yV.comp ((B (i₁ x)).comp
      (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))))
  set δ' : ℝ := E.δ / 2
  set G : FramedEmbedding M₁ (n + 2) := ⟨tube, ⟨htubee, htubeld⟩, hpositive⟩
  set L1 : M₁.space → (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
    fun x =>
    fderiv ℝ G.datum.map (E.j₁ x)
  set cρ : ℝ := 2 * ρ * (1 / 4)
  set γ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
    fun t x =>
    (L1 x).comp (b₁ x + t • (b' x - b₁ x))
  set θ : ℝ → M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
    fun l x =>
    if l ≤ 1 / 2 then γ (2 * l) x
    else ((2 - 2 * l) * cρ⁻¹ + (2 * l - 1)) • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)
  set lam : EuclideanHalfSpace 1 → ℝ := fun s => max (min (s.1 0 / δ') 1) 0
  set κc : c.total → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
    fun w =>
    ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ) + extend E.collar₁
      (fun q => θ (lam q.2) q.1 - ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 w
  set LB : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + 2) → ℝ) :=
    fun w =>
    (ek : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (Fin (n + 2) → ℝ)).comp
      ((Framed.leftInverseMap (B w)).comp (P w))
  set L : c.total → (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + 2) → ℝ) := fun w => (κc w).comp (LB w)
  intro z hz h0 h1
  obtain ⟨a, ⟨w₁, rfl⟩, ha⟩ := mem_thickening_iff.1 hz
  have : Nonempty c.total := ⟨w₁⟩
  obtain ⟨w, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_const.dist hfc (f := fun _ : c.total => z)).continuousOn
  have hmin' : ∀ w', dist z (f w) ≤ dist z (f w') := fun w' => hmin (mem_univ w')
  refine ⟨w, z - f w, hPfix w _ ?_, ?_, (add_sub_cancel _ _).symm⟩
  swap
  · rw [← dist_eq_norm]
    exact (hmin' w₁).trans_lt ha
  have hsq : ∀ w', ‖z - f w‖ ^ 2 ≤ ‖z - f w'‖ ^ 2 := fun w' => by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hmin' w') 2
  have hnsq : ∀ (y : Fin (n + (n + 2)) → ℝ) (r : ℝ),
      ‖T (y, r)‖ ^ 2 = ‖T (y, 0)‖ ^ 2 + r ^ 2 := by
    intro y r
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner, hinner]
    ring
  have hzT : z = T (yV z, tV z) := (hTyt z).symm
  have hcrit : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : Y → (AmbientSpace (n + (n + 2)))) (a : Y)
      (g' : Y →L[ℝ] (AmbientSpace (n + (n + 2)))), HasFDerivAt g g' a → IsLocalMin (fun b => ‖z - g b‖ ^ 2) a →
      ∀ v, ⟪g' v, z - g a⟫ = 0 := by
    intro Y _ _ g a g' hg hm v
    have h := ((hasFDerivAt_const z a).sub hg).norm_sq
    have h0 := hm.hasFDerivAt_eq_zero h
    have h2 := DFunLike.congr_fun h0 v
    change (2 : ℕ) • ⟪z - g a, (0 : (AmbientSpace (n + (n + 2)))) - g' v⟫ = 0 at h2
    rw [zero_sub, inner_neg_right, smul_neg, neg_eq_zero, two_nsmul] at h2
    rw [real_inner_comm]
    linarith only [h2]
  by_cases hwb : w ∈ (manifoldModel (n + 1)).boundary c.total
  · have hbdry : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
        [IsManifold (closedModel n) ∞ X] (cl : X × EuclideanHalfSpace 1 → c.total) (x : X)
        (j : X → Fin (n + (n + 2)) → ℝ),
        ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ j →
        ∀ (level sgn : ℝ), sgn * sgn = 1 →
        (∀ x' (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
          f (cl (x', s)) = T (j x', level + sgn * s.1 0)) →
        w = cl (x, halfLine 0 le_rfl) → 0 ≤ sgn * (tV z - level) →
        (∀ u : (AmbientSpace (n + (n + 2))), u ∈ LinearMap.range (D w).toLinearMap ↔
          yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x)) →
        z - f w ∈ (LinearMap.range (D w).toLinearMap)ᗮ := by
      intro X _ _ _ cl x j hjs level sgn hsgn hcl hw hge htanw
      have hfw : f w = T (j x, level) := by
        rw [hw, hcl x _ hz₀]
        change T (j x, level + sgn * 0) = _
        rw [mul_zero, add_zero]
      set d := sgn * (tV z - level) with hd
      have hzl : tV z = level + sgn * d := by
        rw [hd, ← mul_assoc, hsgn]
        ring
      have hdiff : ∀ (y : Fin (n + (n + 2)) → ℝ) (r : ℝ), z - T (y, r) =
          T (yV z - y, tV z - r) := fun y r => by
        conv_lhs => rw [hzT]
        rw [← map_sub]
        rfl
      have hd0 : d = 0 := by
        by_contra hne
        have hdpos : 0 < d := lt_of_le_of_ne hge (Ne.symm hne)
        set s' := min d (E.δ / 2) with hs'
        have hs'0 : 0 < s' := lt_min hdpos (half_pos E.δ_pos)
        have hs'd : s' ≤ d := min_le_left _ _
        have h := hsq (cl (x, halfLine s' hs'0.le))
        rw [hfw, hcl x _ (show s' < E.δ from (min_le_right _ _).trans_lt
          (half_lt_self E.δ_pos))] at h
        change ‖z - T (j x, level)‖ ^ 2 ≤ ‖z - T (j x, level + sgn * s')‖ ^ 2 at h
        rw [hdiff, hdiff, hnsq, hnsq (yV z - j x) (tV z - (level + sgn * s'))] at h
        have e1 : (tV z - level) ^ 2 = d ^ 2 := by
          rw [hzl]
          linear_combination d ^ 2 * hsgn
        have e2 : (tV z - (level + sgn * s')) ^ 2 = (d - s') ^ 2 := by
          rw [hzl]
          linear_combination (d - s') ^ 2 * hsgn
        rw [e1, e2] at h
        exact absurd h (not_le.2 (add_lt_add_right
          (pow_lt_pow_left₀ (sub_lt_self d hs'0) (sub_nonneg.2 hs'd) two_ne_zero) _))
      have htz : tV z = level := by
        rw [hzl, hd0, mul_zero, add_zero]
      have hzf : z - f w = T (yV z - j x, 0) := by
        rw [hfw, hdiff, htz, sub_self]
      intro a ha
      obtain ⟨v, hv⟩ := (htanw a).1 ha
      set φ := chartAt (Fin n → ℝ) x with hφ
      have hφm : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X :=
        IsManifold.chart_mem_maximalAtlas x
      have hxφ : x ∈ φ.source := mem_chart_source _ x
      have hjd : HasFDerivAt (j ∘ φ.symm) (Framed.chartDeriv j φ x) (φ x) :=
        (((Framed.contDiffOn_comp_chart_symm hjs hφm).contDiffAt
          (φ.open_target.mem_nhds (φ.map_source hxφ))).differentiableAt h1inf).hasFDerivAt
      have hg : HasFDerivAt (fun b => T (j (φ.symm b), level))
          ((T : (Fin (n + (n + 2)) → ℝ) × ℝ →L[ℝ] (AmbientSpace (n + (n + 2)))).comp
            ((Framed.chartDeriv j φ x).prod 0)) (φ x) :=
        (T : (Fin (n + (n + 2)) → ℝ) × ℝ →L[ℝ] (AmbientSpace (n + (n + 2)))).hasFDerivAt.comp (φ x)
          (hjd.prodMk (hasFDerivAt_const level (φ x)))
      have hmin2 : IsLocalMin (fun b => ‖z - T (j (φ.symm b), level)‖ ^ 2) (φ x) := by
        refine Filter.Eventually.of_forall fun b => ?_
        have h := hsq (cl (φ.symm b, halfLine 0 le_rfl))
        rw [hcl (φ.symm b) _ hz₀] at h
        change ‖z - f w‖ ^ 2 ≤ ‖z - T (j (φ.symm b), level + sgn * 0)‖ ^ 2 at h
        rw [mul_zero, add_zero, hfw] at h
        change ‖z - T (j (φ.symm (φ x)), level)‖ ^ 2 ≤ _
        rwa [φ.left_inv hxφ]
      obtain ⟨b, hb⟩ : ∃ b, Framed.chartDeriv j φ x b = yV a := by
        have h : yV a ∈ range (Framed.chartDeriv j φ x) := by
          rw [Framed.range_chartDeriv hjs hφm hxφ]
          exact ⟨v, hv⟩
        exact h
      have h := hcrit _ _ _ hg hmin2 b
      change ⟪T (Framed.chartDeriv j φ x b, 0), z - T (j (φ.symm (φ x)), level)⟫ = 0 at h
      rw [φ.left_inv hxφ, ← hfw, hzf, hb, hinner] at h
      rw [hzf]
      conv_lhs => rw [← hTyt a]
      rw [hinner]
      change ⟪_, _⟫ + _ * (0 : ℝ) = 0 at h ⊢
      rw [mul_zero, add_zero] at h ⊢
      exact h
    rw [c.boundary_total] at hwb
    rcases hwb with ⟨x, hx⟩ | ⟨x, hx⟩
    · refine hbdry E.collar₀ x j₀ hj₀ 0 1 (one_mul 1) (fun x' s hs => ?_) ?_ ?_ ?_
      · change T (E.embed _) = _
        rw [hcoll₀ x' s hs, zero_add, one_mul]
      · rw [E.collar₀_zero]
        exact hx.symm
      · rw [sub_zero, one_mul]
        exact h0
      · rw [← hx]
        exact htan₀0 x
    · refine hbdry E.collar₁ x E.j₁ E.contMDiff_j₁ 1 (-1) (by norm_num) (fun x' s hs => ?_) ?_
        ?_ ?_
      · change T (E.embed _) = _
        rw [hcoll₁ x' s hs, neg_one_mul, ← sub_eq_add_neg]
      · rw [E.collar₁_zero]
        exact hx.symm
      · rw [neg_one_mul, neg_sub]
        exact sub_nonneg.2 h1
      · rw [← hx]
        exact htan₁0 x
  · obtain ⟨r, hr, hball, -⟩ := hchartint w hwb
    set ψ := extChartAt (manifoldModel (n + 1)) w with hψ
    have hay : ψ w ∈ ball (ψ w) r := mem_ball_self hr
    have hψw : ψ.symm (ψ w) = w := extChartAt_to_inv w
    obtain ⟨hdiff, hrange', -⟩ := hparamD w (ψ w) (hball hay)
    have hm : IsLocalMin (fun a => ‖z - (f ∘ ψ.symm) a‖ ^ 2) (ψ w) := by
      refine Filter.Eventually.of_forall fun a => ?_
      change ‖z - f (ψ.symm (ψ w))‖ ^ 2 ≤ ‖z - f (ψ.symm a)‖ ^ 2
      rw [hψw]
      exact hsq _
    have h := hcrit (f ∘ ψ.symm) (ψ w) _ hdiff.hasFDerivAt hm
    intro a ha
    rw [← hψw, ← hrange'] at ha
    obtain ⟨v, hv⟩ := ha
    have h2 := h v
    change fderiv ℝ (f ∘ ψ.symm) (ψ w) v = a at hv
    rw [hv, Function.comp_apply, hψw] at h2
    exact h2

end CobordantStep

end Novikov.HomotopySphere
