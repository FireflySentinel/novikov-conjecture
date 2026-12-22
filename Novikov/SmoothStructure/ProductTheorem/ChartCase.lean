module

public import Novikov.SmoothStructure.ProductTheorem.Interval
public import Novikov.SmoothStructure.Product.Isotopy
public import Novikov.SmoothStructure.Product.Windowblind
public import Novikov.SmoothStructure.Handle.CollarUniqueness

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov

open DiffStructure Windowblind Collaring

theorem slice_prod_unique {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {σ τ : DiffStructure I X}
    {κ : DiffStructure J P} {p : P} (h : τ.IsSliceOf (σ.prod κ) p) : τ = σ := by
  have s : τ.Smooth (σ.prod κ) fun x => (x, p) := h.1
  have i : τ.Smooth σ id := (smooth_fst σ κ).comp s
  have j : σ.Smooth (σ.prod κ) fun x => (x, p) := (isSliceOf_prod σ κ p).1
  exact eq_of_smooth_of_immersion i j h.2

theorem face_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    {σ τ : DiffStructure I X} {Θ : DiffStructure (I.prod (𝓡∂ 1)) (X × unitInterval)}
    (slice : τ.IsSliceOf Θ 1) {G : X × unitInterval → X × unitInterval}
    (N : Opens (X × unitInterval)) (hN : IsOpenEmbedding fun z : N => G z.1)
    (e : Θ.comap _ hN = (σ.prod interval).restrict N) {κ : X → X} (hκ : IsOpenEmbedding κ)
    (level : ∀ x, G (x, 1) = (κ x, 1)) (N₁ : Opens X) (hN₁ : ∀ x ∈ N₁, (x, (1 : unitInterval)) ∈ N) :
    (τ.comap κ hκ).restrict N₁ = σ.restrict N₁ := by
  refine restrict_eq_of_forall fun x hx => ?_
  obtain ⟨U, V, hU, hV, hxU, h1V, sub⟩ := isOpen_prod_iff.1 N.isOpen x 1 (hN₁ x hx)
  let U' : Opens X := ⟨U, hU⟩
  let V' : Opens unitInterval := ⟨V, hV⟩
  refine ⟨U', hxU, ?_⟩
  have vU : IsOpenEmbedding (Subtype.val : U' → X) := U'.isOpen.isOpenEmbedding_subtypeVal
  have vV : IsOpenEmbedding (Subtype.val : V' → unitInterval) :=
    V'.isOpen.isOpenEmbedding_subtypeVal
  let i : U' × V' → N := fun w => ⟨(w.1.1, w.2.1), sub ⟨w.1.2, w.2.2⟩⟩
  have io : IsOpenEmbedding i :=
    IsOpenEmbedding.of_comp i N.isOpen.isOpenEmbedding_subtypeVal (vU.prodMap vV)
  have FF : IsOpenEmbedding fun w : U' × V' => G (w.1.1, w.2.1) := hN.comp io
  have m : Θ.comap _ FF = (σ.restrict U').prod (interval.restrict V') := by
    have a : Θ.comap _ FF = (Θ.comap _ hN).comap i io := by
      rw [comap_comp]
      rfl
    have b : (σ.restrict U').prod (interval.restrict V')
        = ((σ.prod interval).restrict N).comap i io := by
      refine (comap_prod σ interval vU vV).symm.trans ?_
      rw [DiffStructure.restrict, comap_comp]
      rfl
    rw [a, e, b]
  have s : (τ.comap (κ ∘ Subtype.val) (hκ.comp vU)).IsSliceOf (Θ.comap _ FF) ⟨1, h1V⟩ :=
    isSmoothImmersion_comap τ Θ (hκ.comp vU) FF (g := fun x => (x, 1))
      (g' := fun u => (u, ⟨1, h1V⟩)) (funext fun u => level u.1) slice
  rw [m] at s
  have u := slice_prod_unique s
  rw [DiffStructure.restrict, comap_comp]
  exact u

theorem ofChartedSpace_self {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    (ρ : DiffStructure I M) :
    letI := ρ.chartedSpace
    haveI := ρ.isManifold
    ofChartedSpace I M = ρ := by
  let _ := ρ.chartedSpace
  have := ρ.isManifold
  refine eq_of_cover (range fun x : M => chartAt H x) ?_ ?_ fun x =>
    ⟨_, mem_range_self x, mem_chart_source H x⟩
  · rintro _ ⟨x, rfl⟩
    exact IsManifold.chart_mem_maximalAtlas x
  · rintro _ ⟨x, rfl⟩
    exact (ρ.cover x).choose_spec.1

theorem ofChartedSpace_prod {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] :
    (ofChartedSpace I M).prod (ofChartedSpace J N) = ofChartedSpace (I.prod J) (M × N) := by
  refine eq_of_cover (range fun x : M × N => (chartAt H x.1).prod (chartAt H' x.2)) ?_ ?_
    fun x => ⟨_, mem_range_self x, mem_chart_source H x.1, mem_chart_source H' x.2⟩
  · rintro _ ⟨x, rfl⟩
    exact prod_mem_atlas _ _ (IsManifold.chart_mem_maximalAtlas x.1)
      (IsManifold.chart_mem_maximalAtlas x.2)
  · rintro _ ⟨x, rfl⟩
    exact IsManifold.chart_mem_maximalAtlas x

theorem contMDiffOn_of_smoothOn_ofChartedSpace {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N} {s : Set M}
    (hs : IsOpen s) (h : (ofChartedSpace I M).SmoothOn (ofChartedSpace J N) f s) :
    ContMDiffOn I J ∞ f s := by
  obtain ⟨hc, k⟩ := ((ofChartedSpace I M).smoothOn_iff (ofChartedSpace J N) f s hs).1 h
  intro x hx
  set e := chartAt H x with he
  set e' := chartAt H' (f x) with he'
  have me : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x
  have me' : e' ∈ IsManifold.maximalAtlas J ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hxe : x ∈ e.source := mem_chart_source H x
  have hxe' : f x ∈ e'.source := mem_chart_source H' (f x)
  have ho : IsOpen (s ∩ f ⁻¹' e'.source) := hc.isOpen_inter_preimage hs e'.open_source
  have hu : IsOpen (e.source ∩ (s ∩ f ⁻¹' e'.source)) := e.open_source.inter ho
  have d : ContMDiffOn I J ∞ f (e.source ∩ (s ∩ f ⁻¹' e'.source)) := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' me me' inter_subset_left
      (fun x hx => hx.2.2)).2 ((k e me e' me').mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, mem_range_self (e z)⟩
    rw [mem_preimage, OpenPartialHomeomorph.extend_coe, comp_apply, I.left_inv]
    exact ⟨e.map_source hz.1, by
      rw [mem_preimage, e.left_inv hz.1]
      exact hz.2⟩
  exact (d.contMDiffAt (hu.mem_nhds ⟨hxe, hx, hxe'⟩)).contMDiffWithinAt

section Collar

variable {n : ℕ} {U : Type*} [TopologicalSpace U]

theorem smooth_atTime : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun t : unitInterval => atTime (t : ℝ) := by
  intro t
  have c : Continuous fun t : unitInterval => atTime (t : ℝ) :=
    continuous_atTime.comp continuous_subtype_val
  refine contMDiffAt_iff_target.2 ⟨c.continuousAt, ?_⟩
  have e : extChartAt (𝓡∂ 1) (atTime (t : ℝ)) ∘ (fun t : unitInterval => atTime (t : ℝ))
      = fun s : unitInterval => (s : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext s
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    change time (atTime (s : ℝ)) = _
    rw [time_atTime_of_nonneg s.2.1]
    simp
  rw [e]
  have a : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      fun r : ℝ => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    (contDiff_id.smul contDiff_const).contMDiff
  exact (a.comp contMDiff_subtypeVal_Icc).contMDiffAt

theorem smooth_time : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (time : Time → ℝ) := by
  have a : ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ fun x : Time => x.1 :=
    (𝓡∂ 1).contMDiff
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp a

theorem continuous_time' : Continuous (time : Time → ℝ) := smooth_time.continuous

theorem exists_transport (ρ : DiffStructure (manifoldModel (n + 1)) U) (δ : U → ℝ)
    (δle : ∀ x, δ x ≤ 1 / 4) (D : U × Time ≃ₜ U × Time)
    (Ds : letI := ρ.chartedSpace
      ContMDiff (collarModel (n + 1)) (collarModel (n + 1)) ∞ D)
    (Di : letI := ρ.chartedSpace
      ContMDiff (collarModel (n + 1)) (collarModel (n + 1)) ∞ D.symm)
    (fixD : ∀ z : U × Time, δ z.1 ≤ time z.2 → D z = z) :
    ∃ E : U × unitInterval ≃ₜ U × unitInterval,
      (ρ.prod interval).comap E E.isOpenEmbedding = ρ.prod interval ∧
      ∀ z : U × unitInterval, (E z).1 = (D (z.1, atTime (z.2 : ℝ))).1 ∧
        ((E z).2 : ℝ) = time (D (z.1, atTime (z.2 : ℝ))).2 := by
  let _ := ρ.chartedSpace
  have := ρ.isManifold
  have fixi : ∀ z : U × Time, δ z.1 ≤ time z.2 → D.symm z = z := fun z h => by
    apply D.injective
    rw [D.apply_symm_apply, fixD z h]
  have bound : ∀ G : U × Time ≃ₜ U × Time, (∀ z : U × Time, δ z.1 ≤ time z.2 → G z = z) →
      (∀ z : U × Time, δ z.1 ≤ time z.2 → G.symm z = z) → ∀ z : U × unitInterval,
      time (G (z.1, atTime (z.2 : ℝ))).2 ≤ 1 := by
    intro G f g z
    by_cases h : δ (G (z.1, atTime (z.2 : ℝ))).1 ≤ time (G (z.1, atTime (z.2 : ℝ))).2
    · have e := g _ h
      rw [G.symm_apply_apply] at e
      rw [← e, time_atTime_of_nonneg z.2.2.1]
      exact z.2.2.2
    · exact (le_of_lt (not_le.1 h)).trans ((δle _).trans (by norm_num))
  let T : (U × Time ≃ₜ U × Time) → U × unitInterval → U × unitInterval := fun G z =>
    ((G (z.1, atTime (z.2 : ℝ))).1,
      projIcc (0 : ℝ) 1 zero_le_one (time (G (z.1, atTime (z.2 : ℝ))).2))
  have Tv : ∀ (G : U × Time ≃ₜ U × Time), (∀ z : U × Time, δ z.1 ≤ time z.2 → G z = z) →
      (∀ z : U × Time, δ z.1 ≤ time z.2 → G.symm z = z) → ∀ z : U × unitInterval,
      ((T G z).1, atTime ((T G z).2 : ℝ)) = G (z.1, atTime (z.2 : ℝ)) := by
    intro G f g z
    refine Prod.ext rfl ?_
    change atTime ((projIcc (0 : ℝ) 1 zero_le_one (time (G (z.1, atTime (z.2 : ℝ))).2)) : ℝ)
      = (G (z.1, atTime (z.2 : ℝ))).2
    rw [projIcc_of_mem zero_le_one ⟨time_nonneg _, bound G f g z⟩]
    exact atTime_time _
  have back : ∀ z : U × unitInterval, (z.1, projIcc (0 : ℝ) 1 zero_le_one
      (time (atTime (z.2 : ℝ)))) = z := by
    intro z
    refine Prod.ext rfl ?_
    change projIcc (0 : ℝ) 1 zero_le_one (time (atTime (z.2 : ℝ))) = z.2
    rw [time_atTime_of_nonneg z.2.2.1, projIcc_val]
  have inv : ∀ (G : U × Time ≃ₜ U × Time), (∀ z : U × Time, δ z.1 ≤ time z.2 → G z = z) →
      (∀ z : U × Time, δ z.1 ≤ time z.2 → G.symm z = z) → ∀ z, T G.symm (T G z) = z := by
    intro G f g z
    change ((G.symm ((T G z).1, atTime ((T G z).2 : ℝ))).1, projIcc (0 : ℝ) 1 zero_le_one
      (time (G.symm ((T G z).1, atTime ((T G z).2 : ℝ))).2)) = z
    rw [Tv G f g, G.symm_apply_apply]
    exact back z
  have Tc : ∀ G : U × Time ≃ₜ U × Time, Continuous (T G) := by
    intro G
    have a : Continuous fun z : U × unitInterval => G (z.1, atTime (z.2 : ℝ)) :=
      G.continuous.comp (continuous_fst.prodMk
        (continuous_atTime.comp (continuous_subtype_val.comp continuous_snd)))
    exact (continuous_fst.comp a).prodMk
      (continuous_projIcc.comp (continuous_time'.comp (continuous_snd.comp a)))
  have g' : ∀ z : U × Time, δ z.1 ≤ time z.2 → D.symm.symm z = z := fixD
  let E : U × unitInterval ≃ₜ U × unitInterval :=
    ⟨⟨T D, T D.symm, inv D fixD fixi, inv D.symm fixi g'⟩, Tc D, Tc D.symm⟩
  have prodE : ρ.prod interval = ofChartedSpace (collarModel (n + 1)) (U × unitInterval) := by
    have a := ofChartedSpace_prod (manifoldModel (n + 1)) (𝓡∂ 1) U unitInterval
    rw [ofChartedSpace_self ρ] at a
    exact a
  have sm : ∀ (G : U × Time ≃ₜ U × Time),
      ContMDiff (collarModel (n + 1)) (collarModel (n + 1)) ∞ G →
      (∀ z : U × Time, δ z.1 ≤ time z.2 → G z = z) →
      (∀ z : U × Time, δ z.1 ≤ time z.2 → G.symm z = z) →
      (ρ.prod interval).Smooth (ρ.prod interval) (T G) := by
    intro G Gs f g
    refine smooth_of_smoothOn_nhds fun z => ?_
    have tc : Continuous fun z : U × unitInterval => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    by_cases h : (z.2 : ℝ) < 3 / 4
    · refine ⟨{z | (z.2 : ℝ) < 3 / 4}, isOpen_Iio.preimage tc, h, ?_⟩
      rw [prodE]
      refine smoothOn_ofChartedSpace (isOpen_Iio.preimage tc) ?_
      have ι : ContMDiff (collarModel (n + 1)) (collarModel (n + 1)) ∞
          fun z : U × unitInterval => (z.1, atTime (z.2 : ℝ)) :=
        contMDiff_fst.prodMk (smooth_atTime.comp contMDiff_snd)
      have a : ContMDiff (collarModel (n + 1)) (collarModel (n + 1)) ∞
          fun z : U × unitInterval => G (z.1, atTime (z.2 : ℝ)) := Gs.comp ι
      have lt : MapsTo (fun z : U × unitInterval => time (G (z.1, atTime (z.2 : ℝ))).2)
          {z | (z.2 : ℝ) < 3 / 4} (Icc 0 1) := fun w _ =>
        ⟨time_nonneg _, bound G f g w⟩
      have b : ContMDiffOn (collarModel (n + 1)) (𝓡∂ 1) ∞
          (fun z : U × unitInterval => projIcc (0 : ℝ) 1 zero_le_one
            (time (G (z.1, atTime (z.2 : ℝ))).2)) {z | (z.2 : ℝ) < 3 / 4} :=
        (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
          (smooth_time.comp (contMDiff_snd.comp a)).contMDiffOn lt
      exact (contMDiff_fst.comp a).contMDiffOn.prodMk b
    · have o : IsOpen {z : U × unitInterval | 1 / 2 < (z.2 : ℝ)} := isOpen_Ioi.preimage tc
      refine ⟨_, o, show 1 / 2 < (z.2 : ℝ) by linarith, ?_⟩
      have i : (ρ.prod interval).SmoothOn (ρ.prod interval) id
          {z : U × unitInterval | 1 / 2 < (z.2 : ℝ)} := by
        refine Smooth.smoothOn ?_ _
        let _ := (ρ.prod interval).chartedSpace
        exact contMDiff_id
      refine SmoothOn.of_eqOn i fun w hw => ?_
      have hw' : 1 / 2 < (w.2 : ℝ) := hw
      have k : δ w.1 ≤ time (atTime (w.2 : ℝ)) := by
        rw [time_atTime_of_nonneg w.2.2.1]
        exact (δle _).trans (by linarith)
      change ((G (w.1, atTime (w.2 : ℝ))).1, projIcc (0 : ℝ) 1 zero_le_one
        (time (G (w.1, atTime (w.2 : ℝ))).2)) = w
      rw [f _ k]
      exact back w
  refine ⟨E, ?_, fun z => ⟨rfl, ?_⟩⟩
  · refine comap_eq_of_smooth E.isOpenEmbedding (sm D Ds fixD fixi) (g := E.symm)
      E.symm_apply_apply ?_
    exact Smooth.smoothOn (sm D.symm Di fixi g') _
  · change ((projIcc (0 : ℝ) 1 zero_le_one (time (D (z.1, atTime (z.2 : ℝ))).2)) : ℝ) = _
    rw [projIcc_of_mem zero_le_one ⟨time_nonneg _, bound D fixD fixi z⟩]

end Collar

section Straighten

variable {n : ℕ} {U : Type*} [MetricSpace U]

theorem exists_straighten_zero [SigmaCompactSpace U]
    (ρ : DiffStructure (manifoldModel (n + 1)) U)
    (Θ : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) (U × unitInterval))
    (H : U × unitInterval ≃ₜ U × unitInterval) (hH : Θ.comap H H.isOpenEmbedding = ρ.prod interval)
    (H0 : ∀ x : U, H (x, 0) = (x, 0)) (H1 : ∀ z, (H z).2 = 1 ↔ z.2 = 1)
    (A : Opens (U × unitInterval)) (A0 : ∀ x : U, (x, (0 : unitInterval)) ∈ A)
    (eA : Θ.restrict A = (ρ.prod interval).restrict A)
    (ε : U → ℝ) (εc : Continuous ε) (ε0 : ∀ x, 0 < ε x) :
    ∃ E : U × unitInterval ≃ₜ U × unitInterval,
      (ρ.prod interval).comap E E.isOpenEmbedding = ρ.prod interval ∧
      (∀ z : U × unitInterval, 1 / 4 ≤ (z.2 : ℝ) → E z = z) ∧
      (∀ x : U, ∀ᶠ z in 𝓝 (x, (0 : unitInterval)), H (E z) = z) ∧
      ∀ z, dist (E z).1 z.1 < ε (E z).1 / 8 ∧ dist ((E z).2 : ℝ) z.2 < ε (E z).1 / 8 := by
  let _ := ρ.chartedSpace
  have := ρ.isManifold
  have tv : Continuous fun z : U × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  let O : Set (U × unitInterval) := A ∩ H ⁻¹' A ∩ {z | (z.2 : ℝ) < 1}
  have Oo : IsOpen O := (A.isOpen.inter (A.isOpen.preimage H.continuous)).inter
    (isOpen_Iio.preimage tv)
  have O0 : ∀ x : U, (x, (0 : unitInterval)) ∈ O := fun x =>
    ⟨⟨A0 x, by
      change H (x, 0) ∈ A
      rw [H0]
      exact A0 x⟩, show ((0 : unitInterval) : ℝ) < 1 by norm_num⟩
  have HO : (ρ.prod interval).SmoothOn (ρ.prod interval) H O := by
    have a : (ρ.prod interval).SmoothOn Θ H O := by
      have s := Θ.smooth_comap H.isOpenEmbedding
      rw [hH] at s
      exact Smooth.smoothOn s _
    have b : Θ.SmoothOn (ρ.prod interval) id A := smoothOn_id_of_restrict_eq eA
    exact SmoothOn.trans (f := H) (g := id) a b fun z hz => hz.1.2
  have Hi : (ρ.prod interval).SmoothOn (ρ.prod interval) H.symm (H '' O) := by
    have a : (ρ.prod interval).SmoothOn Θ id A := smoothOn_id_of_restrict_eq eA.symm
    have b : Θ.SmoothOn (ρ.prod interval) H.symm univ := by
      cases isEmpty_or_nonempty (U × unitInterval) with
      | inl h =>
        let _ := Θ.chartedSpace
        let _ := (ρ.prod interval).chartedSpace
        intro x
        exact (h.false x).elim
      | inr h =>
        have k := Θ.smoothOn_invFun_comap H.isOpenEmbedding
        rw [hH, H.surjective.range_eq] at k
        have e : invFun H = H.symm := by
          funext y
          refine H.injective ?_
          rw [H.apply_symm_apply]
          exact invFun_eq (H.surjective y)
        rwa [e] at k
    refine SmoothOn.trans (a.restrictSet ?_) b (mapsTo_univ _ _)
    rintro _ ⟨z, hz, rfl⟩
    exact hz.1.2
  have HOo : IsOpen (H '' O) := H.isOpenMap _ Oo
  have prodE : ρ.prod interval = ofChartedSpace (collarModel (n + 1)) (U × unitInterval) := by
    have a := ofChartedSpace_prod (manifoldModel (n + 1)) (𝓡∂ 1) U unitInterval
    rw [ofChartedSpace_self ρ] at a
    exact a
  have cH : ContMDiffOn (collarModel (n + 1)) (collarModel (n + 1)) ∞ H O := by
    rw [prodE] at HO
    exact contMDiffOn_of_smoothOn_ofChartedSpace Oo HO
  have cHi : ContMDiffOn (collarModel (n + 1)) (collarModel (n + 1)) ∞ H.symm (H '' O) := by
    rw [prodE] at Hi
    exact contMDiffOn_of_smoothOn_ofChartedSpace HOo Hi
  let ι : U × unitInterval → U × Time := fun z => (z.1, atTime (z.2 : ℝ))
  let p : U × Time → U × unitInterval := fun z => (z.1, projIcc (0 : ℝ) 1 zero_le_one (time z.2))
  have ιs : ContMDiff (collarModel (n + 1)) (collarModel (n + 1)) ∞ ι :=
    contMDiff_fst.prodMk (smooth_atTime.comp contMDiff_snd)
  have tl : Continuous fun z : U × Time => time z.2 := continuous_time'.comp continuous_snd
  have ps : ContMDiffOn (collarModel (n + 1)) (collarModel (n + 1)) ∞ p {z | time z.2 < 1} := by
    refine contMDiff_fst.contMDiffOn.prodMk ?_
    exact (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
      (smooth_time.comp contMDiff_snd).contMDiffOn fun z hz => ⟨time_nonneg _, le_of_lt hz⟩
  have pι : ∀ z, p (ι z) = z := by
    intro z
    refine Prod.ext rfl ?_
    change projIcc (0 : ℝ) 1 zero_le_one (time (atTime (z.2 : ℝ))) = z.2
    rw [time_atTime_of_nonneg z.2.2.1, projIcc_val]
  have ιp : ∀ z : U × Time, time z.2 ≤ 1 → ι (p z) = z := by
    intro z hz
    refine Prod.ext rfl ?_
    change atTime ((projIcc (0 : ℝ) 1 zero_le_one (time z.2)) : ℝ) = z.2
    rw [projIcc_of_mem zero_le_one ⟨time_nonneg _, hz⟩]
    exact atTime_time _
  have tι : ∀ z : U × unitInterval, time (ι z).2 = z.2 := fun z =>
    time_atTime_of_nonneg z.2.2.1
  have pc : Continuous p := continuous_fst.prodMk (continuous_projIcc.comp tl)
  have ιc : Continuous ι := continuous_fst.prodMk (continuous_atTime.comp tv)
  let S : Set (U × Time) := {z | time z.2 < 1} ∩ p ⁻¹' O
  have So : IsOpen S := (isOpen_Iio.preimage tl).inter (Oo.preimage pc)
  let T : Set (U × Time) := {z | time z.2 < 1} ∩ p ⁻¹' (H '' O)
  have To : IsOpen T := (isOpen_Iio.preimage tl).inter (HOo.preimage pc)
  have Hlt : ∀ z ∈ O, ((H z).2 : ℝ) < 1 := by
    intro z hz
    refine lt_of_le_of_ne (H z).2.2.2 fun h => ?_
    have zt : (z.2 : ℝ) < 1 := hz.2
    have h1 : z.2 = 1 := (H1 z).1 (Subtype.ext h)
    rw [h1, Set.Icc.coe_one] at zt
    exact lt_irrefl _ zt
  have zt : ∀ x : U, ι (x, 0) = (x, atTime 0) := fun x => rfl
  have pz : ∀ x : U, p (x, atTime 0) = (x, 0) := fun x => pι (x, 0)
  let k : CollarEmbedding (n + 1) U :=
    { toFun := fun z => ι (H (p z))
      invFun := fun w => ι (H.symm (p w))
      source := S
      target := T
      map_source' := fun z hz => by
        refine ⟨?_, ?_⟩
        · change time (ι (H (p z))).2 < 1
          rw [tι]
          exact Hlt _ hz.2
        · change p (ι (H (p z))) ∈ H '' O
          rw [pι]
          exact mem_image_of_mem H hz.2
      map_target' := fun w hw => by
        obtain ⟨y, hy, e⟩ := hw.2
        have s : H.symm (p w) = y := by rw [← e, H.symm_apply_apply]
        refine ⟨?_, ?_⟩
        · change time (ι (H.symm (p w))).2 < 1
          rw [tι, s]
          exact hy.2
        · change p (ι (H.symm (p w))) ∈ O
          rw [pι, s]
          exact hy
      left_inv' := fun z hz => by
        rw [pι, H.symm_apply_apply]
        exact ιp z (le_of_lt hz.1)
      right_inv' := fun w hw => by
        rw [pι, H.apply_symm_apply]
        exact ιp w (le_of_lt hw.1)
      open_source := So
      open_target := To
      contMDiffOn_toFun :=
        ιs.comp_contMDiffOn (cH.comp (ps.mono inter_subset_left) fun z hz => hz.2)
      contMDiffOn_invFun :=
        ιs.comp_contMDiffOn (cHi.comp (ps.mono inter_subset_left) fun z hz => hz.2)
      zero_mem := fun x => by
        refine ⟨?_, ?_⟩
        · change time (atTime 0) < 1
          rw [time_atTime_of_nonneg le_rfl]
          exact one_pos
        · change p (x, atTime 0) ∈ O
          rw [pz]
          exact O0 x
      map_zero := fun x => by
        rw [pz, H0, zt] }
  let N : Set ((U × Time) × (U × Time)) :=
    {q | dist q.1.1 q.2.1 < ε q.2.1 / 8 ∧ dist (time q.1.2) (time q.2.2) < ε q.2.1 / 8}
  have No : IsOpen N := by
    have a : Continuous fun q : (U × Time) × (U × Time) => ε q.2.1 / 8 :=
      (εc.comp (continuous_fst.comp continuous_snd)).div_const 8
    refine (isOpen_lt ?_ a).inter (isOpen_lt ?_ a)
    · exact (continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd)
    · exact (tl.comp continuous_fst).dist (tl.comp continuous_snd)
  have Nd : ∀ z, (z, z) ∈ N := fun z => by
    have a := ε0 z.1
    constructor
    · change dist z.1 z.1 < ε z.1 / 8
      rw [dist_self]
      linarith
    · change dist (time z.2) (time z.2) < ε z.1 / 8
      rw [dist_self]
      linarith
  obtain ⟨Φ, W, Wo, W0, Wk, far, near, -, -⟩ := exists_collar_isotopy k (C := ∅) isClosed_empty
    (O := ∅) isOpen_empty (fun x hx => hx.elim) (fun z hz => hz.elim) No Nd
    (δ := fun _ => 1 / 4) continuous_const (fun _ => by norm_num) (B := ∅) (fun x hx => hx.elim)
  set D := Φ.slice 1 with hD
  have Dfar : ∀ z : U × Time, (1 : ℝ) / 4 ≤ time z.2 → D z = z := fun z hz => by
    change (Φ.toDiffeomorph (1, z)).2 = z
    rw [far 1 z hz]
  have Dfar' : ∀ z : U × Time, (1 : ℝ) / 4 ≤ time z.2 → D.symm z = z := fun z hz =>
    D.toEquiv.symm_apply_eq.2 (Dfar z hz).symm
  have D0 : ∀ x : U, D (x, atTime 0) = (x, atTime 0) := fun x => by
    have h := (Wk _ (W0 x)).2
    change D (x, atTime 0) = ι (H (p (x, atTime 0))) at h
    rw [pz, H0, zt] at h
    exact h
  obtain ⟨E, Es, Ev⟩ := exists_transport ρ (fun _ => 1 / 4) (fun _ => le_rfl)
    D.symm.toHomeomorph D.symm.contMDiff D.contMDiff Dfar'
  have ιE : ∀ z, ι (E z) = D.symm (ι z) := by
    intro z
    obtain ⟨a, b⟩ := Ev z
    refine Prod.ext a ?_
    change atTime ((E z).2 : ℝ) = (D.symm (ι z)).2
    rw [b]
    exact atTime_time _
  refine ⟨E, Es, fun z hz => ?_, fun x => ?_, fun z => ?_⟩
  · have e : ι (E z) = ι z := by
      rw [ιE]
      refine Dfar' _ ?_
      rw [tι]
      exact hz
    rw [← pι (E z), e, pι]
  · have c : Continuous fun z => D.symm (ι z) := D.symm.continuous.comp ιc
    have at0 : D.symm (ι (x, 0)) = (x, atTime 0) :=
      D.toEquiv.symm_apply_eq.2 ((zt x).trans (D0 x).symm)
    have m : ∀ᶠ z in 𝓝 (x, (0 : unitInterval)), D.symm (ι z) ∈ W ∩ S := by
      refine c.continuousAt.preimage_mem_nhds ((Wo.inter So).mem_nhds ?_)
      rw [at0]
      exact ⟨W0 x, k.zero_mem x⟩
    filter_upwards [m] with z hz
    have h := (Wk _ hz.1).2
    change D (D.symm (ι z)) = ι (H (p (D.symm (ι z)))) at h
    rw [D.apply_symm_apply, ← ιE, pι] at h
    have q := congrArg p h
    rw [pι, pι] at q
    exact q.symm
  · have h := near 1 (D.symm (ι z))
    change (D (D.symm (ι z)), D.symm (ι z)) ∈ N at h
    rw [D.apply_symm_apply, ← ιE] at h
    obtain ⟨h1, h2⟩ := h
    change dist z.1 (E z).1 < ε (E z).1 / 8 at h1
    change dist (time (ι z).2) (time (ι (E z)).2) < ε (E z).1 / 8 at h2
    rw [tι, tι] at h2
    rw [dist_comm] at h1 h2
    exact ⟨h1, h2⟩

end Straighten

section Ends

variable {n : ℕ} {U : Type*} [MetricSpace U]

theorem exists_straighten [SigmaCompactSpace U]
    (ρ τ : DiffStructure (manifoldModel (n + 1)) U)
    (Θ : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) (U × unitInterval))
    (H : U × unitInterval ≃ₜ U × unitInterval) (hH : Θ.comap H H.isOpenEmbedding = ρ.prod interval)
    (H0 : ∀ x : U, H (x, 0) = (x, 0)) (H00 : ∀ z, (H z).2 = 0 ↔ z.2 = 0)
    (H1 : ∀ z, (H z).2 = 1 ↔ z.2 = 1)
    (κ : U ≃ₜ U) (Hκ : ∀ x : U, H (x, 1) = (κ x, 1))
    (hκ : τ.comap κ κ.isOpenEmbedding = ρ)
    (A : Opens (U × unitInterval)) (A0 : ∀ x : U, (x, (0 : unitInterval)) ∈ A)
    (eA : Θ.restrict A = (ρ.prod interval).restrict A)
    (C : Opens (U × unitInterval)) (C1 : ∀ x : U, (x, (1 : unitInterval)) ∈ C)
    (eC : Θ.restrict C = (τ.prod interval).restrict C)
    (ε : U → ℝ) (εc : Continuous ε) (ε0 : ∀ x, 0 < ε x)
    (εL : ∀ x y, ε x ≤ ε y + dist x y) (Hε : ∀ z, dist (H z) z < ε z.1) :
    ∃ H' : U × unitInterval ≃ₜ U × unitInterval,
      Θ.comap H' H'.isOpenEmbedding = ρ.prod interval ∧
      (∀ x : U, ∀ᶠ z in 𝓝 (x, (0 : unitInterval)), H' z = z) ∧
      (∀ x : U, ∀ᶠ z in 𝓝 (x, (1 : unitInterval)), H' z = (κ z.1, z.2)) ∧
      ∀ z, dist (H' z) z < 2 * ε z.1 := by
  obtain ⟨E0, s0, far0, near0, small0⟩ :=
    exists_straighten_zero ρ Θ H hH H0 H1 A A0 eA ε εc ε0
  let R : U × unitInterval ≃ₜ U × unitInterval :=
    (Homeomorph.refl U).prodCongr unitInterval.symmHomeomorph
  have RR : ∀ z, R (R z) = z := fun z => Prod.ext rfl (unitInterval.symm_symm z.2)
  have Rv : ∀ z, R z = (z.1, unitInterval.symm z.2) := fun _ => rfl
  have Rprod : ∀ σ : DiffStructure (manifoldModel (n + 1)) U,
      (σ.prod interval).comap R R.isOpenEmbedding = σ.prod interval := by
    intro σ
    have a := comap_prod σ interval IsOpenEmbedding.id isOpenEmbedding_symm_interval
    rw [DiffStructure.comap_id, interval_comap_symm] at a
    exact a
  set K : U × unitInterval ≃ₜ U × unitInterval := κ.prodCongr (Homeomorph.refl unitInterval) with hK
  have Kv : ∀ z, K z = (κ z.1, z.2) := fun _ => rfl
  have Kprod : (τ.prod interval).comap K K.isOpenEmbedding = ρ.prod interval := by
    have a := comap_prod τ interval κ.isOpenEmbedding IsOpenEmbedding.id
    rw [DiffStructure.comap_id, hκ] at a
    exact a
  set G : U × unitInterval ≃ₜ U × unitInterval := R.trans K with hG
  have Gv : ∀ z, G z = K (R z) := fun _ => rfl
  set Θ1 := Θ.comap G G.isOpenEmbedding with hΘ1
  set H1' : U × unitInterval ≃ₜ U × unitInterval := ((R.trans H).trans K.symm).trans R with hH1
  have H1v : ∀ z, H1' z = R (K.symm (H (R z))) := fun _ => rfl
  have GH : ∀ z, G (H1' z) = H (R z) := by
    intro z
    rw [Gv, H1v, RR, K.apply_symm_apply]
  have cat1 : Θ1.comap H1' H1'.isOpenEmbedding = ρ.prod interval := by
    have a : (Θ.comap H H.isOpenEmbedding).comap R R.isOpenEmbedding = ρ.prod interval := by
      rw [hH]
      exact Rprod ρ
    rw [hΘ1, comap_comp]
    rw [comap_comp] at a
    have e : (G : U × unitInterval → U × unitInterval) ∘ H1' = H ∘ R := funext GH
    simp only [e]
    exact a
  have H10 : ∀ x : U, H1' (x, 0) = (x, 0) := by
    intro x
    rw [H1v, Rv (x, 0), unitInterval.symm_zero, Hκ]
    have k : K.symm (κ x, 1) = (x, 1) := by
      apply K.injective
      rw [K.apply_symm_apply, Kv]
    rw [k, Rv, unitInterval.symm_one]
  have H11 : ∀ z, (H1' z).2 = 1 ↔ z.2 = 1 := by
    intro z
    have e : (H1' z).2 = unitInterval.symm (H (R z)).2 := rfl
    rw [e, unitInterval.symm_eq_one, H00, Rv]
    exact unitInterval.symm_eq_zero
  set A1 : Opens (U × unitInterval) := ⟨G ⁻¹' C, C.isOpen.preimage G.continuous⟩ with hA1
  have A10 : ∀ x : U, (x, (0 : unitInterval)) ∈ A1 := by
    intro x
    change K (R (x, 0)) ∈ C
    rw [Rv, unitInterval.symm_zero, Kv]
    exact C1 (κ x)
  have eA1 : Θ1.restrict A1 = (ρ.prod interval).restrict A1 := by
    have v : IsOpenEmbedding (Subtype.val : A1 → U × unitInterval) :=
      A1.isOpen.isOpenEmbedding_subtypeVal
    have q : (τ.prod interval).comap G G.isOpenEmbedding = ρ.prod interval := by
      have a : ((τ.prod interval).comap K K.isOpenEmbedding).comap R R.isOpenEmbedding
          = ρ.prod interval := by
        rw [Kprod]
        exact Rprod ρ
      rw [comap_comp] at a
      exact a
    change Θ1.comap _ v = (ρ.prod interval).comap _ v
    rw [← q, hΘ1, comap_comp, comap_comp]
    exact comap_eq_of_eq_restrict eC _ fun w => w.2
  obtain ⟨E1, s1, far1, near1, small1⟩ :=
    exists_straighten_zero ρ Θ1 H1' cat1 H10 H11 A1 A10 eA1 ε εc ε0
  set F : U × unitInterval ≃ₜ U × unitInterval := (R.trans E1).trans R with hF
  have Fv : ∀ z, F z = R (E1 (R z)) := fun _ => rfl
  have sF : (ρ.prod interval).comap F F.isOpenEmbedding = ρ.prod interval := by
    have a : ((((ρ.prod interval).comap R R.isOpenEmbedding).comap E1 E1.isOpenEmbedding).comap R
        R.isOpenEmbedding) = ρ.prod interval := by
      rw [Rprod, s1, Rprod]
    rw [comap_comp, comap_comp] at a
    exact a
  have tv : Continuous fun z : U × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have Ffix : ∀ z : U × unitInterval, (z.2 : ℝ) ≤ 3 / 4 → F z = z := by
    intro z hz
    rw [Fv, far1 (R z), RR]
    change 1 / 4 ≤ (unitInterval.symm z.2 : ℝ)
    rw [unitInterval.coe_symm_eq]
    linarith
  have Fhigh : ∀ z : U × unitInterval, 3 / 4 < (z.2 : ℝ) → 3 / 4 < ((F z).2 : ℝ) := by
    intro z hz
    by_contra h
    have a := Ffix (F z) (not_lt.1 h)
    have b := F.injective a
    rw [b] at h
    exact h hz
  set H' : U × unitInterval ≃ₜ U × unitInterval := (F.trans E0).trans H with hH'
  have H'v : ∀ z, H' z = H (E0 (F z)) := fun _ => rfl
  refine ⟨H', ?_, fun x => ?_, fun x => ?_, fun z => ?_⟩
  · have a : (((Θ.comap H H.isOpenEmbedding).comap E0 E0.isOpenEmbedding).comap F
        F.isOpenEmbedding) = ρ.prod interval := by
      rw [hH, s0, sF]
    rw [comap_comp, comap_comp] at a
    exact a
  · have low : ∀ᶠ z in 𝓝 (x, (0 : unitInterval)), (z.2 : ℝ) < 3 / 4 := by
      refine tv.continuousAt.eventually_lt_const ?_
      change ((0 : unitInterval) : ℝ) < 3 / 4
      norm_num
    filter_upwards [low, near0 x] with z h1 h2
    rw [H'v, Ffix z h1.le]
    exact h2
  · have high : ∀ᶠ z in 𝓝 (x, (1 : unitInterval)), 3 / 4 < (z.2 : ℝ) := by
      refine tv.continuousAt.eventually_const_lt ?_
      change 3 / 4 < ((1 : unitInterval) : ℝ)
      norm_num
    have R1 : R (x, 1) = (x, 0) := by rw [Rv, unitInterval.symm_one]
    have m : ∀ᶠ z in 𝓝 (x, (1 : unitInterval)), H1' (E1 (R z)) = R z := by
      have c : Tendsto R (𝓝 (x, (1 : unitInterval))) (𝓝 (x, 0)) := R1 ▸ R.continuous.tendsto _
      exact c.eventually (near1 x)
    filter_upwards [high, m] with z h1 h2
    have e0 : E0 (F z) = F z := far0 _ (by linarith [Fhigh z h1])
    rw [H'v, e0, Fv]
    have h3 := congrArg G h2
    rw [GH, Gv (R z), RR] at h3
    rw [h3, Kv]
  · set w := F z with hw
    set v := E0 w with hv
    have d1 : dist w.1 z.1 < ε w.1 / 8 ∧ dist (w.2 : ℝ) z.2 < ε w.1 / 8 := by
      obtain ⟨a, b⟩ := small1 (R z)
      refine ⟨a, ?_⟩
      have e : dist (w.2 : ℝ) z.2 = dist ((E1 (R z)).2 : ℝ) (R z).2 := by
        rw [hw, Fv]
        change dist (unitInterval.symm (E1 (R z)).2 : ℝ) z.2
          = dist ((E1 (R z)).2 : ℝ) (unitInterval.symm z.2 : ℝ)
        rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, Real.dist_eq, Real.dist_eq,
          abs_sub_comm]
        congr 1
        ring
      rw [e]
      exact b
    have d2 : dist v w < ε v.1 / 8 := max_lt (small0 w).1 (small0 w).2
    have d3 : dist (H v) v < ε v.1 := Hε v
    have d1' : dist w z < ε w.1 / 8 := max_lt d1.1 d1.2
    have e1 := εL w.1 z.1
    have e2 := εL v.1 w.1
    have f1 : dist v.1 w.1 ≤ dist v w := le_max_left _ _
    have f2 : dist w.1 z.1 ≤ dist w z := le_max_left _ _
    have t1 := dist_triangle (H v) v z
    have t2 := dist_triangle v w z
    rw [H'v, ← hw, ← hv]
    have p := ε0 z.1
    linarith

end Ends

section Extend

variable {U : Type*} [TopologicalSpace U]

theorem exists_extend_interval (H : U × unitInterval ≃ₜ U × unitInterval) (κ : U ≃ₜ U)
    (near0 : ∀ x : U, ∀ᶠ z in 𝓝 (x, (0 : unitInterval)), H z = z)
    (near1 : ∀ x : U, ∀ᶠ z in 𝓝 (x, (1 : unitInterval)), H z = (κ z.1, z.2)) :
    ∃ φ : U × ℝ ≃ₜ U × ℝ, (∀ u r, r ≤ 0 → φ (u, r) = (u, r)) ∧
      (∀ u r, 1 ≤ r → φ (u, r) = (κ u, r)) ∧
      ∀ u (t : unitInterval), φ (u, (t : ℝ)) = ((H (u, t)).1, ((H (u, t)).2 : ℝ)) := by
  have H0 : ∀ x, H (x, 0) = (x, 0) := fun x => (near0 x).self_of_nhds
  have H1 : ∀ x, H (x, 1) = (κ x, 1) := fun x => (near1 x).self_of_nhds
  have s0 : ∀ x : U, ∀ᶠ z in 𝓝 (x, (0 : unitInterval)), H.symm z = z := by
    intro x
    have a : H.symm (x, 0) = (x, 0) := H.symm_apply_eq.2 (H0 x).symm
    have c : Tendsto H.symm (𝓝 (x, (0 : unitInterval))) (𝓝 (x, 0)) := by
      have q := H.symm.continuous.tendsto (x, (0 : unitInterval))
      rwa [a] at q
    filter_upwards [c.eventually (near0 x)] with z hz
    rw [H.apply_symm_apply] at hz
    exact hz.symm
  have s1 : ∀ x : U, ∀ᶠ z in 𝓝 (x, (1 : unitInterval)), H.symm z = (κ.symm z.1, z.2) := by
    intro x
    have a : H.symm (x, 1) = (κ.symm x, 1) := by
      refine H.symm_apply_eq.2 ?_
      rw [H1, κ.apply_symm_apply]
    have c : Tendsto H.symm (𝓝 (x, (1 : unitInterval))) (𝓝 (κ.symm x, 1)) := by
      have q := H.symm.continuous.tendsto (x, (1 : unitInterval))
      rwa [a] at q
    filter_upwards [c.eventually (near1 (κ.symm x))] with z hz
    rw [H.apply_symm_apply] at hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    change z.1 = κ (H.symm z).1 at h1
    change z.2 = (H.symm z).2 at h2
    refine Prod.ext ?_ h2.symm
    change (H.symm z).1 = κ.symm z.1
    rw [h1, κ.symm_apply_apply]
  have mid : ∀ G : U × unitInterval ≃ₜ U × unitInterval, (∀ x, G.symm (x, 0) = (x, 0)) →
      (∀ x, ∃ y, G.symm (x, 1) = (y, 1)) → ∀ z : U × unitInterval, 0 < (z.2 : ℝ) →
      (z.2 : ℝ) < 1 → 0 < ((G z).2 : ℝ) ∧ ((G z).2 : ℝ) < 1 := by
    intro G g0 g1 z a b
    constructor
    · refine lt_of_le_of_ne (G z).2.2.1 fun h => ?_
      have e : G z = ((G z).1, 0) := Prod.ext rfl (Subtype.ext h.symm)
      have k := congrArg G.symm e
      rw [G.symm_apply_apply, g0] at k
      have : (z.2 : ℝ) = 0 := by
        rw [congrArg Prod.snd k]
        rfl
      linarith
    · refine lt_of_le_of_ne (G z).2.2.2 fun h => ?_
      have e : G z = ((G z).1, 1) := Prod.ext rfl (Subtype.ext h)
      have k := congrArg G.symm e
      rw [G.symm_apply_apply] at k
      obtain ⟨y, hy⟩ := g1 (G z).1
      rw [hy] at k
      have : (z.2 : ℝ) = 1 := by
        rw [congrArg Prod.snd k]
        rfl
      linarith
  let F : (U × unitInterval → U × unitInterval) → (U → U) → U × ℝ → U × ℝ := fun G k y =>
    if y.2 ≤ 0 then y else if 1 ≤ y.2 then (k y.1, y.2)
    else ((G (y.1, projIcc (0 : ℝ) 1 zero_le_one y.2)).1,
      ((G (y.1, projIcc (0 : ℝ) 1 zero_le_one y.2)).2 : ℝ))
  have F0 : ∀ G k u r, r ≤ 0 → F G k (u, r) = (u, r) := fun G k u r h => ite_eq_left h
  have F1 : ∀ G k u r, 1 ≤ r → F G k (u, r) = (k u, r) := fun G k u r h => by
    change ite _ _ _ = _
    rw [ite_eq_right (show ¬ r ≤ 0 by linarith), ite_eq_left h]
  have Fm : ∀ G k u (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      F G k (u, (t : ℝ)) = ((G (u, t)).1, ((G (u, t)).2 : ℝ)) := by
    intro G k u t a b
    change ite _ _ _ = _
    rw [ite_eq_right (not_le.2 a), ite_eq_right (not_le.2 b), projIcc_val]
  have pc : Continuous fun y : U × ℝ => (y.1, projIcc (0 : ℝ) 1 zero_le_one y.2) :=
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  have Fc : ∀ (G : U × unitInterval → U × unitInterval) (k : U → U), Continuous G →
      Continuous k → (∀ x, ∀ᶠ z in 𝓝 (x, (0 : unitInterval)), G z = z) →
      (∀ x, ∀ᶠ z in 𝓝 (x, (1 : unitInterval)), G z = (k z.1, z.2)) → Continuous (F G k) := by
    intro G k Gc kc n0 n1
    refine continuous_iff_continuousAt.2 fun y => ?_
    have cm : Continuous fun w : U × ℝ => ((G (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2)).1,
        ((G (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2)).2 : ℝ)) :=
      (continuous_fst.comp (Gc.comp pc)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (Gc.comp pc)))
    have rc : ContinuousAt (fun w : U × ℝ => w.2) y := continuous_snd.continuousAt
    rcases lt_trichotomy y.2 0 with h | h | h
    · refine continuousAt_id.congr ?_
      filter_upwards [rc.eventually_lt_const h] with w hw
      exact (ite_eq_left hw.le).symm
    · have p : projIcc (0 : ℝ) 1 zero_le_one y.2 = 0 := by rw [h, projIcc_left]; rfl
      have m : ∀ᶠ w in 𝓝 y, G (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2)
          = (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2) := by
        have t : Tendsto (fun w : U × ℝ => (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2)) (𝓝 y)
            (𝓝 (y.1, 0)) := p ▸ pc.tendsto y
        exact t.eventually (n0 y.1)
      refine continuousAt_id.congr ?_
      filter_upwards [m, rc.eventually_lt_const (show y.2 < 1 by rw [h]; exact one_pos)] with w hw h1
      change w = ite _ _ _
      split_ifs with a b
      · rfl
      · exact absurd h1 (not_lt.2 b)
      · rw [hw]
        refine Prod.ext rfl ?_
        change w.2 = ((projIcc (0 : ℝ) 1 zero_le_one w.2) : ℝ)
        rw [projIcc_of_mem zero_le_one ⟨le_of_lt (not_le.1 a), h1.le⟩]
    rcases lt_trichotomy y.2 1 with h' | h' | h'
    · refine cm.continuousAt.congr ?_
      filter_upwards [rc.eventually_const_lt h, rc.eventually_lt_const h'] with w a b
      change _ = ite _ _ _
      rw [ite_eq_right (not_le.2 a), ite_eq_right (not_le.2 b)]
    · have p : projIcc (0 : ℝ) 1 zero_le_one y.2 = 1 := by rw [h', projIcc_right]; rfl
      have m : ∀ᶠ w in 𝓝 y, G (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2)
          = (k w.1, projIcc (0 : ℝ) 1 zero_le_one w.2) := by
        have t : Tendsto (fun w : U × ℝ => (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2)) (𝓝 y)
            (𝓝 (y.1, 1)) := p ▸ pc.tendsto y
        exact t.eventually (n1 y.1)
      have c : Continuous fun w : U × ℝ => (k w.1, w.2) :=
        (kc.comp continuous_fst).prodMk continuous_snd
      refine c.continuousAt.congr ?_
      filter_upwards [m, rc.eventually_const_lt h] with w hw h1
      change _ = ite _ _ _
      rw [ite_eq_right (not_le.2 h1)]
      split_ifs with b
      · rfl
      · rw [hw]
        refine Prod.ext rfl ?_
        change w.2 = ((projIcc (0 : ℝ) 1 zero_le_one w.2) : ℝ)
        rw [projIcc_of_mem zero_le_one ⟨h1.le, le_of_lt (not_le.1 b)⟩]
    · have c : Continuous fun w : U × ℝ => (k w.1, w.2) :=
        (kc.comp continuous_fst).prodMk continuous_snd
      refine c.continuousAt.congr ?_
      filter_upwards [rc.eventually_const_lt h'] with w hw
      exact (F1 G k w.1 w.2 hw.le).symm
  have inv : ∀ (G G' : U × unitInterval ≃ₜ U × unitInterval) (k k' : U → U),
      (∀ z, G' (G z) = z) → (∀ x, k' (k x) = x) →
      (∀ z : U × unitInterval, 0 < (z.2 : ℝ) → (z.2 : ℝ) < 1 →
        0 < ((G z).2 : ℝ) ∧ ((G z).2 : ℝ) < 1) → ∀ y, F G' k' (F G k y) = y := by
    intro G G' k k' gi ki lv y
    obtain ⟨u, r⟩ := y
    by_cases a : r ≤ 0
    · rw [F0 G k u r a, F0 G' k' u r a]
    by_cases b : 1 ≤ r
    · rw [F1 G k u r b, F1 G' k' _ r b, ki]
    set t : unitInterval := ⟨r, le_of_lt (not_le.1 a), le_of_lt (not_le.1 b)⟩ with ht
    have rt : r = (t : ℝ) := rfl
    obtain ⟨p, q⟩ := lv (u, t) (not_le.1 a) (not_le.1 b)
    rw [rt, Fm G k u t (not_le.1 a) (not_le.1 b), Fm G' k' _ _ p q, gi]
  have m1 := mid H (fun x => H.symm_apply_eq.2 (H0 x).symm)
    (fun x => ⟨κ.symm x, (s1 x).self_of_nhds⟩)
  have m2 := mid H.symm (fun x => H0 x) (fun x => ⟨κ x, H1 x⟩)
  refine ⟨⟨⟨F H κ, F H.symm κ.symm,
      inv H H.symm κ κ.symm H.symm_apply_apply κ.symm_apply_apply m1,
      inv H.symm H κ.symm κ H.apply_symm_apply κ.apply_symm_apply m2⟩,
      Fc H κ H.continuous κ.continuous near0 near1,
      Fc H.symm κ.symm H.symm.continuous κ.symm.continuous s0 s1⟩,
    fun u r h => F0 H κ u r h, fun u r h => F1 H κ u r h, fun u t => ?_⟩
  change F H κ (u, (t : ℝ)) = _
  rcases t.2.1.lt_or_eq with a | a
  swap
  · have e : t = 0 := Subtype.ext a.symm
    rw [e, H0, Set.Icc.coe_zero, F0 H κ u 0 le_rfl]
  rcases t.2.2.lt_or_eq with b | b
  · exact Fm H κ u t a b
  · have e : t = 1 := Subtype.ext b
    rw [e, H1, Set.Icc.coe_one, F1 H κ u 1 le_rfl]

end Extend

section Main

variable {n : ℕ} {K : Type*} [MetricSpace K] [SecondCountableTopology K] [LocallyCompactSpace K]

theorem product_structure_of_standard (hn : 4 ≤ n)
    (std : ∀ Φ : DiffStructure (lineModel (n + 1)) (K × ℝ),
      ∃ σ : DiffStructure (manifoldModel (n + 1)) K,
        ∃ Γ : Φ.Concordance (σ.prod lineStructure), Γ.IsConditioned)
    (hbd : 6 ≤ n + 1 ∨ ∀ σ : DiffStructure (manifoldModel (n + 1)) K, σ.boundary = ∅)
    (Φ : DiffStructure (lineModel (n + 1)) (K × ℝ)) (U : Opens K)
    (ρ : DiffStructure (manifoldModel (n + 1)) U)
    (hρ : Φ.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ.prod lineStructure) :
    ∃ σ : DiffStructure (manifoldModel (n + 1)) K, σ.restrict U = ρ ∧
      ∃ Γ : Φ.Concordance (σ.prod lineStructure),
        Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ) := by
  obtain ⟨σ₀, Γs, -⟩ := std Φ
  have vU : IsOpenEmbedding (Subtype.val : U → K) := U.isOpen.isOpenEmbedding_subtypeVal
  have jo : IsOpenEmbedding (Prod.map (Subtype.val : U → K) (id : ℝ → ℝ)) :=
    vU.prodMap IsOpenEmbedding.id
  let μ : ModelEquiv (lineModel (n + 1)) (manifoldModel (n + 2)) :=
    ⟨snocHalf n, snocModel n, snoc_model n⟩
  set Φ4 := Φ.changeModel μ with hΦ4
  set Ψ := μ.prodRight (𝓡∂ 1) with hΨ
  set Γ4 := Γs.total.changeModel Ψ with hΓ4
  let _ : ChartedSpace (ManifoldHalfSpace (n + 2)) (K × ℝ) := Φ4.chartedSpace
  have Γc : Γ4.HasProductCorners ((manifoldModel (n + 2)).boundary (K × ℝ))
      interval.boundary := by
    have b : (manifoldModel (n + 2)).boundary (K × ℝ) = Φ.boundary :=
      boundary_changeModel Φ μ
    rw [b]
    exact hasProductCorners_changeModel Γs.corners μ Ψ fun _ => rfl
  have Γ0 : Φ4.IsSliceOf Γ4 0 := Γs.slice_zero.changeModel μ Ψ
  have Γ1 : ((σ₀.prod lineStructure).changeModel μ).IsSliceOf Γ4 1 :=
    Γs.slice_one.changeModel μ Ψ
  set D : Set (K × ℝ) := univ ×ˢ Ici 1 with hD
  set V : Set (K × ℝ) := univ ×ˢ Ioi (1 / 2) with hV
  have Vo : IsOpen V := isOpen_univ.prod isOpen_Ioi
  have empty : Γ4.restrict ⟨(∅ : Set (K × ℝ)) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩
      = (Φ4.prod interval).restrict
        ⟨(∅ : Set (K × ℝ)) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩ := by
    have : IsEmpty (⟨(∅ : Set (K × ℝ)) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩ :
        Opens ((K × ℝ) × unitInterval)) := ⟨fun w => w.2.1⟩
    exact Subsingleton.elim _ _
  obtain ⟨h, h0, -, ⟨N, ND, Nimb⟩, hrel, -, hresp, hsurj, -⟩ :=
    concordance_implies_isotopy_complement (σ := Φ4) (Γ := Γ4) Γc Γ0 (C := ∅) (U := ∅) (D := D)
      (V := V) isClosed_empty isOpen_empty subset_rfl empty (isClosed_univ.prod isClosed_Ici) Vo
      (fun x hx => ⟨mem_univ _, show (1 : ℝ) / 2 < x.2 by
        have : 1 ≤ x.2 := hx.1.2
        linarith⟩) (ContinuousMap.const _ 1) (fun _ => one_pos) (Or.inl (by omega))
  have at1 : ∀ x : K × ℝ, (h.slice 1 (x, 1)).2 = 1 := fun x =>
    (hresp 1 ⟨mem_univ x, mem_singleton _⟩).2
  have sur1 : ∀ x : K × ℝ, ∃ y, h.slice 1 (y, 1) = (x, 1) := by
    intro x
    obtain ⟨z, hz, e⟩ := hsurj 1 (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from
      ⟨mem_univ _, mem_singleton _⟩)
    have z2 : z.2 = 1 := hz.2
    exact ⟨z.1, by rw [show (z.1, (1 : unitInterval)) = z from Prod.ext rfl z2.symm]; exact e⟩
  have sym1 : ∀ x : K × ℝ, ((h.slice 1).symm (x, 1)).2 = 1 := by
    intro x
    obtain ⟨y, e⟩ := sur1 x
    rw [← e, (h.slice 1).symm_apply_apply]
  let κ : K × ℝ ≃ₜ K × ℝ :=
    { toFun := fun x => (h.slice 1 (x, 1)).1
      invFun := fun x => ((h.slice 1).symm (x, 1)).1
      left_inv := fun x => by
        have e : ((h.slice 1 (x, 1)).1, (1 : unitInterval)) = h.slice 1 (x, 1) :=
          Prod.ext rfl (at1 x).symm
        change ((h.slice 1).symm ((h.slice 1 (x, 1)).1, 1)).1 = x
        rw [e, (h.slice 1).symm_apply_apply]
      right_inv := fun x => by
        have e : (((h.slice 1).symm (x, 1)).1, (1 : unitInterval)) = (h.slice 1).symm (x, 1) :=
          Prod.ext rfl (sym1 x).symm
        change (h.slice 1 (((h.slice 1).symm (x, 1)).1, 1)).1 = x
        rw [e, (h.slice 1).apply_symm_apply]
      continuous_toFun := continuous_fst.comp ((h.slice 1).continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp ((h.slice 1).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have level : ∀ x, h.slice 1 (x, 1) = (κ x, 1) := fun x => Prod.ext rfl (at1 x)
  obtain ⟨Q, Qo, QS, Qfix⟩ := hrel
  let P₀ : Set (K × ℝ) := {x | (x, (1 : unitInterval)) ∈ Q}
  have P₀o : IsOpen P₀ := Qo.preimage (continuous_id.prodMk continuous_const)
  have P₀m : ∀ x : K × ℝ, x.2 ≤ 1 / 2 → x ∈ P₀ := fun x hx =>
    QS (Or.inl ⟨fun k => absurd hx (not_le.2 k.2), mem_univ _⟩)
  have κid : ∀ x ∈ P₀, κ x = x := by
    intro x hx
    have e : h.slice 1 (x, 1) = (x, 1) := by
      rw [Qfix 1 hx, h0]
      rfl
    exact congrArg Prod.fst e
  set N₁ : Opens (K × ℝ) := ⟨{x | (x, (1 : unitInterval)) ∈ N},
    N.isOpen.preimage (continuous_id.prodMk continuous_const)⟩ with hN₁
  obtain ⟨hf, he⟩ := Nimb
  have face := face_eq Γ1 (G := h.slice 1) N hf he κ.isOpenEmbedding level N₁ fun x hx => hx
  have face' : ((σ₀.prod lineStructure).comap κ κ.isOpenEmbedding).restrict N₁
      = Φ.restrict N₁ := by
    have a := congrArg (fun τ : DiffStructure _ N₁ => τ.changeModel μ.symm) face
    simp only [DiffStructure.restrict, hΦ4, ← changeModel_comap, changeModel_symm] at a
    exact a
  have DN : ∀ d ∈ D, κ.symm d ∈ N₁ := by
    intro d hd
    obtain ⟨z, hz, e⟩ := ND (show (d, (1 : unitInterval)) ∈ D ×ˢ univ from ⟨hd, mem_univ _⟩)
    have e' : (κ.symm d, (1 : unitInterval)) = z := by
      refine (h.slice 1).injective ?_
      rw [level, κ.apply_symm_apply, e]
    change (κ.symm d, (1 : unitInterval)) ∈ N
    rw [e']
    exact hz
  set Φ1 := Φ.comap κ.symm κ.symm.isOpenEmbedding with hΦ1
  let P₁ : Set (K × ℝ) := κ.symm ⁻¹' N₁
  have P₁o : IsOpen P₁ := N₁.isOpen.preimage κ.symm.continuous
  have DP : D ⊆ P₁ := DN
  have low : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → K × ℝ) (hi : IsOpenEmbedding i),
      (∀ y, i y ∈ P₀) → Φ1.comap i hi = Φ.comap i hi := by
    intro Y _ i hi hm
    rw [hΦ1, comap_comp]
    have e : (κ.symm : K × ℝ → K × ℝ) ∘ i = i := funext fun y => by
      have k := κid _ (hm y)
      exact κ.toEquiv.symm_apply_eq.2 k.symm
    simp only [e]
  have high : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → K × ℝ) (hi : IsOpenEmbedding i),
      (∀ y, i y ∈ P₁) → Φ1.comap i hi = (σ₀.prod lineStructure).comap i hi := by
    intro Y _ i hi hm
    rw [hΦ1, comap_comp,
      ← comap_eq_of_eq_restrict face' (κ.symm.isOpenEmbedding.comp hi) hm, comap_comp]
    have e : (κ : K × ℝ → K × ℝ) ∘ κ.symm ∘ i = i := funext fun y => κ.apply_symm_apply _
    simp only [e]
  set β := Φ1.comap (Prod.map Subtype.val id) jo with hβ
  set τ := σ₀.restrict U with hτ
  let O₀ : Opens (U × ℝ) := ⟨Prod.map Subtype.val id ⁻¹' P₀, P₀o.preimage jo.continuous⟩
  let O₁ : Opens (U × ℝ) := ⟨Prod.map Subtype.val id ⁻¹' P₁, P₁o.preimage jo.continuous⟩
  have h₀ : ∀ (u : U) (r : ℝ), r ≤ 1 / 4 → (u, r) ∈ O₀ := fun u r hr =>
    P₀m _ (show r ≤ 1 / 2 by linarith)
  have h₁ : ∀ (u : U) (r : ℝ), 1 ≤ r → (u, r) ∈ O₁ := fun u r hr => DP ⟨mem_univ _, hr⟩
  have low' : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → U × ℝ) (hi : IsOpenEmbedding i),
      (∀ y, i y ∈ O₀) → β.comap i hi = (ρ.prod lineStructure).comap i hi := by
    intro Y _ i hi hm
    have a : β.comap i hi = Φ1.comap (Prod.map Subtype.val id ∘ i) (jo.comp hi) :=
      comap_comp Φ1 hi jo
    rw [a, low _ (jo.comp hi) hm, ← hρ, comap_comp]
    rfl
  have high' : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → U × ℝ) (hi : IsOpenEmbedding i),
      (∀ y, i y ∈ O₁) → β.comap i hi = (τ.prod lineStructure).comap i hi := by
    intro Y _ i hi hm
    have p : τ.prod lineStructure = (σ₀.prod lineStructure).comap (Prod.map Subtype.val id) jo := by
      rw [comap_prod σ₀ lineStructure vU IsOpenEmbedding.id, DiffStructure.comap_id]
      rfl
    have a : β.comap i hi = Φ1.comap (Prod.map Subtype.val id ∘ i) (jo.comp hi) :=
      comap_comp Φ1 hi jo
    rw [a, high _ (jo.comp hi) hm, p, comap_comp]
  have e₀ : β.restrict O₀ = (ρ.prod lineStructure).restrict O₀ :=
    low' _ O₀.isOpen.isOpenEmbedding_subtypeVal fun y => y.2
  have e₁ : β.restrict O₁ = (τ.prod lineStructure).restrict O₁ :=
    high' _ O₁.isOpen.isOpenEmbedding_subtypeVal fun y => y.2
  obtain ⟨Θ, ⟨A, Alow, eA⟩, ⟨C, C1, eC⟩, B, jB, Bmem, b1, b2⟩ :=
    exists_concordance_of_product_ends ρ τ β O₀ O₁ h₀ (fun u => h₁ u 1 le_rfl) e₀ e₁
  let δ : U → ℝ := fun u => (min 1 (infEDist (u : K) (U : Set K)ᶜ)).toReal
  have δfin : ∀ u : U, min 1 (infEDist (u : K) (U : Set K)ᶜ) ≠ (⊤ : ℝ≥0∞) := fun u =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have inf0 : ∀ u : U, 0 < infEDist (u : K) (U : Set K)ᶜ := by
    intro u
    refine pos_iff_ne_zero.2 fun h => ?_
    have : (u : K) ∈ closure (U : Set K)ᶜ := mem_closure_iff_infEDist_zero.2 h
    rw [U.isOpen.isClosed_compl.closure_eq] at this
    exact this u.2
  have δ0 : ∀ u, 0 < δ u := fun u =>
    ENNReal.toReal_pos (lt_min one_pos (inf0 u)).ne' (δfin u)
  have δL : ∀ u v : U, δ u ≤ δ v + dist u v := by
    intro u v
    have a : min 1 (infEDist (u : K) (U : Set K)ᶜ)
        ≤ min 1 (infEDist (v : K) (U : Set K)ᶜ) + edist (u : K) v := by
      rw [← min_add_add_right]
      exact min_le_min le_self_add infEDist_le_infEDist_add_edist
    have b := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨δfin v, edist_ne_top _ _⟩) a
    rwa [ENNReal.toReal_add (δfin v) (edist_ne_top _ _), ← dist_edist] at b
  have δc : Continuous δ := by
    refine (LipschitzWith.of_le_add (f := δ) δL).continuous
  let ε₀ : U → ℝ := fun u => δ u / 8
  have ε₀c : Continuous ε₀ := δc.div_const 8
  have ε₀0 : ∀ u, 0 < ε₀ u := fun u => div_pos (δ0 u) (by norm_num)
  have ε₀L : ∀ u v : U, ε₀ u ≤ ε₀ v + dist u v := by
    intro u v
    have a := δL u v
    have b : 0 ≤ dist u v := dist_nonneg
    change δ u / 8 ≤ δ v / 8 + dist u v
    linarith
  let _ : ChartedSpace (ManifoldHalfSpace (n + 1)) U := ρ.chartedSpace
  have Θc : Θ.total.HasProductCorners ((manifoldModel (n + 1)).boundary U) interval.boundary := by
    have b : ρ.boundary = (manifoldModel (n + 1)).boundary U := ρ.boundary_eq
    rw [← b]
    exact Θ.corners
  have hm : 6 ≤ n + 1 ∨ n + 1 = 5 ∧ (manifoldModel (n + 1)).boundary U ⊆ (∅ : Set U) := by
    rcases Nat.lt_or_ge (n + 1) 6 with k | k
    swap
    · exact Or.inl k
    rcases hbd with h6 | hb
    · exact Or.inl h6
    refine Or.inr ⟨by omega, ?_⟩
    have b : ρ.boundary = (manifoldModel (n + 1)).boundary U := ρ.boundary_eq
    rw [← b, boundary_congr ρ (σ₀.restrict U), DiffStructure.restrict, boundary_comap, hb σ₀,
      preimage_empty]
  have empty' : Θ.total.restrict ⟨(∅ : Set U) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩
      = (ρ.prod interval).restrict
        ⟨(∅ : Set U) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩ := by
    have : IsEmpty (⟨(∅ : Set U) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩ :
        Opens (U × unitInterval)) := ⟨fun w => w.2.1⟩
    exact Subsingleton.elim _ _
  let ε : C(U × unitInterval, ℝ≥0∞) :=
    ⟨fun w => ENNReal.ofReal (ε₀ w.1), ENNReal.continuous_ofReal.comp (ε₀c.comp continuous_fst)⟩
  obtain ⟨h', h0', himb, -, -, hfix, hresp', hsurj', hsmall⟩ :=
    concordance_implies_isotopy_complement (σ := ρ) (Γ := Θ.total) Θc Θ.slice_zero (C := ∅)
      (U := ∅) (D := univ) (V := univ) isClosed_empty isOpen_empty subset_rfl empty'
      isClosed_univ isOpen_univ (subset_univ _) ε (fun w => ENNReal.ofReal_pos.2 (ε₀0 _)) hm
  set H := h'.slice 1 with hH
  obtain ⟨Ho, cat⟩ : (ρ.prod interval).IsImbedding Θ.total H := by
    refine isImbedding_of_near_univ ?_
    rwa [empty_union, univ_prod_univ] at himb
  have H0 : ∀ x : U, H (x, 0) = (x, 0) := by
    intro x
    rw [hH, hfix 1 (show (x, (0 : unitInterval)) ∈ univ ×ˢ {0} from ⟨mem_univ _, rfl⟩), h0']
    rfl
  have H00 : ∀ z, (H z).2 = 0 ↔ z.2 = 0 := by
    intro z
    constructor
    · intro k
      have e : H z = H ((H z).1, 0) := by
        rw [H0]
        exact Prod.ext rfl k
      rw [H.injective e]
    · intro k
      have e : z = (z.1, 0) := Prod.ext rfl k
      rw [e, H0]
  have Hat1 : ∀ x : U, (H (x, 1)).2 = 1 := fun x =>
    (hresp' 1 ⟨mem_univ x, mem_singleton _⟩).2
  have Hsur1 : ∀ x : U, ∃ y, H (y, 1) = (x, 1) := by
    intro x
    obtain ⟨z, hz, e⟩ := hsurj' 1 (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from
      ⟨mem_univ _, mem_singleton _⟩)
    have z2 : z.2 = 1 := hz.2
    exact ⟨z.1, by rw [show (z.1, (1 : unitInterval)) = z from Prod.ext rfl z2.symm]; exact e⟩
  have H11 : ∀ z, (H z).2 = 1 ↔ z.2 = 1 := by
    intro z
    constructor
    · intro k
      obtain ⟨y, e⟩ := Hsur1 (H z).1
      have e' : H z = H (y, 1) := by
        rw [e]
        exact Prod.ext rfl k
      rw [H.injective e']
    · intro k
      have e : z = (z.1, 1) := Prod.ext rfl k
      rw [e]
      exact Hat1 _
  have Hsym1 : ∀ x : U, (H.symm (x, 1)).2 = 1 := by
    intro x
    obtain ⟨y, e⟩ := Hsur1 x
    rw [← e, H.symm_apply_apply]
  let κ' : U ≃ₜ U :=
    { toFun := fun x => (H (x, 1)).1
      invFun := fun x => (H.symm (x, 1)).1
      left_inv := fun x => by
        have e : ((H (x, 1)).1, (1 : unitInterval)) = H (x, 1) := Prod.ext rfl (Hat1 x).symm
        change (H.symm ((H (x, 1)).1, 1)).1 = x
        rw [e, H.symm_apply_apply]
      right_inv := fun x => by
        have e : ((H.symm (x, 1)).1, (1 : unitInterval)) = H.symm (x, 1) :=
          Prod.ext rfl (Hsym1 x).symm
        change (H ((H.symm (x, 1)).1, 1)).1 = x
        rw [e, H.apply_symm_apply]
      continuous_toFun := continuous_fst.comp (H.continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp (H.symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have level' : ∀ x, H (x, 1) = (κ' x, 1) := fun x => Prod.ext rfl (Hat1 x)
  have κρ : τ.comap κ' κ'.isOpenEmbedding = ρ := by
    have hN : IsOpenEmbedding fun z : (⊤ : Opens (U × unitInterval)) => H z.1 :=
      Ho.comp (⊤ : Opens (U × unitInterval)).isOpen.isOpenEmbedding_subtypeVal
    have e : Θ.total.comap _ hN = (ρ.prod interval).restrict ⊤ := by
      rw [DiffStructure.restrict, ← cat, comap_comp]
      rfl
    have f := face_eq Θ.slice_one (G := H) ⊤ hN e κ'.isOpenEmbedding level' ⊤ fun _ _ => trivial
    refine eq_of_restrict_cover (ι := Unit) (fun _ => ⊤) (fun _ => ⟨(), trivial⟩) fun _ => f
  have Hε : ∀ z, dist (H z) z < ε₀ z.1 := by
    intro z
    have a := hsmall 1 z
    change edist (H z) z < ENNReal.ofReal (ε₀ z.1) at a
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (ε₀0 _)] at a
  have : SigmaCompactSpace U := by
    have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
    exact inferInstance
  obtain ⟨H', cat', near0, near1, small⟩ :=
    exists_straighten ρ τ Θ.total H cat H0 H00 H11 κ' level' κρ A
      (fun x => Alow _ (show ((0 : unitInterval) : ℝ) < 1 / 4 by norm_num)) eA C C1 eC ε₀ ε₀c ε₀0
      ε₀L Hε
  obtain ⟨φ, φ0, φ1, φm⟩ := exists_extend_interval H' κ' near0 near1
  have H'0 : ∀ x, H' (x, 0) = (x, 0) := fun x => (near0 x).self_of_nhds
  have H'1 : ∀ x, H' (x, 1) = (κ' x, 1) := fun x => (near1 x).self_of_nhds
  have H'lv : ∀ z : U × unitInterval, 0 < (z.2 : ℝ) → (z.2 : ℝ) < 1 →
      0 < ((H' z).2 : ℝ) ∧ ((H' z).2 : ℝ) < 1 := by
    intro z a b
    constructor
    · refine lt_of_le_of_ne (H' z).2.2.1 fun k => ?_
      have e : H' z = H' ((H' z).1, 0) := by
        rw [H'0]
        exact Prod.ext rfl (Subtype.ext k.symm)
      have q := congrArg Prod.snd (H'.injective e)
      rw [q, Set.Icc.coe_zero] at a
      exact lt_irrefl _ a
    · refine lt_of_le_of_ne (H' z).2.2.2 fun k => ?_
      have e : H' z = H' (κ'.symm (H' z).1, 1) := by
        rw [H'1, κ'.apply_symm_apply]
        exact Prod.ext rfl (Subtype.ext k)
      have q := congrArg Prod.snd (H'.injective e)
      rw [q, Set.Icc.coe_one] at b
      exact lt_irrefl _ b
  have φsmall : ∀ y : U × ℝ, dist (φ y) y < δ y.1 / 4 := by
    rintro ⟨u, r⟩
    have q : 0 < δ u / 4 := div_pos (δ0 u) (by norm_num)
    have e : 2 * ε₀ u = δ u / 4 := by
      change 2 * (δ u / 8) = δ u / 4
      ring
    by_cases a : r ≤ 0
    · rw [φ0 u r a, dist_self]
      exact q
    by_cases b : 1 ≤ r
    · rw [φ1 u r b]
      have k := small (u, 1)
      rw [H'1, e] at k
      change max (dist (κ' u) u) (dist (1 : unitInterval) 1) < δ u / 4 at k
      change max (dist (κ' u) u) (dist r r) < δ u / 4
      rw [dist_self] at k ⊢
      exact k
    set t : unitInterval := ⟨r, le_of_lt (not_le.1 a), le_of_lt (not_le.1 b)⟩ with ht
    have rt : r = (t : ℝ) := rfl
    have k := small (u, t)
    rw [e] at k
    rw [rt, φm]
    exact k
  have close : ∀ y : U × ℝ, edist (Prod.map Subtype.val id (φ y) : K × ℝ) (Prod.map Subtype.val id y)
      < infEDist (Prod.map (Subtype.val : U → K) (id : ℝ → ℝ) y)
        (range (Prod.map (Subtype.val : U → K) (id : ℝ → ℝ)))ᶜ / 2 := by
    intro y
    have a : edist (Prod.map Subtype.val id (φ y) : K × ℝ) (Prod.map Subtype.val id y)
        < ENNReal.ofReal (δ y.1 / 4) := by
      change edist (φ y) y < _
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (div_pos (δ0 _) (by norm_num))]
      exact φsmall y
    have b : infEDist (y.1 : K) (U : Set K)ᶜ
        ≤ infEDist (Prod.map (Subtype.val : U → K) (id : ℝ → ℝ) y)
          (range (Prod.map (Subtype.val : U → K) (id : ℝ → ℝ)))ᶜ := by
      refine le_infEDist.2 fun q hq => ?_
      have nq : q.1 ∉ (U : Set K) := fun k => hq ⟨(⟨q.1, k⟩, q.2), rfl⟩
      refine (infEDist_le_edist_of_mem nq).trans ?_
      rw [Prod.edist_eq]
      exact le_max_left _ _
    have c : ENNReal.ofReal (δ y.1 / 4) ≤ infEDist (y.1 : K) (U : Set K)ᶜ / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal (δfin _),
        show ENNReal.ofReal 4 = 4 by norm_num]
      exact (ENNReal.div_le_div_right (min_le_right _ _) _).trans
        (ENNReal.div_le_div_left (by norm_num) _)
    exact a.trans_le (c.trans (ENNReal.div_le_div_right b 2))
  obtain ⟨Hx, Hxj, Hxc⟩ := exists_homeomorph_extend jo φ close
  set Φ2 := Φ1.comap Hx Hx.isOpenEmbedding with hΦ2
  have Hxlow : ∀ x : K × ℝ, x.2 ≤ 0 → Hx x = x := by
    intro x hx
    by_cases k : x.1 ∈ U
    · have e : Prod.map Subtype.val id ((⟨x.1, k⟩ : U), x.2) = x := rfl
      rw [← e, Hxj, φ0 _ _ hx]
    · exact Hxc x fun ⟨y, hy⟩ => k (by
        have h := congrArg Prod.fst hy
        have h' : (y.1 : K) = x.1 := h
        exact h' ▸ y.1.2)
  set κb : K → K := fun x => (Hx (x, 1)).1 with hκb
  have Hxhigh : ∀ (x : K) (r : ℝ), 1 ≤ r → Hx (x, r) = (κb x, r) := by
    intro x r hr
    by_cases k : x ∈ U
    · have e : ∀ s : ℝ, 1 ≤ s → Hx (x, s) = ((κ' ⟨x, k⟩ : K), s) := by
        intro s hs
        have e : Prod.map Subtype.val id ((⟨x, k⟩ : U), s) = (x, s) := rfl
        rw [← e, Hxj, φ1 _ _ hs]
        rfl
      change Hx (x, r) = ((Hx (x, 1)).1, r)
      rw [e r hr, e 1 le_rfl]
    · have e : ∀ s : ℝ, Hx (x, s) = (x, s) := fun s =>
        Hxc _ fun ⟨y, hy⟩ => k (by
        have h := congrArg Prod.fst hy
        have h' : (y.1 : K) = x := h
        exact h' ▸ y.1.2)
      change Hx (x, r) = ((Hx (x, 1)).1, r)
      rw [e r, e 1]
  have Hxsur : ∀ x : K, (Hx.symm (x, 1)).2 = 1 := by
    intro x
    set z := Hx.symm (x, 1) with hz
    have e : Hx z = (x, 1) := Hx.apply_symm_apply _
    rcases lt_trichotomy z.2 1 with k | k | k
    swap
    · exact k
    swap
    · rw [show z = (z.1, z.2) from rfl, Hxhigh z.1 z.2 k.le] at e
      exact congrArg Prod.snd e
    exfalso
    by_cases a : z.2 ≤ 0
    · rw [Hxlow z a] at e
      rw [congrArg Prod.snd e] at k
      exact lt_irrefl _ k
    by_cases m : z.1 ∈ U
    · set t : unitInterval := ⟨z.2, le_of_lt (not_le.1 a), k.le⟩ with ht
      have q : Prod.map Subtype.val id ((⟨z.1, m⟩ : U), (t : ℝ)) = z := rfl
      rw [← q, Hxj, φm] at e
      have v := (H'lv ((⟨z.1, m⟩ : U), t) (not_le.1 a) k).2
      have w : ((H' ((⟨z.1, m⟩ : U), t)).2 : ℝ) = 1 := congrArg Prod.snd e
      rw [w] at v
      exact lt_irrefl _ v
    · have w : Hx z = z := Hxc _ fun ⟨y, hy⟩ => m (congrArg Prod.fst hy ▸ y.1.2)
      rw [w] at e
      rw [congrArg Prod.snd e] at k
      exact lt_irrefl _ k
  let κB : K ≃ₜ K :=
    { toFun := κb
      invFun := fun x => (Hx.symm (x, 1)).1
      left_inv := fun x => by
        have e : Hx (x, 1) = (κb x, 1) := Hxhigh x 1 le_rfl
        change (Hx.symm (κb x, 1)).1 = x
        rw [← e, Hx.symm_apply_apply]
      right_inv := fun x => by
        have e : (Hx.symm (x, 1)) = ((Hx.symm (x, 1)).1, 1) := Prod.ext rfl (Hxsur x)
        change (Hx ((Hx.symm (x, 1)).1, 1)).1 = x
        rw [← e, Hx.apply_symm_apply]
      continuous_toFun := continuous_fst.comp (Hx.continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp (Hx.symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  set σ := σ₀.comap κB κB.isOpenEmbedding with hσ
  have σU : σ.restrict U = ρ := by
    have e : (κB : K → K) ∘ (Subtype.val : U → K) = Subtype.val ∘ κ' := by
      funext u
      have q : Prod.map Subtype.val id (u, (1 : ℝ)) = ((u : K), (1 : ℝ)) := rfl
      change (Hx ((u : K), 1)).1 = (κ' u : K)
      rw [← q, Hxj, φ1 _ _ le_rfl]
      rfl
    rw [← κρ, hτ, DiffStructure.restrict, DiffStructure.restrict, hσ, comap_comp, comap_comp]
    simp only [e]
  have prodU : (Φ2.comap (Prod.map Subtype.val id) jo) = ρ.prod lineStructure := by
    have a : Φ2.comap (Prod.map Subtype.val id) jo = β.comap φ φ.isOpenEmbedding := by
      have a' : Φ2.comap (Prod.map Subtype.val id) jo
          = Φ1.comap (Hx ∘ Prod.map Subtype.val id) (Hx.isOpenEmbedding.comp jo) :=
        comap_comp Φ1 jo Hx.isOpenEmbedding
      have b' : β.comap φ φ.isOpenEmbedding
          = Φ1.comap (Prod.map Subtype.val id ∘ φ) (jo.comp φ.isOpenEmbedding) :=
        comap_comp Φ1 φ.isOpenEmbedding jo
      have e : (Hx : K × ℝ → K × ℝ) ∘ Prod.map Subtype.val id
          = Prod.map Subtype.val id ∘ φ := funext Hxj
      rw [a', b']
      simp only [e]
    rw [a]
    let Q₀ : Opens (U × ℝ) := ⟨interior {y | φ y = y} ∩ O₀, isOpen_interior.inter O₀.isOpen⟩
    let Qm : Opens (U × ℝ) := ⟨{y | 0 < y.2 ∧ y.2 < 1},
      (isOpen_Ioi.preimage continuous_snd).inter (isOpen_Iio.preimage continuous_snd)⟩
    let Q₁ : Opens (U × ℝ) := ⟨interior {y | φ y = (κ' y.1, y.2)}
        ∩ (fun y : U × ℝ => (κ' y.1, y.2)) ⁻¹' O₁,
      isOpen_interior.inter (O₁.isOpen.preimage
        ((κ'.continuous.comp continuous_fst).prodMk continuous_snd))⟩
    have m0 : ∀ (u : U) (r : ℝ), r ≤ 0 → (u, r) ∈ Q₀ := by
      intro u r hr
      refine ⟨mem_interior_iff_mem_nhds.2 ?_, h₀ u r (by linarith)⟩
      rcases hr.lt_or_eq with k | k
      · have v : ∀ᶠ y : U × ℝ in 𝓝 (u, r), y.2 < 0 :=
          continuous_snd.continuousAt.eventually_lt_const k
        filter_upwards [v] with y hy
        exact φ0 y.1 y.2 hy.le
      · subst k
        have pc : Continuous fun y : U × ℝ => (y.1, projIcc (0 : ℝ) 1 zero_le_one y.2) :=
          continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
        have p : projIcc (0 : ℝ) 1 zero_le_one (0 : ℝ) = 0 := by rw [projIcc_left]; rfl
        have c : Tendsto (fun y : U × ℝ => (y.1, projIcc (0 : ℝ) 1 zero_le_one y.2)) (𝓝 (u, 0))
            (𝓝 (u, 0)) := by
          have a := pc.tendsto (u, (0 : ℝ))
          rwa [p] at a
        have v : ∀ᶠ y : U × ℝ in 𝓝 (u, (0 : ℝ)), y.2 < 1 :=
          continuous_snd.continuousAt.eventually_lt_const one_pos
        filter_upwards [c.eventually (near0 u), v] with y hy h1
        rcases le_or_gt y.2 0 with k | k
        · exact φ0 y.1 y.2 k
        have e : ((projIcc (0 : ℝ) 1 zero_le_one y.2) : ℝ) = y.2 := by
          rw [projIcc_of_mem zero_le_one ⟨k.le, h1.le⟩]
        have q := φm y.1 (projIcc (0 : ℝ) 1 zero_le_one y.2)
        rw [hy, e] at q
        exact q
    have m1 : ∀ (u : U) (r : ℝ), 1 ≤ r → (u, r) ∈ Q₁ := by
      intro u r hr
      refine ⟨mem_interior_iff_mem_nhds.2 ?_, h₁ _ r hr⟩
      rcases hr.lt_or_eq with k | k
      · have v : ∀ᶠ y : U × ℝ in 𝓝 (u, r), 1 < y.2 :=
          continuous_snd.continuousAt.eventually_const_lt k
        filter_upwards [v] with y hy
        exact φ1 y.1 y.2 hy.le
      · subst k
        have pc : Continuous fun y : U × ℝ => (y.1, projIcc (0 : ℝ) 1 zero_le_one y.2) :=
          continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
        have p : projIcc (0 : ℝ) 1 zero_le_one (1 : ℝ) = 1 := by rw [projIcc_right]; rfl
        have c : Tendsto (fun y : U × ℝ => (y.1, projIcc (0 : ℝ) 1 zero_le_one y.2)) (𝓝 (u, 1))
            (𝓝 (u, 1)) := by
          have a := pc.tendsto (u, (1 : ℝ))
          rwa [p] at a
        have v : ∀ᶠ y : U × ℝ in 𝓝 (u, (1 : ℝ)), 0 < y.2 :=
          continuous_snd.continuousAt.eventually_const_lt one_pos
        filter_upwards [c.eventually (near1 u), v] with y hy h1
        rcases le_or_gt 1 y.2 with k | k
        · exact φ1 y.1 y.2 k
        have e : ((projIcc (0 : ℝ) 1 zero_le_one y.2) : ℝ) = y.2 := by
          rw [projIcc_of_mem zero_le_one ⟨h1.le, k.le⟩]
        have q := φm y.1 (projIcc (0 : ℝ) 1 zero_le_one y.2)
        rw [hy, e] at q
        exact q
    have c0 : (β.comap φ φ.isOpenEmbedding).restrict Q₀ = (ρ.prod lineStructure).restrict Q₀ := by
      have v : IsOpenEmbedding (Subtype.val : Q₀ → U × ℝ) := Q₀.isOpen.isOpenEmbedding_subtypeVal
      have e : (φ : U × ℝ → U × ℝ) ∘ (Subtype.val : Q₀ → U × ℝ) = Subtype.val :=
        funext fun y => by
          have h := interior_subset y.2.1
          exact h
      change (β.comap φ φ.isOpenEmbedding).comap _ v = (ρ.prod lineStructure).comap _ v
      rw [comap_comp]
      simp only [e]
      exact low' _ v fun y => y.2.2
    have c1 : (β.comap φ φ.isOpenEmbedding).restrict Q₁ = (ρ.prod lineStructure).restrict Q₁ := by
      have v : IsOpenEmbedding (Subtype.val : Q₁ → U × ℝ) := Q₁.isOpen.isOpenEmbedding_subtypeVal
      set k : U × ℝ ≃ₜ U × ℝ := κ'.prodCongr (Homeomorph.refl ℝ) with hk
      have e : (φ : U × ℝ → U × ℝ) ∘ (Subtype.val : Q₁ → U × ℝ) = k ∘ Subtype.val :=
        funext fun y => by
          have h := interior_subset y.2.1
          exact h
      change (β.comap φ φ.isOpenEmbedding).comap _ v = (ρ.prod lineStructure).comap _ v
      rw [comap_comp]
      simp only [e]
      rw [high' _ (k.isOpenEmbedding.comp v) fun y => y.2.2]
      have p : (τ.prod lineStructure).comap k k.isOpenEmbedding = ρ.prod lineStructure := by
        have a := comap_prod τ lineStructure κ'.isOpenEmbedding IsOpenEmbedding.id
        rw [DiffStructure.comap_id, κρ] at a
        exact a
      rw [← p, comap_comp]
    have cm : (β.comap φ φ.isOpenEmbedding).restrict Qm = (ρ.prod lineStructure).restrict Qm := by
      have v : IsOpenEmbedding (Subtype.val : Qm → U × ℝ) := Qm.isOpen.isOpenEmbedding_subtypeVal
      let B' : Opens (U × unitInterval) := ⟨{z | 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1},
        (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd))⟩
      have B'B : B' ≤ B := fun z hz => Bmem z hz.1 hz.2
      have B'o : IsOpenEmbedding (Opens.inclusion B'B) := Opens.isOpenEmbedding_of_le B'B
      let j' : B' → U × ℝ := fun z => (z.1.1, (z.1.2 : ℝ))
      have j'o : IsOpenEmbedding j' := jB.comp B'o
      let e : Qm ≃ₜ B' :=
        { toFun := fun y => ⟨(y.1.1, ⟨y.1.2, y.2.1.le, y.2.2.le⟩), y.2⟩
          invFun := fun z => ⟨(z.1.1, (z.1.2 : ℝ)), z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            exact (continuous_fst.comp continuous_subtype_val).prodMk
              ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
          continuous_invFun := by
            refine Continuous.subtype_mk ?_ _
            exact (continuous_fst.comp continuous_subtype_val).prodMk
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) }
      have H'maps : ∀ z : B', H' z.1 ∈ B' := fun z => H'lv z.1 z.2.1 z.2.2
      have H'sym : ∀ z : B', H'.symm z.1 ∈ B' := by
        intro z
        set w := H'.symm z.1 with hw
        have e' : H' w = z.1 := H'.apply_symm_apply _
        constructor
        · refine lt_of_le_of_ne w.2.2.1 fun k => ?_
          have q : w = (w.1, 0) := Prod.ext rfl (Subtype.ext k.symm)
          rw [q, H'0] at e'
          have r := z.2.1
          rw [← e', Set.Icc.coe_zero] at r
          exact lt_irrefl _ r
        · refine lt_of_le_of_ne w.2.2.2 fun k => ?_
          have q : w = (w.1, 1) := Prod.ext rfl (Subtype.ext k)
          rw [q, H'1] at e'
          have r := z.2.2
          rw [← e', Set.Icc.coe_one] at r
          exact lt_irrefl _ r
      let HB : B' ≃ₜ B' :=
        { toFun := fun z => ⟨H' z.1, H'maps z⟩
          invFun := fun z => ⟨H'.symm z.1, H'sym z⟩
          left_inv := fun z => Subtype.ext (H'.symm_apply_apply _)
          right_inv := fun z => Subtype.ext (H'.apply_symm_apply _)
          continuous_toFun := (H'.continuous.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (H'.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
      set γ := β.comap j' j'o with hγ
      have γB : γ = (β.comap _ jB).comap (Opens.inclusion B'B) B'o :=
        (comap_comp β B'o jB).symm
      have a : γ.Smooth (Θ.total.restrict B') id := by
        have i : (Θ.total.restrict B')
            = (Θ.total.restrict B).comap (Opens.inclusion B'B) B'o := by
          rw [DiffStructure.restrict, DiffStructure.restrict, comap_comp]
          rfl
        rw [i, γB]
        refine smooth_into_comap B'o ?_
        exact b2.comp ((β.comap _ jB).smooth_comap B'o)
      have b : (Θ.total.restrict B').Smooth γ id := by
        have i : (Θ.total.restrict B')
            = (Θ.total.restrict B).comap (Opens.inclusion B'B) B'o := by
          rw [DiffStructure.restrict, DiffStructure.restrict, comap_comp]
          rfl
        rw [i, γB]
        refine smooth_into_comap B'o ?_
        exact b1.comp ((Θ.total.restrict B).smooth_comap B'o)
      have q : (Θ.total.restrict B').comap HB HB.isOpenEmbedding
          = (ρ.prod interval).restrict B' := by
        rw [DiffStructure.restrict, DiffStructure.restrict, ← cat', comap_comp, comap_comp]
        rfl
      obtain ⟨c, d⟩ := smooth_line_interval ρ B' (fun z hz => hz) j'o
      have key : γ.comap HB HB.isOpenEmbedding = (ρ.prod lineStructure).comap j' j'o := by
        have a' : (γ.comap HB HB.isOpenEmbedding).Smooth
            ((Θ.total.restrict B').comap HB HB.isOpenEmbedding) id :=
          smooth_into_comap HB.isOpenEmbedding (a.comp (γ.smooth_comap HB.isOpenEmbedding))
        have b' : ((Θ.total.restrict B').comap HB HB.isOpenEmbedding).Smooth
            (γ.comap HB HB.isOpenEmbedding) id :=
          smooth_into_comap HB.isOpenEmbedding
            (b.comp ((Θ.total.restrict B').smooth_comap HB.isOpenEmbedding))
        rw [q] at a' b'
        exact eq_of_smooth_id (d.comp a') (b'.comp c)
      have f := congrArg (fun τ : DiffStructure _ B' => τ.comap e e.isOpenEmbedding) key
      simp only [hγ, comap_comp] at f
      change (β.comap φ φ.isOpenEmbedding).comap _ v = (ρ.prod lineStructure).comap _ v
      rw [comap_comp]
      have e1 : j' ∘ HB ∘ e = (φ : U × ℝ → U × ℝ) ∘ (Subtype.val : Qm → U × ℝ) := by
        funext y
        exact (φm y.1.1 ⟨y.1.2, y.2.1.le, y.2.2.le⟩).symm
      have e2 : j' ∘ e = (Subtype.val : Qm → U × ℝ) := rfl
      simp only [Function.comp_assoc] at f
      simp only [e1, e2] at f
      exact f
    let W : Fin 3 → Opens (U × ℝ) := ![Q₀, Qm, Q₁]
    refine eq_of_restrict_cover W (fun y => ?_) fun i => ?_
    · obtain ⟨u, r⟩ := y
      by_cases a : r ≤ 0
      · exact ⟨0, m0 u r a⟩
      by_cases b : 1 ≤ r
      · exact ⟨2, m1 u r b⟩
      exact ⟨1, show 0 < r ∧ r < 1 from ⟨not_le.1 a, not_le.1 b⟩⟩
    · fin_cases i
      exacts [c0, cm, c1]
  let _ : ChartedSpace (ManifoldHalfSpace (n + 1)) K := σ₀.chartedSpace
  have win1 : Φ.restrict ⟨univ ×ˢ Ioo (-2 : ℝ) (-1), isOpen_univ.prod isOpen_Ioo⟩
      = Φ2.restrict ⟨univ ×ˢ Ioo (-2 : ℝ) (-1), isOpen_univ.prod isOpen_Ioo⟩ := by
    set W : Opens (K × ℝ) := ⟨univ ×ˢ Ioo (-2 : ℝ) (-1), isOpen_univ.prod isOpen_Ioo⟩ with hW
    have v : IsOpenEmbedding (Subtype.val : W → K × ℝ) := W.isOpen.isOpenEmbedding_subtypeVal
    have e : (Hx : K × ℝ → K × ℝ) ∘ (Subtype.val : W → K × ℝ) = Subtype.val :=
      funext fun w => Hxlow _ (by
        have := w.2.2.2
        linarith)
    change Φ.comap _ v = Φ2.comap _ v
    rw [hΦ2, comap_comp]
    simp only [e]
    exact (low _ v fun w => P₀m _ (by
      have := w.2.2.2
      linarith)).symm
  have win2 : Φ2.restrict ⟨univ ×ˢ Ioo (1 : ℝ) 2, isOpen_univ.prod isOpen_Ioo⟩
      = (σ.prod lineStructure).restrict ⟨univ ×ˢ Ioo (1 : ℝ) 2, isOpen_univ.prod isOpen_Ioo⟩ := by
    set W : Opens (K × ℝ) := ⟨univ ×ˢ Ioo (1 : ℝ) 2, isOpen_univ.prod isOpen_Ioo⟩ with hW
    have v : IsOpenEmbedding (Subtype.val : W → K × ℝ) := W.isOpen.isOpenEmbedding_subtypeVal
    set k : K × ℝ ≃ₜ K × ℝ := κB.prodCongr (Homeomorph.refl ℝ) with hk
    have e : (Hx : K × ℝ → K × ℝ) ∘ (Subtype.val : W → K × ℝ) = k ∘ Subtype.val :=
      funext fun w => Hxhigh w.1.1 w.1.2 w.2.2.1.le
    change Φ2.comap _ v = (σ.prod lineStructure).comap _ v
    rw [hΦ2, comap_comp]
    simp only [e]
    rw [high _ (k.isOpenEmbedding.comp v) fun w => DP ⟨mem_univ _, le_of_lt w.2.2.1⟩]
    have p : (σ₀.prod lineStructure).comap k k.isOpenEmbedding = σ.prod lineStructure := by
      have a := comap_prod σ₀ lineStructure κB.isOpenEmbedding IsOpenEmbedding.id
      rw [DiffStructure.comap_id] at a
      exact a
    rw [← p, comap_comp]
  obtain ⟨Γa, ca, ra⟩ := windowblind (by omega) Φ Φ2 (show (-2 : ℝ) < -1 by norm_num) win1 U ρ ρ
    hρ prodU
  have σprod : (σ.prod lineStructure).comap (Prod.map Subtype.val id) jo = ρ.prod lineStructure := by
    rw [comap_prod σ lineStructure vU IsOpenEmbedding.id, DiffStructure.comap_id, ← σU]
    rfl
  obtain ⟨Γb, cb, rb⟩ := windowblind (by omega) Φ2 (σ.prod lineStructure)
    (show (1 : ℝ) < 2 by norm_num) win2 U ρ ρ prodU σprod
  obtain ⟨Γ, cΓ, rΓ⟩ := Γa.exists_trans (snoc_model n) Γb ca cb
  exact ⟨σ, σU, Γ, cΓ, rΓ _ (U.isOpen.prod isOpen_univ) ra rb⟩

end Main

end Novikov
