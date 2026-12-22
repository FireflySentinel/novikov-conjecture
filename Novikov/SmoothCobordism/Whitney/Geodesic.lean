module

public import Novikov.SmoothCobordism.Whitney.Christoffel
public import Novikov.SmoothCobordism.Whitney.GlobalFlow
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff NNReal

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace V] [ChartedSpace E V]

variable (E) in
def chartChange (c c' : V) : OpenPartialHomeomorph E E :=
  (chartAt E c).symm.trans (chartAt E c')

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mem_chartChange_source {c c' : V} {y : E} :
    y ∈ (chartChange E c c').source ↔
      y ∈ (chartAt E c).target ∧ (chartAt E c).symm y ∈ (chartAt E c').source :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_chartChange [IsManifold 𝓘(ℝ, E) ∞ V] (c c' : V) :
    ContDiffOn ℝ ∞ (chartChange E c c') (chartChange E c c').source := by
  have h := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E)) (chart_mem_atlas E c)
    (chart_mem_atlas E c')
  have := h.1
  simpa [contDiffPregroupoid, chartChange] using this

variable (E V) in
structure ChartMetric where
  form : V → E → E →L[ℝ] E →L[ℝ] ℝ
  isMetricOn : ∀ c : V, IsMetricOn (form c) (chartAt E c).target
  compat : ∀ c c' : V, ∀ y ∈ (chartChange E c c').source, ∀ a b,
    form c y a b = form c' (chartChange E c c' y) (fderiv ℝ (chartChange E c c') y a)
      (fderiv ℝ (chartChange E c c') y b)

structure IsIsometryOn (g : ChartMetric E V) (A : V → V) (O : Set V) : Prop where
  isOpen : IsOpen O
  continuousOn : ContinuousOn A O
  contDiffOn : ∀ c c' : V, ContDiffOn ℝ ∞ (chartAt E c' ∘ A ∘ (chartAt E c).symm)
    ((chartAt E c).target ∩ (chartAt E c).symm ⁻¹' (O ∩ A ⁻¹' (chartAt E c').source))
  pull : ∀ c c' : V, ∀ y ∈ (chartAt E c).target ∩
      (chartAt E c).symm ⁻¹' (O ∩ A ⁻¹' (chartAt E c').source), ∀ a b,
    g.form c y a b = g.form c' (chartAt E c' (A ((chartAt E c).symm y)))
      (fderiv ℝ (chartAt E c' ∘ A ∘ (chartAt E c).symm) y a)
      (fderiv ℝ (chartAt E c' ∘ A ∘ (chartAt E c).symm) y b)

omit [FiniteDimensional ℝ E] in
theorem IsIsometryOn.id [IsManifold 𝓘(ℝ, E) ∞ V] (g : ChartMetric E V) :
    IsIsometryOn g id univ := by
  have hset : ∀ c c' : V, (chartAt E c).target ∩
      (chartAt E c).symm ⁻¹' (univ ∩ _root_.id ⁻¹' (chartAt E c').source) =
        (chartChange E c c').source := by
    intro c c'
    simp only [preimage_id_eq, _root_.id_eq, univ_inter]
    rfl
  refine ⟨isOpen_univ, continuousOn_id, fun c c' => ?_, fun c c' y hy a b => ?_⟩
  · rw [hset]
    exact contDiffOn_chartChange c c'
  · rw [hset] at hy
    exact g.compat c c' y hy a b

def IsGeodesicIn (g : ChartMetric E V) (γ : ℝ → V) (c : V) (t : ℝ) : Prop :=
  γ t ∈ (chartAt E c).source ∧ ∃ v : ℝ → E, ∀ᶠ s in 𝓝 t,
    HasDerivAt (chartAt E c ∘ γ) (v s) s ∧
      HasDerivAt v (-christoffel (g.form c) (chartAt E c (γ s)) (v s) (v s)) s

def IsGeodesicAt (g : ChartMetric E V) (γ : ℝ → V) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ∃ c, IsGeodesicIn g γ c t

variable {g : ChartMetric E V} {γ δ : ℝ → V} {t : ℝ}

theorem IsGeodesicIn.comp_isometry {A : V → V} {O : Set V} (hA : IsIsometryOn g A O)
    (hγ : ContinuousAt γ t) {c c' : V} (h : IsGeodesicIn g γ c t) (hO : γ t ∈ O)
    (hc' : A (γ t) ∈ (chartAt E c').source) : IsGeodesicIn g (A ∘ γ) c' t := by
  obtain ⟨hc, v, hv⟩ := h
  set τ : E → E := chartAt E c' ∘ A ∘ (chartAt E c).symm with hτ
  set Ω : Set E := (chartAt E c).target ∩ (chartAt E c).symm ⁻¹' (O ∩ A ⁻¹' (chartAt E c').source)
    with hΩ
  have hΩo : IsOpen Ω :=
    (chartAt E c).isOpen_inter_preimage_symm
      (hA.continuousOn.isOpen_inter_preimage hA.isOpen (chartAt E c').open_source)
  have hτc : ContDiffOn ℝ ∞ τ Ω := hA.contDiffOn c c'
  have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E c).source ∧ γ s ∈ O ∧
      A (γ s) ∈ (chartAt E c').source := by
    have h1 := hγ.preimage_mem_nhds ((chartAt E c).open_source.mem_nhds hc)
    have h2 := hγ.preimage_mem_nhds (hA.isOpen.mem_nhds hO)
    have h3 : ContinuousAt (A ∘ γ) t :=
      (hA.continuousOn.continuousAt (hA.isOpen.mem_nhds hO)).comp hγ
    have h4 := h3.preimage_mem_nhds ((chartAt E c').open_source.mem_nhds hc')
    filter_upwards [h1, h2, h4] with s a b d
    exact ⟨a, b, d⟩
  refine ⟨hc', fun s => fderiv ℝ τ (chartAt E c (γ s)) (v s), ?_⟩
  filter_upwards [hv.eventually_nhds, hmem.eventually_nhds] with s hs hm
  obtain ⟨hu, hw⟩ := hs.self_of_nhds
  obtain ⟨m1, m2, m3⟩ := hm.self_of_nhds
  set u : ℝ → E := chartAt E c ∘ γ with hudef
  have huΩ : ∀ r, γ r ∈ (chartAt E c).source → γ r ∈ O → A (γ r) ∈ (chartAt E c').source →
      u r ∈ Ω := by
    intro r a b d
    refine ⟨(chartAt E c).map_source a, ?_⟩
    change (chartAt E c).symm (chartAt E c (γ r)) ∈ O ∩ A ⁻¹' (chartAt E c').source
    rw [(chartAt E c).left_inv a]
    exact ⟨b, d⟩
  have hsΩ : u s ∈ Ω := huΩ s m1 m2 m3
  have hτs : ContDiffAt ℝ ∞ τ (u s) := hτc.contDiffAt (hΩo.mem_nhds hsΩ)
  have htr : ∀ r, γ r ∈ (chartAt E c).source → chartAt E c' (A (γ r)) = τ (u r) := by
    intro r a
    change _ = chartAt E c' (A ((chartAt E c).symm (chartAt E c (γ r))))
    rw [(chartAt E c).left_inv a]
  have h1 : HasDerivAt (chartAt E c' ∘ (A ∘ γ)) (fderiv ℝ τ (u s) (v s)) s := by
    have := (hτs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hu
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hm] with r hr
    exact htr r hr.1
  refine ⟨h1, ?_⟩
  have hD : HasDerivAt (fun r => fderiv ℝ τ (u r))
      (fderiv ℝ (fderiv ℝ τ) (u s) (v s)) s :=
    ((hτs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s hu
  refine (hD.clm_apply hw).congr_deriv ?_
  have hG : IsMetricOn (g.form c) Ω :=
    ⟨(g.isMetricOn c).contDiffOn.mono inter_subset_left,
      fun y hy => (g.isMetricOn c).symm y hy.1, fun y hy => (g.isMetricOn c).pos y hy.1⟩
  have key := hG.christoffel_transform (g.isMetricOn c') hΩo (chartAt E c').open_target hτc
    (fun y hy => (chartAt E c').map_source hy.2.2) (fun y hy a b => hA.pull c c' y hy a b) hsΩ
    (v s) (v s)
  have hpt : τ (u s) = chartAt E c' (A (γ s)) := (htr s m1).symm
  change _ = -christoffel (g.form c') (chartAt E c' (A (γ s))) _ _
  rw [show chartAt E c (γ s) = u s from rfl, map_neg, key, hpt]
  abel

theorem IsGeodesicAt.isGeodesicIn [IsManifold 𝓘(ℝ, E) ∞ V] (h : IsGeodesicAt g γ t) {c : V}
    (hc : γ t ∈ (chartAt E c).source) : IsGeodesicIn g γ c t := by
  obtain ⟨hγ, c₀, h₀⟩ := h
  exact h₀.comp_isometry (IsIsometryOn.id g) hγ (mem_univ _) hc

theorem IsGeodesicAt.comp_isometry [IsManifold 𝓘(ℝ, E) ∞ V] {A : V → V} {O : Set V}
    (hA : IsIsometryOn g A O) (h : IsGeodesicAt g γ t) (hO : γ t ∈ O) :
    IsGeodesicAt g (A ∘ γ) t := by
  obtain ⟨hγ, c, hc⟩ := h
  exact ⟨(hA.continuousOn.continuousAt (hA.isOpen.mem_nhds hO)).comp hγ, A (γ t),
    hc.comp_isometry hA hγ hO (mem_chart_source E _)⟩

theorem IsGeodesicAt.hasDerivAt [IsManifold 𝓘(ℝ, E) ∞ V] (h : IsGeodesicAt g γ t) {c : V}
    (hc : γ t ∈ (chartAt E c).source) :
    ∀ᶠ s in 𝓝 t, HasDerivAt (chartAt E c ∘ γ) (deriv (chartAt E c ∘ γ) s) s ∧
      HasDerivAt (deriv (chartAt E c ∘ γ))
        (-christoffel (g.form c) (chartAt E c (γ s)) (deriv (chartAt E c ∘ γ) s)
          (deriv (chartAt E c ∘ γ) s)) s := by
  obtain ⟨-, v, hv⟩ := h.isGeodesicIn hc
  filter_upwards [hv.eventually_nhds] with s hs
  have he : deriv (chartAt E c ∘ γ) =ᶠ[𝓝 s] v := by
    filter_upwards [hs] with r hr
    exact hr.1.deriv
  obtain ⟨h1, h2⟩ := hs.self_of_nhds
  rw [he.self_of_nhds]
  exact ⟨h1, h2.congr_of_eventuallyEq he⟩

theorem contDiffOn_geodesicField (g : ChartMetric E V) (c : V) :
    ContDiffOn ℝ ∞ (fun p : E × E => (p.2, -christoffel (g.form c) p.1 p.2 p.2))
      ((chartAt E c).target ×ˢ univ) := by
  have h : IsOpen ((chartAt E c).target ×ˢ (univ : Set E)) :=
    (chartAt E c).open_target.prod isOpen_univ
  exact contDiffOn_snd.prodMk ((g.isMetricOn c).contDiffOn_christoffel (chartAt E c).open_target h
    contDiffOn_fst contDiffOn_snd contDiffOn_snd fun p hp => hp.1).neg

theorem eqOn_of_isGeodesicAt [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V] {J : Set ℝ}
    (hJc : IsPreconnected J) (hγ : ∀ s ∈ J, IsGeodesicAt g γ s) (hδ : ∀ s ∈ J, IsGeodesicAt g δ s)
    (ht : t ∈ J) (h0 : γ t = δ t) {c : V} (hc : γ t ∈ (chartAt E c).source)
    (h1 : deriv (chartAt E c ∘ γ) t = deriv (chartAt E c ∘ δ) t) : EqOn γ δ J := by
  set S : Set ℝ := {s | γ s = δ s ∧ ∀ᶠ r in 𝓝 s, γ r = δ r} with hS
  have hlocal : ∀ s ∈ J, γ s = δ s → ∀ c : V, γ s ∈ (chartAt E c).source →
      deriv (chartAt E c ∘ γ) s = deriv (chartAt E c ∘ δ) s → ∀ᶠ r in 𝓝 s, γ r = δ r := by
    intro s hs he c hc hd
    set F : E × E → E × E := fun p => (p.2, -christoffel (g.form c) p.1 p.2 p.2) with hF
    have hcδ : δ s ∈ (chartAt E c).source := he ▸ hc
    set p₀ : E × E := (chartAt E c (γ s), deriv (chartAt E c ∘ γ) s) with hp₀
    have hFc : ContDiffAt ℝ 1 F p₀ :=
      ((contDiffOn_geodesicField g c).contDiffAt
        (((chartAt E c).open_target.prod isOpen_univ).mem_nhds
          ⟨(chartAt E c).map_source hc, mem_univ _⟩)).of_le (by simp)
    obtain ⟨K, U, hU, hK⟩ := hFc.exists_lipschitzOnWith
    set α : ℝ → E × E := fun r => (chartAt E c (γ r), deriv (chartAt E c ∘ γ) r) with hα
    set β : ℝ → E × E := fun r => (chartAt E c (δ r), deriv (chartAt E c ∘ δ) r) with hβ
    have hαd : ∀ᶠ r in 𝓝 s, HasDerivAt α (F (α r)) r := by
      filter_upwards [(hγ s hs).hasDerivAt hc] with r hr
      exact hr.1.prodMk hr.2
    have hβd : ∀ᶠ r in 𝓝 s, HasDerivAt β (F (β r)) r := by
      filter_upwards [(hδ s hs).hasDerivAt hcδ] with r hr
      exact hr.1.prodMk hr.2
    have h0 : α s = β s := by
      change (chartAt E c (γ s), _) = (chartAt E c (δ s), _)
      rw [he, show deriv (chartAt E c ∘ γ) s = deriv (chartAt E c ∘ δ) s from hd]
    have hαU : ∀ᶠ r in 𝓝 s, α r ∈ U :=
      hαd.self_of_nhds.continuousAt.preimage_mem_nhds hU
    have hβU : ∀ᶠ r in 𝓝 s, β r ∈ U :=
      hβd.self_of_nhds.continuousAt.preimage_mem_nhds (h0 ▸ hU)
    have h := ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => U)
      (Eventually.of_forall fun _ => hK) (hαd.and hαU) (hβd.and hβU) h0
    have hsγ : ∀ᶠ r in 𝓝 s, γ r ∈ (chartAt E c).source :=
      (hγ s hs).1.preimage_mem_nhds ((chartAt E c).open_source.mem_nhds hc)
    have hsδ : ∀ᶠ r in 𝓝 s, δ r ∈ (chartAt E c).source :=
      (hδ s hs).1.preimage_mem_nhds ((chartAt E c).open_source.mem_nhds hcδ)
    filter_upwards [h, hsγ, hsδ] with r hr a b
    exact (chartAt E c).injOn a b (congrArg Prod.fst hr)
  have htS : t ∈ S := ⟨h0, hlocal t ht h0 c hc h1⟩
  have hsub : J ⊆ S := by
    refine hJc.subset_of_closure_inter_subset (u := S) ?_ ⟨t, ht, htS⟩ ?_
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      filter_upwards [hs.2.eventually_nhds, hs.2] with r hr he
      exact ⟨he, hr⟩
    · rintro s ⟨hsS, hsJ⟩
      have hne : (𝓝[S] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hsS
      have he : γ s = δ s := by
        refine tendsto_nhds_unique ((hγ s hsJ).1.tendsto.mono_left (nhdsWithin_le_nhds (s := S)))
          (((hδ s hsJ).1.tendsto.mono_left (nhdsWithin_le_nhds (s := S))).congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hr.1.symm
      set c' := γ s with hc'
      have hcs : γ s ∈ (chartAt E c').source := mem_chart_source E _
      have hcsδ : δ s ∈ (chartAt E c').source := he ▸ hcs
      have hv : ∀ α : ℝ → V, IsGeodesicAt g α s → α s ∈ (chartAt E c').source →
          Tendsto (deriv (chartAt E c' ∘ α)) (𝓝[S] s) (𝓝 (deriv (chartAt E c' ∘ α) s)) :=
        fun α hα hαs =>
          (hα.hasDerivAt hαs).self_of_nhds.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hd : deriv (chartAt E c' ∘ γ) s = deriv (chartAt E c' ∘ δ) s := by
        refine tendsto_nhds_unique (hv γ (hγ s hsJ) hcs) ((hv δ (hδ s hsJ) hcsδ).congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with r hr
        have : chartAt E c' ∘ δ =ᶠ[𝓝 r] chartAt E c' ∘ γ := by
          filter_upwards [hr.2] with q hq
          exact congrArg (chartAt E c') hq.symm
        exact this.deriv_eq
      exact ⟨he, hlocal s hsJ he c' hcs hd⟩
  exact fun s hs => (hsub hs).1

theorem exists_geodesic_family [IsManifold 𝓘(ℝ, E) ∞ V] (g : ChartMetric E V) (x₀ : V) :
    ∃ O : Set (E × E), IsOpen O ∧ (chartAt E x₀ x₀, (0 : E)) ∈ O ∧
      O ⊆ (chartAt E x₀).target ×ˢ univ ∧ ∃ Ψ : E × E → ℝ → E × E, ContDiff ℝ ∞ (uncurry Ψ) ∧
        (∀ p, Ψ p 0 = p) ∧ ∀ p ∈ O, ∀ t ∈ Ioo (-2 : ℝ) 2,
          (Ψ p t).1 ∈ (chartAt E x₀).target ∧
          HasDerivAt (fun s => (Ψ p s).1) (Ψ p t).2 t ∧
          IsGeodesicAt g (fun s => (chartAt E x₀).symm (Ψ p s).1) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set e := chartAt E x₀ with he
  set y₀ := e x₀ with hy₀
  have hy₀t : y₀ ∈ e.target := mem_chart_target E x₀
  have hΩ : IsOpen (e.target ×ˢ (univ : Set E)) := e.open_target.prod isOpen_univ
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ (y₀, 0) ⟨hy₀t, mem_univ _⟩
  let χ : ContDiffBump ((y₀, 0) : E × E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set F : E × E → E × E := fun p => (p.2, -christoffel (g.form x₀) p.1 p.2 p.2) with hF
  set Z : E × E → E × E := fun p => χ p • F p with hZ
  have hsupp : tsupport χ ⊆ e.target ×ˢ (univ : Set E) := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (show r / 2 < r by linarith)).trans hrΩ
  have hZc : ContDiff ℝ ∞ Z := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p ∈ tsupport χ
    · exact χ.contDiff.contDiffAt.smul
        ((contDiffOn_geodesicField g x₀).contDiffAt (hΩ.mem_nhds (hsupp hp)))
    · refine (contDiffAt_const (c := (0 : E × E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
      simp only [hZ, image_eq_zero_of_notMem_tsupport hq, zero_smul]
  have hZs : HasCompactSupport Z := χ.hasCompactSupport.smul_right
  obtain ⟨Φ, hΦ, hΦ0, hΦd⟩ := exists_global_flow hZc hZs
  have hZ0 : Z (y₀, 0) = 0 := by
    have : F (y₀, 0) = 0 := by
      have h0 : christoffel (g.form x₀) y₀ (0 : E) 0 = 0 := by
        have hk : koszul (g.form x₀) y₀ (0 : E) 0 = 0 := by
          refine ContinuousLinearMap.ext fun d => ?_
          rw [koszul_apply]
          simp
        rw [christoffel, hk, map_zero]
      simp only [hF, h0, neg_zero, Prod.mk_zero_zero]
    simp only [hZ, this, smul_zero]
  have hrest : ∀ t, Φ (y₀, 0) t = (y₀, 0) := by
    obtain ⟨K, hK⟩ := (hZc.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
      hZs one_ne_zero
    intro t
    have h : Φ (y₀, 0) = fun _ => (y₀, 0) :=
      ODE_solution_unique_univ (v := fun _ => Z) (s := fun _ => univ) (K := K) (t₀ := 0)
        (fun _ => hK.lipschitzOnWith) (fun t => ⟨hΦd _ t, mem_univ _⟩)
        (fun t => ⟨by rw [hZ0]; exact hasDerivAt_const t _, mem_univ _⟩) (hΦ0 _)
    exact congrFun h t
  have hstay : ∀ᶠ p in 𝓝 ((y₀, 0) : E × E), p ∈ ball ((y₀, 0) : E × E) (r / 4) ∧
      ∀ t ∈ Icc (-2 : ℝ) 2, Φ p t ∈ ball ((y₀, 0) : E × E) (r / 4) := by
    have hb : ∀ᶠ p in 𝓝 ((y₀, 0) : E × E), p ∈ ball ((y₀, 0) : E × E) (r / 4) :=
      ball_mem_nhds _ (by positivity)
    refine hb.and (isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_)
    have h : ContinuousAt (uncurry Φ) ((y₀, 0), t) := hΦ.continuous.continuousAt
    refine h.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
    change Φ (y₀, 0) t ∈ _
    rw [hrest]
    exact mem_ball_self (by positivity)
  obtain ⟨O, hO, hOo, hOm⟩ := _root_.eventually_nhds_iff.mp hstay
  have hball : ball ((y₀, 0) : E × E) (r / 4) ⊆ e.target ×ˢ (univ : Set E) :=
    (ball_subset_ball (by linarith)).trans hrΩ
  refine ⟨O, hOo, hOm, fun p hp => hball (hO p hp).1, Φ, hΦ, hΦ0, fun p hp t ht => ?_⟩
  have hin : ∀ s ∈ Ioo (-2 : ℝ) 2, Φ p s ∈ ball ((y₀, 0) : E × E) (r / 4) := fun s hs =>
    (hO p hp).2 s (Ioo_subset_Icc_self hs)
  have hsol : ∀ s ∈ Ioo (-2 : ℝ) 2, HasDerivAt (Φ p) (F (Φ p s)) s := by
    intro s hs
    refine (hΦd p s).congr_deriv ?_
    have h1 : χ (Φ p s) = 1 :=
      χ.one_of_mem_closedBall (ball_subset_closedBall (hin s hs))
    simp only [hZ, h1, one_smul]
  have htar : ∀ s ∈ Ioo (-2 : ℝ) 2, (Φ p s).1 ∈ e.target := fun s hs => (hball (hin s hs)).1
  have h1 : ∀ s ∈ Ioo (-2 : ℝ) 2, HasDerivAt (fun s => (Φ p s).1) (Φ p s).2 s := fun s hs =>
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s (hsol s hs)
  refine ⟨htar t ht, h1 t ht, ?_, x₀, ?_, fun s => (Φ p s).2, ?_⟩
  · exact ContinuousAt.comp (x := t) (f := fun s => (Φ p s).1) (e.continuousAt_symm (htar t ht))
      (h1 t ht).continuousAt
  · exact e.map_target (htar t ht)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hchart : e ∘ (fun s => e.symm (Φ p s).1) =ᶠ[𝓝 s] fun s => (Φ p s).1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with q hq
    exact e.right_inv (htar q hq)
  refine ⟨(h1 s hs).congr_of_eventuallyEq hchart, ?_⟩
  have h2 : HasDerivAt (fun s => (Φ p s).2) (F (Φ p s)).2 s :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt s (hsol s hs)
  refine h2.congr_deriv ?_
  change _ = -christoffel (g.form x₀) (e (e.symm (Φ p s).1)) _ _
  rw [e.right_inv (htar s hs)]

structure IsGeodesicSegment (g : ChartMetric E V) (x : V) (w : E) (γ : ℝ → V) : Prop where
  apply_zero : γ 0 = x
  deriv_zero : deriv (chartAt E x ∘ γ) 0 = w
  isGeodesicAt : ∀ t ∈ Ioo (-2 : ℝ) 2, IsGeodesicAt g γ t

open Classical in
def expMap (g : ChartMetric E V) (x : V) (w : E) : V :=
  if h : ∃ γ, IsGeodesicSegment g x w γ then h.choose 1 else x

theorem IsGeodesicSegment.eqOn [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V] {x : V} {w : E}
    (hγ : IsGeodesicSegment g x w γ) (hδ : IsGeodesicSegment g x w δ) :
    EqOn γ δ (Ioo (-2 : ℝ) 2) := by
  have h0 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  refine eqOn_of_isGeodesicAt isPreconnected_Ioo hγ.isGeodesicAt hδ.isGeodesicAt h0
    (hγ.apply_zero.trans hδ.apply_zero.symm) (c := x) ?_ (hγ.deriv_zero.trans hδ.deriv_zero.symm)
  rw [hγ.apply_zero]
  exact mem_chart_source E x

theorem IsGeodesicSegment.expMap_eq [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V] {x : V} {w : E}
    (hγ : IsGeodesicSegment g x w γ) : expMap g x w = γ 1 := by
  have h : ∃ γ, IsGeodesicSegment g x w γ := ⟨γ, hγ⟩
  rw [expMap, dite_eq_left h]
  exact h.choose_spec.eqOn hγ ⟨by norm_num, by norm_num⟩

theorem exists_expMap_chart [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V] (g : ChartMetric E V) (x₀ : V) :
    ∃ O : Set (E × E), IsOpen O ∧ (chartAt E x₀ x₀, (0 : E)) ∈ O ∧
      O ⊆ (chartAt E x₀).target ×ˢ univ ∧ ∃ Ψ : E × E → ℝ → E × E, ContDiff ℝ ∞ (uncurry Ψ) ∧
        (∀ p, Ψ p 0 = p) ∧ ∀ p ∈ O,
          (∀ t ∈ Ioo (-2 : ℝ) 2, (Ψ p t).1 ∈ (chartAt E x₀).target) ∧
          IsGeodesicSegment g ((chartAt E x₀).symm p.1)
            (fderiv ℝ (chartChange E x₀ ((chartAt E x₀).symm p.1)) p.1 p.2)
            (fun t => (chartAt E x₀).symm (Ψ p t).1) ∧
          expMap g ((chartAt E x₀).symm p.1)
            (fderiv ℝ (chartChange E x₀ ((chartAt E x₀).symm p.1)) p.1 p.2) =
              (chartAt E x₀).symm (Ψ p 1).1 := by
  obtain ⟨O, hO, h0, hsub, Ψ, hΨ, hΨ0, h⟩ := exists_geodesic_family g x₀
  refine ⟨O, hO, h0, hsub, Ψ, hΨ, hΨ0, fun p hp => ?_⟩
  set e := chartAt E x₀ with he
  have h00 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hp1 : p.1 ∈ e.target := (hsub hp).1
  set x := e.symm p.1 with hx
  set γ : ℝ → V := fun t => e.symm (Ψ p t).1 with hγ
  have hseg : IsGeodesicSegment g x (fderiv ℝ (chartChange E x₀ x) p.1 p.2) γ := by
    refine ⟨?_, ?_, fun t ht => (h p hp t ht).2.2⟩
    · simp only [hγ, hΨ0, hx]
    have hmem : p.1 ∈ (chartChange E x₀ x).source :=
      mem_chartChange_source.mpr ⟨hp1, mem_chart_source E x⟩
    have hd : DifferentiableAt ℝ (chartChange E x₀ x) p.1 :=
      ((contDiffOn_chartChange x₀ x).contDiffAt
        ((chartChange E x₀ x).open_source.mem_nhds hmem)).differentiableAt (by simp)
    have h1 := (h p hp 0 h00).2.1
    rw [hΨ0] at h1
    have h2 : HasFDerivAt (chartChange E x₀ x) (fderiv ℝ (chartChange E x₀ x) p.1) (Ψ p 0).1 := by
      rw [hΨ0]
      exact hd.hasFDerivAt
    have h3 := h2.comp_hasDerivAt 0 h1
    exact h3.deriv
  exact ⟨fun t ht => (h p hp t ht).1, hseg, hseg.expMap_eq⟩

end Novikov.SmoothCobordism.Whitney
