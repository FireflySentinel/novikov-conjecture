module

public import Novikov.SmoothCobordism.Whitney.Ambient

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] {g : ChartMetric EV V}

omit [FiniteDimensional ℝ EV] in
theorem christoffel_smul (G : EV → EV →L[ℝ] EV →L[ℝ] ℝ) (y : EV) (s : ℝ) (v : EV) :
    christoffel G y (s • v) (s • v) = (s * s) • christoffel G y v v := by
  have h : koszul G y (s • v) (s • v) = (s * s) • koszul G y v v := by
    refine ContinuousLinearMap.ext fun c => ?_
    simp only [koszul_apply, smul_apply, map_smul, smul_eq_mul]
    ring
  rw [christoffel, christoffel, h, map_smul]

omit [FiniteDimensional ℝ EV] in
theorem IsGeodesicAt.comp_mul {γ : ℝ → V} {s t : ℝ} (h : IsGeodesicAt g γ (s * t)) :
    IsGeodesicAt g (fun r => γ (s * r)) t := by
  obtain ⟨hc, c, hmem, v, hv⟩ := h
  have hm : Tendsto (fun r : ℝ => s * r) (𝓝 t) (𝓝 (s * t)) := (continuous_const_mul s).tendsto t
  refine ⟨ContinuousAt.comp (x := t) (f := fun r => s * r) hc hm, c, hmem,
    fun r => s • v (s * r), ?_⟩
  filter_upwards [hm.eventually hv] with r hr
  have hd : HasDerivAt (fun r : ℝ => s * r) s r := by
    simpa using (hasDerivAt_id r).const_mul s
  refine ⟨hr.1.scomp r hd, ?_⟩
  refine ((hr.2.scomp r hd).const_smul s).congr_deriv ?_
  rw [christoffel_smul, smul_neg, smul_neg, smul_smul]

variable (A : Ambient EV V)

namespace Ambient

def lift (x : V) (ξ : EuclideanSpace ℝ (Fin A.N)) : EV :=
  A.coleft x (chartAt EV x x) ξ

def expA (g : ChartMetric EV V) (x : V) (ξ : EuclideanSpace ℝ (Fin A.N)) : V :=
  expMap g x (A.lift x ξ)

variable [IsManifold 𝓘(ℝ, EV) ∞ V]

theorem diff_coleft {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target)
    (ξ : EuclideanSpace ℝ (Fin A.N)) :
    A.diff c y (A.coleft c y ξ) = A.proj ((chartAt EV c).symm y) ξ :=
  (A.proj_eq hy ξ).symm

theorem coleft_proj {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target)
    (ξ : EuclideanSpace ℝ (Fin A.N)) :
    A.coleft c y (A.proj ((chartAt EV c).symm y) ξ) = A.coleft c y ξ := by
  rw [A.proj_eq hy, A.coleft_diff hy]

theorem lift_eq_chartChange {c x : V} (hx : x ∈ (chartAt EV c).source)
    (ξ : EuclideanSpace ℝ (Fin A.N)) :
    A.lift x ξ = fderiv ℝ (chartChange EV c x) (chartAt EV c x)
      (A.coleft c (chartAt EV c x) ξ) := by
  have hy : chartAt EV c x ∈ (chartAt EV c).target := (chartAt EV c).map_source hx
  have hyx : (chartAt EV c).symm (chartAt EV c x) = x := (chartAt EV c).left_inv hx
  have hmem : chartAt EV c x ∈ (chartChange EV c x).source :=
    mem_chartChange_source.mpr ⟨hy, by rw [hyx]; exact mem_chart_source EV x⟩
  have hτ : chartChange EV c x (chartAt EV c x) = chartAt EV x x := by
    change chartAt EV x ((chartAt EV c).symm (chartAt EV c x)) = _
    rw [hyx]
  have ht : chartAt EV x x ∈ (chartAt EV x).target := mem_chart_target EV x
  have hxx : (chartAt EV x).symm (chartAt EV x x) = x :=
    (chartAt EV x).left_inv (mem_chart_source EV x)
  have h1 := DFunLike.congr_fun (A.diff_chartChange hmem) (A.coleft c (chartAt EV c x) ξ)
  rw [ContinuousLinearMap.comp_apply, hτ, A.diff_coleft hy, hyx] at h1
  have h2 := congrArg (A.coleft x (chartAt EV x x)) h1
  rw [A.coleft_diff ht] at h2
  have h3 := A.coleft_proj ht ξ
  rw [hxx] at h3
  rw [lift, ← h3, h2]

omit [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem lift_smul (x : V) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin A.N)) :
    A.lift x (s • ξ) = s • A.lift x ξ := map_smul _ _ _

theorem exists_expA_chart [T2Space V] (g : ChartMetric EV V) (x₀ : V) :
    ∃ W : Set (V × EuclideanSpace ℝ (Fin A.N)), IsOpen W ∧ (x₀, 0) ∈ W ∧
      ContMDiffOn (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) 𝓘(ℝ, EV) ∞
        (fun p => A.expA g p.1 p.2) W ∧
      ∀ p ∈ W, ∃ γ, IsGeodesicSegment g p.1 (A.lift p.1 p.2) γ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t = A.expA g p.1 (t • p.2)) := by
  obtain ⟨O, hO, h0, hsub, Ψ, hΨ, hΨ0, h⟩ := exists_expMap_chart g x₀
  set e := chartAt EV x₀ with he
  set m : V × EuclideanSpace ℝ (Fin A.N) → EV × EV :=
    fun p => (e p.1, A.coleft x₀ (e p.1) p.2) with hm
  have hmc : ContMDiffOn (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) 𝓘(ℝ, EV × EV) ∞ m
      (e.source ×ˢ univ) := by
    have h1 : ContMDiffOn (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) 𝓘(ℝ, EV) ∞
        (fun p : V × EuclideanSpace ℝ (Fin A.N) => e p.1) (e.source ×ˢ univ) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := x₀)).comp contMDiffOn_fst fun p hp => hp.1
    have h2 : ContMDiffOn (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV) ∞
        (fun p : V × EuclideanSpace ℝ (Fin A.N) => A.coleft x₀ (e p.1)) (e.source ×ˢ univ) :=
      (A.contDiffOn_coleft x₀).contMDiffOn.comp h1 fun p hp => e.map_source hp.1
    exact h1.prodMk_space (h2.clm_apply contMDiffOn_snd)
  set W : Set (V × EuclideanSpace ℝ (Fin A.N)) := (e.source ×ˢ univ) ∩ m ⁻¹' O with hW
  have hWo : IsOpen W :=
    hmc.continuousOn.isOpen_inter_preimage (e.open_source.prod isOpen_univ) hO
  have hW0 : (x₀, (0 : EuclideanSpace ℝ (Fin A.N))) ∈ W := by
    refine ⟨⟨mem_chart_source EV x₀, mem_univ _⟩, ?_⟩
    change (e x₀, A.coleft x₀ (e x₀) 0) ∈ O
    rw [map_zero]
    exact h0
  have hkey : ∀ p ∈ W, ∃ γ, IsGeodesicSegment g p.1 (A.lift p.1 p.2) γ ∧
      γ 1 = e.symm (Ψ (m p) 1).1 := by
    intro p hp
    have hps : p.1 ∈ e.source := hp.1.1
    have hpx : e.symm (m p).1 = p.1 := e.left_inv hps
    obtain ⟨-, hseg, -⟩ := h (m p) hp.2
    rw [hpx] at hseg
    have hl : A.lift p.1 p.2 = fderiv ℝ (chartChange EV x₀ p.1) (m p).1 (m p).2 :=
      A.lift_eq_chartChange hps p.2
    rw [← hl] at hseg
    exact ⟨_, hseg, rfl⟩
  have hexp : ∀ p ∈ W, A.expA g p.1 p.2 = e.symm (Ψ (m p) 1).1 := by
    intro p hp
    obtain ⟨γ, hγ, h1⟩ := hkey p hp
    exact hγ.expMap_eq.trans h1
  refine ⟨W ∩ {p | ∀ t ∈ Icc (0 : ℝ) 1, (p.1, t • p.2) ∈ W}, ?_, ?_, ?_, fun p hp => ?_⟩
  · refine hWo.inter (isOpen_iff_mem_nhds.mpr fun p hp => ?_)
    have : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1, (q.1, t • q.2) ∈ W := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      have hc : Continuous fun z : (V × EuclideanSpace ℝ (Fin A.N)) × ℝ =>
          (z.1.1, z.2 • z.1.2) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (hWo.mem_nhds (hp t ht))
    exact this
  · refine ⟨hW0, fun t _ => ?_⟩
    change (x₀, t • (0 : EuclideanSpace ℝ (Fin A.N))) ∈ W
    rw [smul_zero]
    exact hW0
  · have hstep : ContMDiffOn (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) 𝓘(ℝ, EV) ∞
        (fun p => e.symm (Ψ (m p) 1).1) W := by
      have h1 : ContDiff ℝ ∞ fun q : EV × EV => (Ψ q 1).1 :=
        (hΨ.comp (contDiff_id.prodMk contDiff_const)).fst
      have h2 : ContMDiffOn (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) 𝓘(ℝ, EV) ∞
          (fun p => (Ψ (m p) 1).1) W :=
        h1.contMDiff.comp_contMDiffOn (hmc.mono inter_subset_left)
      exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (x := x₀)).comp h2 fun p hp =>
        (h (m p) hp.2).1 1 ⟨by norm_num, by norm_num⟩
    exact (hstep.mono inter_subset_left).congr fun p hp => hexp p hp.1
  · obtain ⟨γ, hγ, -⟩ := hkey p hp.1
    refine ⟨γ, hγ, fun t ht => ?_⟩
    have hseg : IsGeodesicSegment g p.1 (A.lift p.1 (t • p.2)) fun r => γ (t * r) := by
      refine ⟨by rw [mul_zero, hγ.apply_zero], ?_, fun r hr => ?_⟩
      · have h0 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
        have hs : γ 0 ∈ (chartAt EV p.1).source := by
          rw [hγ.apply_zero]
          exact mem_chart_source EV p.1
        have hd := ((hγ.isGeodesicAt 0 h0).hasDerivAt hs).self_of_nhds.1
        rw [hγ.deriv_zero] at hd
        have hm : HasDerivAt (fun r : ℝ => t * r) t 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul t
        have hd' : HasDerivAt (chartAt EV p.1 ∘ γ) (A.lift p.1 p.2) (t * 0) := by
          rwa [mul_zero]
        rw [A.lift_smul]
        exact (hd'.scomp 0 hm).deriv
      · refine (hγ.isGeodesicAt (t * r) ?_).comp_mul
        have h1 : |t * r| ≤ |r| := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg r) ht.2
        exact abs_lt.mp (h1.trans_lt (abs_lt.mpr hr))
    change γ t = expMap g p.1 (A.lift p.1 (t • p.2))
    rw [hseg.expMap_eq, mul_one]

theorem expA_zero [T2Space V] (g : ChartMetric EV V) (x : V) : A.expA g x 0 = x := by
  obtain ⟨W, -, h0, -, h⟩ := A.exists_expA_chart g x
  obtain ⟨γ, hγ, hv⟩ := h _ h0
  have h1 := hv 0 ⟨le_rfl, zero_le_one⟩
  rw [zero_smul] at h1
  exact h1.symm.trans hγ.apply_zero

theorem contMDiffAt_expA [T2Space V] (g : ChartMetric EV V) (x : V) :
    ContMDiffAt (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) 𝓘(ℝ, EV) ∞
      (fun p => A.expA g p.1 p.2) (x, 0) := by
  obtain ⟨W, hW, h0, hc, -⟩ := A.exists_expA_chart g x
  exact hc.contMDiffAt (hW.mem_nhds h0)

theorem hasDerivAt_e_expA [T2Space V] (g : ChartMetric EV V) (x : V)
    (ξ : EuclideanSpace ℝ (Fin A.N)) :
    HasDerivAt (fun s : ℝ => A.e (A.expA g x (s • ξ))) (A.proj x ξ) 0 := by
  obtain ⟨W, hW, h0, hc, h⟩ := A.exists_expA_chart g x
  have hcont : ContinuousAt (fun s : ℝ => ((x, s • ξ) : V × EuclideanSpace ℝ (Fin A.N))) 0 := by
    fun_prop
  have hmem : (x, (0 : ℝ) • ξ) ∈ W := by
    rw [zero_smul]
    exact h0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.preimage_mem_nhds (hW.mem_nhds hmem))
  set a : ℝ := δ / 2 with ha
  have ha0 : 0 < a := half_pos hδ
  have haW : (x, a • ξ) ∈ W := by
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos ha0]
    exact half_lt_self hδ
  obtain ⟨γ, hγ, hv⟩ := h _ haW
  have h00 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hs : γ 0 ∈ (chartAt EV x).source := by
    rw [hγ.apply_zero]
    exact mem_chart_source EV x
  have hd := ((hγ.isGeodesicAt 0 h00).hasDerivAt hs).self_of_nhds.1
  rw [hγ.deriv_zero] at hd
  have h1 : chartAt EV x (γ 0) = chartAt EV x x := by rw [hγ.apply_zero]
  have h2 := A.hasFDerivAt_comp_symm (c := x) (y := chartAt EV x x) (mem_chart_target EV x)
  have h2' : HasFDerivAt (A.e ∘ (chartAt EV x).symm) (A.diff x (chartAt EV x x))
      ((chartAt EV x ∘ γ) 0) := by
    change HasFDerivAt _ _ (chartAt EV x (γ 0))
    rw [h1]
    exact h2
  have h3 : HasDerivAt (fun r => A.e ((chartAt EV x).symm (chartAt EV x (γ r))))
      (A.diff x (chartAt EV x x) (A.lift x (a • ξ))) 0 := h2'.comp_hasDerivAt 0 hd
  have hsrc : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ (chartAt EV x).source :=
    (hγ.isGeodesicAt 0 h00).1.preimage_mem_nhds ((chartAt EV x).open_source.mem_nhds hs)
  have h4 : HasDerivAt (fun r => A.e (γ r)) (A.diff x (chartAt EV x x) (A.lift x (a • ξ))) 0 := by
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with r hr
    rw [(chartAt EV x).left_inv hr]
  have h5 : A.diff x (chartAt EV x x) (A.lift x (a • ξ)) = a • A.proj x ξ := by
    have hxx : (chartAt EV x).symm (chartAt EV x x) = x :=
      (chartAt EV x).left_inv (mem_chart_source EV x)
    rw [lift, A.diff_coleft (mem_chart_target EV x), hxx, map_smul]
  rw [h5] at h4
  have h6 : HasDerivAt (fun s : ℝ => s / a) a⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const a
  have h7 : HasDerivAt (fun r => A.e (γ r)) (a • A.proj x ξ) ((0 : ℝ) / a) := by
    rwa [zero_div]
  have h8 := h7.scomp 0 h6
  rw [smul_smul, inv_mul_cancel₀ ha0.ne', one_smul] at h8
  have h9 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), A.e (γ (s / a)) = A.e (A.expA g x (s • ξ)) := by
    filter_upwards [Ico_mem_nhdsGE ha0] with s hs'
    rw [hv (s / a) ⟨div_nonneg hs'.1 ha0.le, (div_le_one ha0).mpr hs'.2.le⟩, smul_smul,
      div_mul_cancel₀ s ha0.ne']
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => A.e (A.expA g x (s • ξ))) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) ∞
        (fun s : ℝ => ((x, s • ξ) : V × EuclideanSpace ℝ (Fin A.N))) 0 :=
      contMDiffAt_const.prodMk (contDiffAt_id.smul contDiffAt_const).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ (fun s : ℝ => A.expA g x (s • ξ)) 0 :=
      ContMDiffAt.comp (x := (0 : ℝ)) (f := fun s : ℝ => ((x, s • ξ) : V × _))
        (hc.contMDiffAt (hW.mem_nhds hmem)) h1
    exact ((A.contMDiff.contMDiffAt.comp 0 h2).contDiffAt).differentiableAt (by simp)
  have h10 := hdiff.hasDerivAt
  have h11 : HasDerivWithinAt (fun s : ℝ => A.e (A.expA g x (s • ξ))) (A.proj x ξ) (Ici 0) 0 := by
    refine h8.hasDerivWithinAt.congr_of_eventuallyEq (h9.mono fun s hs => hs.symm) ?_
    change A.e (A.expA g x ((0 : ℝ) • ξ)) = A.e (γ ((0 : ℝ) / a))
    rw [zero_smul, zero_div, A.expA_zero, hγ.apply_zero]
  rw [(uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h10.hasDerivWithinAt h11] at h10
  exact h10

theorem eventually_isometry_fixes [T2Space V] {T : V → V} {O : Set V} (hT : IsIsometryOn g T O)
    {x₀ : V} (hx₀ : x₀ ∈ O) :
    ∀ᶠ p in 𝓝 ((x₀, 0) : V × EuclideanSpace ℝ (Fin A.N)), T p.1 = p.1 →
      fderiv ℝ (chartAt EV p.1 ∘ T ∘ (chartAt EV p.1).symm) (chartAt EV p.1 p.1)
        (A.lift p.1 p.2) = A.lift p.1 p.2 →
      T (A.expA g p.1 p.2) = A.expA g p.1 p.2 := by
  obtain ⟨W, hW, h0, hc, h⟩ := A.exists_expA_chart g x₀
  have hstay : ∀ᶠ p in 𝓝 ((x₀, 0) : V × EuclideanSpace ℝ (Fin A.N)),
      ∀ t ∈ Icc (0 : ℝ) 1, (p.1, t • p.2) ∈ W ∧ A.expA g p.1 (t • p.2) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hm : Continuous fun z : (V × EuclideanSpace ℝ (Fin A.N)) × ℝ => (z.1.1, z.2 • z.1.2) := by
      fun_prop
    have hmem : (x₀, t • (0 : EuclideanSpace ℝ (Fin A.N))) ∈ W := by
      rw [smul_zero]
      exact h0
    have h1 := hm.continuousAt.preimage_mem_nhds (x := ((x₀, 0), t)) (hW.mem_nhds hmem)
    have h2 : ContinuousAt (fun z : (V × EuclideanSpace ℝ (Fin A.N)) × ℝ =>
        A.expA g z.1.1 (z.2 • z.1.2)) ((x₀, 0), t) :=
      ContinuousAt.comp (x := ((x₀, 0), t))
        (g := fun p : V × EuclideanSpace ℝ (Fin A.N) => A.expA g p.1 p.2)
        (hc.continuousOn.continuousAt (hW.mem_nhds hmem)) hm.continuousAt
    have h3 : A.expA g x₀ (t • (0 : EuclideanSpace ℝ (Fin A.N))) ∈ O := by
      rw [smul_zero, A.expA_zero]
      exact hx₀
    filter_upwards [h1, h2.preimage_mem_nhds (hT.isOpen.mem_nhds h3)] with z a b
    exact ⟨a, b⟩
  filter_upwards [hstay] with p hp hfix hd
  have hpW : p ∈ W := by
    have := (hp 1 ⟨zero_le_one, le_rfl⟩).1
    rwa [one_smul] at this
  obtain ⟨γ, hγ, hv⟩ := h p hpW
  have hγO : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O := fun t ht => by
    rw [hv t ht]
    exact (hp t ht).2
  have h00 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h10 : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  set J : Set ℝ := Ioo (-2 : ℝ) 2 ∩ γ ⁻¹' O with hJ
  obtain ⟨K, hKo, hKc, hKI, hKJ⟩ : ∃ K : Set ℝ, IsOpen K ∧ IsPreconnected K ∧
      Icc (0 : ℝ) 1 ⊆ K ∧ K ⊆ J := by
    have hJo : IsOpen J := by
      refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_Ioo hT.isOpen
      exact fun t ht => (hγ.isGeodesicAt t ht).1.continuousWithinAt
    have hIJ : Icc (0 : ℝ) 1 ⊆ J := fun t ht =>
      ⟨⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩, hγO t ht⟩
    obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hJo hIJ
    refine ⟨Ioo (-δ) (1 + δ), isOpen_Ioo, isPreconnected_Ioo,
      fun t ht => ⟨lt_of_lt_of_le (neg_neg_of_pos hδ) ht.1,
        lt_of_le_of_lt ht.2 (lt_add_of_pos_right 1 hδ)⟩, fun t ht => hsub ?_⟩
    rw [mem_thickening_iff]
    rcases lt_or_ge t 0 with h | h
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg h]
      linarith [ht.1]
    rcases le_or_gt t 1 with h1 | h1
    · exact ⟨t, ⟨h, h1⟩, by rw [dist_self]; exact hδ⟩
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]
      linarith [ht.2]
  have h0K : (0 : ℝ) ∈ K := hKI ⟨le_rfl, zero_le_one⟩
  have h1K : (1 : ℝ) ∈ K := hKI ⟨zero_le_one, le_rfl⟩
  have hs : γ 0 ∈ (chartAt EV p.1).source := by
    rw [hγ.apply_zero]
    exact mem_chart_source EV p.1
  have hTγ : ∀ s ∈ K, IsGeodesicAt g (T ∘ γ) s := fun s hs =>
    (hγ.isGeodesicAt s (hKJ hs).1).comp_isometry hT (hKJ hs).2
  have heq : EqOn (T ∘ γ) γ K := by
    refine eqOn_of_isGeodesicAt hKc hTγ (fun s hs => hγ.isGeodesicAt s (hKJ hs).1) h0K ?_
      (c := p.1) ?_ ?_
    · change T (γ 0) = γ 0
      rw [hγ.apply_zero, hfix]
    · change T (γ 0) ∈ _
      rw [hγ.apply_zero, hfix]
      exact mem_chart_source EV p.1
    · have hd1 := ((hγ.isGeodesicAt 0 h00).hasDerivAt hs).self_of_nhds.1
      rw [hγ.deriv_zero] at hd1
      have hy : chartAt EV p.1 (γ 0) = chartAt EV p.1 p.1 := by rw [hγ.apply_zero]
      set τ := chartAt EV p.1 ∘ T ∘ (chartAt EV p.1).symm with hτ
      have hmem : chartAt EV p.1 p.1 ∈ (chartAt EV p.1).target ∩
          (chartAt EV p.1).symm ⁻¹' (O ∩ T ⁻¹' (chartAt EV p.1).source) := by
        refine ⟨mem_chart_target EV p.1, ?_⟩
        rw [mem_preimage, (chartAt EV p.1).left_inv (mem_chart_source EV p.1)]
        refine ⟨?_, ?_⟩
        · have := hγO 0 ⟨le_rfl, zero_le_one⟩
          rwa [hγ.apply_zero] at this
        · rw [mem_preimage, hfix]
          exact mem_chart_source EV p.1
      have hτd : DifferentiableAt ℝ τ (chartAt EV p.1 (γ 0)) := by
        rw [hy]
        refine ((hT.contDiffOn p.1 p.1).contDiffAt (IsOpen.mem_nhds ?_ hmem)).differentiableAt
          (by simp)
        exact (chartAt EV p.1).isOpen_inter_preimage_symm
          (hT.continuousOn.isOpen_inter_preimage hT.isOpen (chartAt EV p.1).open_source)
      have h2 := hτd.hasFDerivAt.comp_hasDerivAt 0 hd1
      rw [hy, hd] at h2
      have h3 : chartAt EV p.1 ∘ (T ∘ γ) =ᶠ[𝓝 0] τ ∘ (chartAt EV p.1 ∘ γ) := by
        have : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ (chartAt EV p.1).source :=
          (hγ.isGeodesicAt 0 h00).1.preimage_mem_nhds ((chartAt EV p.1).open_source.mem_nhds hs)
        filter_upwards [this] with r hr
        change chartAt EV p.1 (T (γ r)) =
          chartAt EV p.1 (T ((chartAt EV p.1).symm (chartAt EV p.1 (γ r))))
        rw [(chartAt EV p.1).left_inv hr]
      rw [(h2.congr_of_eventuallyEq h3).deriv]
      exact hγ.deriv_zero.symm ▸ rfl
  have h := heq h1K
  change T (γ 1) = γ 1 at h
  have h1 := hv 1 ⟨zero_le_one, le_rfl⟩
  rw [one_smul] at h1
  rwa [h1] at h

end Ambient

end Novikov.SmoothCobordism.Whitney
