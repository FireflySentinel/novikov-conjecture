module

public import Novikov.SmoothStructure.ProductTheorem.Standard

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure Windowblind

def expTime (r : ℝ) : EuclideanHalfSpace 1 :=
  ⟨EuclideanSpace.single 0 (Real.exp r), by
    rw [PiLp.single_apply, ite_eq_left rfl]
    exact (Real.exp_pos r).le⟩

theorem expTime_apply (r : ℝ) : (expTime r).1 0 = Real.exp r := by
  change EuclideanSpace.single (0 : Fin 1) (Real.exp r) 0 = _
  rw [PiLp.single_apply, ite_eq_left rfl]

theorem half_one_ext {x y : EuclideanHalfSpace 1} (h : x.1 0 = y.1 0) : x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact h

theorem continuous_time : Continuous fun x : EuclideanHalfSpace 1 => x.1 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val

theorem contDiff_single_exp :
    ContDiff ℝ ∞ fun r : ℝ => EuclideanSpace.single (0 : Fin 1) (Real.exp r) := by
  have e : (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) (Real.exp r))
      = fun r => Real.exp r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext r
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simp
  rw [e]
  exact Real.contDiff_exp.smul contDiff_const

theorem isOpenEmbedding_expTime : IsOpenEmbedding expTime := by
  have Ro : IsOpen {x : EuclideanHalfSpace 1 | 0 < x.1 0} :=
    isOpen_lt continuous_const continuous_time
  have c : Continuous expTime := by
    refine Continuous.subtype_mk ?_ _
    exact contDiff_single_exp.continuous
  let h : ℝ ≃ₜ {x : EuclideanHalfSpace 1 | 0 < x.1 0} :=
    { toFun := fun r => ⟨expTime r, by
        change 0 < (expTime r).1 0
        rw [expTime_apply]
        exact Real.exp_pos r⟩
      invFun := fun x => Real.log (x.1.1 0)
      left_inv := fun r => by
        change Real.log ((expTime r).1 0) = r
        rw [expTime_apply, Real.log_exp]
      right_inv := fun x => by
        refine Subtype.ext (half_one_ext ?_)
        change (expTime (Real.log (x.1.1 0))).1 0 = x.1.1 0
        rw [expTime_apply, Real.exp_log x.2]
      continuous_toFun := c.subtype_mk fun r => by
        change 0 < (expTime r).1 0
        rw [expTime_apply]
        exact Real.exp_pos r
      continuous_invFun := (continuous_time.comp continuous_subtype_val).log fun x => ne_of_gt x.2 }
  exact Ro.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

section Lift

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W]

def expChart : OpenPartialHomeomorph (ModelProd H ℝ) (ModelProd H (EuclideanHalfSpace 1)) :=
  haveI : Nonempty (EuclideanHalfSpace 1) := ⟨expTime 0⟩
  (OpenPartialHomeomorph.refl H).prod (isOpenEmbedding_expTime.toOpenPartialHomeomorph expTime)

theorem expChart_source : (expChart (H := H)).source = univ := by
  have : Nonempty (EuclideanHalfSpace 1) := ⟨expTime 0⟩
  simp [expChart]

theorem expChart_apply (p : ModelProd H ℝ) : expChart p = (p.1, expTime p.2) := rfl

theorem expChart_symm (h : H) (r : ℝ) : expChart.symm (h, expTime r) = (h, r) := by
  have m : ((h, r) : ModelProd H ℝ) ∈ (expChart (H := H)).source := by
    rw [expChart_source]
    exact mem_univ _
  exact expChart.left_inv m

theorem expChart_mem_target {p : ModelProd H (EuclideanHalfSpace 1)} (h : p ∈ expChart.target) :
    0 < p.2.1 0 ∧ expChart.symm p = (p.1, Real.log (p.2.1 0)) := by
  have b := expChart.right_inv h
  set q := expChart.symm p with hq
  rw [expChart_apply] at b
  have b1 : q.1 = p.1 := congrArg Prod.fst b
  have b2 : expTime q.2 = p.2 := congrArg Prod.snd b
  have e : p.2.1 0 = Real.exp q.2 := by rw [← b2, expTime_apply]
  refine ⟨e ▸ Real.exp_pos _, Prod.ext b1 ?_⟩
  change q.2 = Real.log (p.2.1 0)
  rw [e, Real.log_exp]

theorem contDiffOn_lift (t : OpenPartialHomeomorph (ModelProd H ℝ) (ModelProd H ℝ))
    (ht : ContDiffOn ℝ ∞ ((I.prod 𝓘(ℝ, ℝ)) ∘ t ∘ (I.prod 𝓘(ℝ, ℝ)).symm)
      ((I.prod 𝓘(ℝ, ℝ)).symm ⁻¹' t.source ∩ range (I.prod 𝓘(ℝ, ℝ)))) :
    ContDiffOn ℝ ∞ ((I.prod (𝓡∂ 1)) ∘ (expChart.symm.trans (t.trans expChart)) ∘
        (I.prod (𝓡∂ 1)).symm)
      ((I.prod (𝓡∂ 1)).symm ⁻¹' (expChart.symm.trans (t.trans expChart)).source
        ∩ range (I.prod (𝓡∂ 1))) := by
  set J := I.prod (𝓡∂ 1) with hJ
  set J' := I.prod 𝓘(ℝ, ℝ) with hJ'
  set D := J.symm ⁻¹' (expChart.symm.trans (t.trans expChart)).source ∩ range J with hD
  let P : E × EuclideanSpace ℝ (Fin 1) → E × ℝ := fun w => (w.1, Real.log (w.2 0))
  have pos : ∀ w ∈ D, 0 < w.2 0 ∧ (I.symm w.1, Real.log (w.2 0)) ∈ t.source ∧ w.1 ∈ range I := by
    rintro w ⟨hw, hr⟩
    have m : J.symm w ∈ expChart.symm.source
        ∩ expChart.symm ⁻¹' (t.trans expChart).source := by
      rw [← OpenPartialHomeomorph.trans_source]
      exact hw
    obtain ⟨y, rfl⟩ := hr
    rw [J.left_inv] at m
    obtain ⟨p, e⟩ := expChart_mem_target m.1
    have wy : (J y).2 0 = y.2.1 0 := rfl
    rw [wy]
    refine ⟨p, ?_, mem_range_self _⟩
    have s := m.2
    rw [mem_preimage, e, OpenPartialHomeomorph.trans_source] at s
    have i : I.symm (J y).1 = y.1 := I.left_inv y.1
    rw [i]
    exact s.1
  have Ps : ContDiffOn ℝ ∞ P D := by
    have c : ContDiff ℝ ∞ fun w : E × EuclideanSpace ℝ (Fin 1) => w.2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
    exact contDiff_fst.contDiffOn.prodMk (c.contDiffOn.log fun w hw => (pos w hw).1.ne')
  have maps : MapsTo P D (J'.symm ⁻¹' t.source ∩ range J') := by
    intro w hw
    obtain ⟨-, s, h⟩ := pos w hw
    refine ⟨s, ?_⟩
    obtain ⟨y, hy⟩ := h
    exact ⟨(y, Real.log (w.2 0)), Prod.ext hy rfl⟩
  have f := ht.comp Ps maps
  let L : E × ℝ →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  have g1 : ContDiffOn ℝ ∞ (fun w => ((J' ∘ t ∘ J'.symm) (P w)).1) D := f.fst
  have g2 : ContDiffOn ℝ ∞ (fun w => EuclideanSpace.single (0 : Fin 1)
      (Real.exp ((J' ∘ t ∘ J'.symm) (P w)).2)) D := by
    exact contDiff_single_exp.comp_contDiffOn f.snd
  refine (g1.prodMk g2).congr fun w hw => ?_
  obtain ⟨p, -, ⟨y, hy⟩⟩ := pos w hw
  have e1 : J.symm w = (I.symm w.1, (𝓡∂ 1).symm w.2) := rfl
  have e2 : ((𝓡∂ 1).symm w.2).1 0 = w.2 0 := by
    have m : w.2 ∈ range (𝓡∂ 1) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact p.le
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) ((𝓡∂ 1).right_inv m)
  have e3 : J.symm w = (I.symm w.1, expTime (Real.log (w.2 0))) := by
    rw [e1]
    refine Prod.ext rfl (half_one_ext ?_)
    change ((𝓡∂ 1).symm w.2).1 0 = (expTime (Real.log (w.2 0))).1 0
    rw [e2, expTime_apply, Real.exp_log p]
  change J (expChart (t (expChart.symm (J.symm w)))) = _
  rw [e3, expChart_symm]
  rfl

theorem lift_mem_groupoid {t : OpenPartialHomeomorph (ModelProd H ℝ) (ModelProd H ℝ)}
    (ht : t ∈ contDiffGroupoid ∞ (I.prod 𝓘(ℝ, ℝ))) :
    expChart.symm.trans (t.trans expChart) ∈ contDiffGroupoid ∞ (I.prod (𝓡∂ 1)) := by
  refine ⟨contDiffOn_lift I t ht.1, ?_⟩
  have e : (expChart.symm.trans (t.trans expChart)).symm
      = expChart.symm.trans (t.symm.trans expChart) := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.trans_assoc]
  have s : (expChart.symm.trans (t.trans expChart)).target
      = (expChart.symm.trans (t.symm.trans expChart)).source := by
    rw [← e]
    rfl
  have h := contDiffOn_lift I t.symm ht.2
  change ContDiffOn ℝ ∞ ((I.prod (𝓡∂ 1)) ∘ (expChart.symm.trans (t.trans expChart)).symm ∘
      (I.prod (𝓡∂ 1)).symm)
    ((I.prod (𝓡∂ 1)).symm ⁻¹' (expChart.symm.trans (t.trans expChart)).target
      ∩ range (I.prod (𝓡∂ 1)))
  rw [s, e]
  exact h

@[implicit_reducible]
def liftCharted (σ : DiffStructure (I.prod 𝓘(ℝ, ℝ)) W) :
    ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W where
  atlas := (fun c => c.trans expChart) '' σ.atlas
  chartAt x := (σ.cover x).choose.trans expChart
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.trans_source, expChart_source, preimage_univ, inter_univ]
    exact (σ.cover x).choose_spec.2
  chart_mem_atlas x := ⟨_, (σ.cover x).choose_spec.1, rfl⟩

theorem liftCharted_isManifold (σ : DiffStructure (I.prod 𝓘(ℝ, ℝ)) W) :
    letI := liftCharted I σ
    IsManifold (I.prod (𝓡∂ 1)) ∞ W := by
  let _ := liftCharted I σ
  have : HasGroupoid W (contDiffGroupoid ∞ (I.prod (𝓡∂ 1))) := by
    refine ⟨?_⟩
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have m := lift_mem_groupoid I (σ.compatible a ha b hb)
    have e : (a.trans expChart).symm.trans (b.trans expChart)
        = expChart.symm.trans ((a.symm.trans b).trans expChart) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
      simp only [OpenPartialHomeomorph.trans_assoc]
    rw [e]
    exact m
  exact IsManifold.mk' _ _ _

def liftInterior (σ : DiffStructure (I.prod 𝓘(ℝ, ℝ)) W) : DiffStructure (I.prod (𝓡∂ 1)) W :=
  letI := liftCharted I σ
  haveI := liftCharted_isManifold I σ
  ofChartedSpace (I.prod (𝓡∂ 1)) W

theorem mem_liftInterior (σ : DiffStructure (I.prod 𝓘(ℝ, ℝ)) W)
    {c : OpenPartialHomeomorph W (ModelProd H ℝ)} (hc : c ∈ σ.atlas) :
    c.trans expChart ∈ (liftInterior I σ).atlas := by
  let _ := liftCharted I σ
  have := liftCharted_isManifold I σ
  exact IsManifold.subset_maximalAtlas (I := I.prod (𝓡∂ 1)) (n := ∞)
    (show c.trans expChart ∈ ChartedSpace.atlas (H := ModelProd H (EuclideanHalfSpace 1)) (M := W)
      from ⟨c, hc, rfl⟩)

theorem smooth_of_lift (σ : DiffStructure (I.prod 𝓘(ℝ, ℝ)) W) :
    (liftInterior I σ).Smooth σ id := by
  refine smooth_of_charts fun x => ?_
  obtain ⟨c, hc, hx⟩ := σ.cover x
  have src : x ∈ (c.trans expChart).source := by
    rw [OpenPartialHomeomorph.trans_source, expChart_source, preimage_univ, inter_univ]
    exact hx
  have val : (c.trans expChart) x = ((c x).1, expTime (c x).2) := rfl
  refine ⟨c.trans expChart, mem_liftInterior I σ hc, c, hc,
    fun p => (p.1, Real.log (p.2.1 0)), src, ?_, ?_, ?_⟩
  · have p : 0 < ((c.trans expChart) x).2.1 0 := by
      rw [val, expTime_apply]
      exact Real.exp_pos _
    have sl : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun x : EuclideanHalfSpace 1 => Real.log (x.1 0))
        ((c.trans expChart) x).2 := by
      have a : ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
          fun x : EuclideanHalfSpace 1 => x.1 := (𝓡∂ 1).contMDiff
      have b : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
          (fun v : EuclideanSpace ℝ (Fin 1) => Real.log (v 0)) ((c.trans expChart) x).2.1 :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt).log p.ne').contMDiffAt
      exact b.comp _ (a _)
    have key := (contMDiffAt_fst (I := I) (J := 𝓡∂ 1) (n := ∞)
      (p := (((c.trans expChart) x).1, ((c.trans expChart) x).2))).prodMk
        (sl.comp (((c.trans expChart) x).1, ((c.trans expChart) x).2)
          (contMDiffAt_snd (I := I) (J := 𝓡∂ 1)))
    rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at key
    exact key
  · change ((((c.trans expChart) x).1, Real.log (((c.trans expChart) x).2.1 0)) : ModelProd H ℝ)
      ∈ c.target
    rw [val]
    change ((c x).1, Real.log ((expTime (c x).2).1 0)) ∈ c.target
    rw [expTime_apply, Real.log_exp]
    exact c.map_source hx
  · filter_upwards [c.open_source.mem_nhds hx] with y hy
    change y = c.symm ((c y).1, Real.log ((expTime (c y).2).1 0))
    rw [expTime_apply, Real.log_exp]
    exact (c.left_inv hy).symm

theorem smooth_to_lift (σ : DiffStructure (I.prod 𝓘(ℝ, ℝ)) W) :
    σ.Smooth (liftInterior I σ) id := by
  refine smooth_of_charts fun x => ?_
  obtain ⟨c, hc, hx⟩ := σ.cover x
  have src : x ∈ (c.trans expChart).source := by
    rw [OpenPartialHomeomorph.trans_source, expChart_source, preimage_univ, inter_univ]
    exact hx
  refine ⟨c, hc, c.trans expChart, mem_liftInterior I σ hc, fun p => (p.1, expTime p.2), hx,
    ?_, (c.trans expChart).map_source src, ?_⟩
  · have s : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ expTime := by
      intro r
      refine contMDiffAt_iff_target.2 ⟨isOpenEmbedding_expTime.continuous.continuousAt, ?_⟩
      have e : extChartAt (𝓡∂ 1) (expTime r) ∘ expTime
          = fun s => EuclideanSpace.single (0 : Fin 1) (Real.exp s) := rfl
      rw [e]
      exact contDiff_single_exp.contMDiff.contMDiffAt
    have key := (contMDiffAt_fst (I := I) (J := 𝓘(ℝ, ℝ)) (n := ∞)
      (p := ((c x).1, (c x).2))).prodMk
        ((s _).comp ((c x).1, (c x).2) (contMDiffAt_snd (I := I) (J := 𝓘(ℝ, ℝ))))
    rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at key
    exact key
  · filter_upwards [c.open_source.mem_nhds hx] with y hy
    change y = (c.trans expChart).symm ((c y).1, expTime (c y).2)
    change y = c.symm (expChart.symm (expChart (c y)))
    rw [expChart.left_inv (by rw [expChart_source]; exact mem_univ _)]
    exact (c.left_inv hy).symm

end Lift

section Smooth

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

theorem smooth_into_comap {α : DiffStructure I M} {β : DiffStructure J P} {i : N → P}
    (hi : IsOpenEmbedding i) {f : M → N} (h : α.Smooth β (i ∘ f)) :
    α.Smooth (β.comap i hi) f := by
  cases isEmpty_or_nonempty N
  · let _ := α.chartedSpace
    let _ := (β.comap i hi).chartedSpace
    intro x
    exact isEmptyElim (f x)
  have k := Smooth.compOn (β.smoothOn_invFun_comap hi) hi.isOpen_range h fun x => mem_range_self _
  have e : invFun i ∘ i ∘ f = f := funext fun x => leftInverse_invFun hi.injective (f x)
  rwa [e] at k

end Smooth

section Ends

variable {n : ℕ} {U : Type*} [TopologicalSpace U]

theorem smoothOn_projIcc_line :
    lineStructure.SmoothOn interval (projIcc (0 : ℝ) 1 zero_le_one) (Ioo 0 1) :=
  smoothOn_ofChartedSpace isOpen_Ioo
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).mono Ioo_subset_Icc_self)

theorem smooth_line_interval (σ : DiffStructure (manifoldModel (n + 1)) U)
    (Q : Opens (U × unitInterval))
    (hQ : ∀ z ∈ Q, 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1)
    (j : IsOpenEmbedding fun z : Q => (z.1.1, (z.1.2 : ℝ))) :
    ((σ.prod lineStructure).comap _ j).Smooth ((σ.prod interval).restrict Q) id ∧
      ((σ.prod interval).restrict Q).Smooth ((σ.prod lineStructure).comap _ j) id := by
  have v : IsOpenEmbedding (Subtype.val : Q → U × unitInterval) :=
    Q.isOpen.isOpenEmbedding_subtypeVal
  constructor
  · refine smooth_into_comap v ?_
    have c := (σ.prod lineStructure).smooth_comap j
    have a : ((σ.prod lineStructure).comap _ j).Smooth σ fun z : Q => z.1.1 :=
      (smooth_fst σ lineStructure).comp c
    have b : ((σ.prod lineStructure).comap _ j).Smooth lineStructure fun z : Q => (z.1.2 : ℝ) :=
      (smooth_snd σ lineStructure).comp c
    have d := Smooth.compOn smoothOn_projIcc_line isOpen_Ioo b fun z => hQ z.1 z.2
    have e : (Subtype.val : Q → U × unitInterval) ∘ id
        = fun z : Q => (z.1.1, projIcc (0 : ℝ) 1 zero_le_one (z.1.2 : ℝ)) := by
      funext z
      exact Prod.ext rfl (projIcc_val zero_le_one z.1.2).symm
    rw [e]
    exact a.prodMk d
  · refine smooth_into_comap j ?_
    have c := (σ.prod interval).smooth_comap v
    exact ((smooth_fst σ interval).comp c).prodMk
      (smooth_val.comp ((smooth_snd σ interval).comp c))

theorem eq_of_smooth_line (σ : DiffStructure (manifoldModel (n + 1)) U)
    (β : DiffStructure (lineModel (n + 1)) (U × ℝ)) (O : Opens (U × ℝ))
    (e : β.restrict O = (σ.prod lineStructure).restrict O)
    (Q : Opens (U × unitInterval)) (hQ : ∀ z ∈ Q, 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1)
    (hO : ∀ z ∈ Q, (z.1, (z.2 : ℝ)) ∈ O)
    (j : IsOpenEmbedding fun z : Q => (z.1.1, (z.1.2 : ℝ)))
    (γ : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) Q)
    (g₁ : γ.Smooth (β.comap _ j) id) (g₂ : (β.comap _ j).Smooth γ id) :
    γ = (σ.prod interval).restrict Q := by
  have k : β.comap _ j = (σ.prod lineStructure).comap _ j :=
    comap_eq_of_eq_restrict e j fun z => hO z.1 z.2
  rw [k] at g₁ g₂
  obtain ⟨a, b⟩ := smooth_line_interval σ Q hQ j
  exact eq_of_smooth_id (a.comp g₁) (g₂.comp b)

theorem exists_concordance_of_product_ends (ρ τ : DiffStructure (manifoldModel (n + 1)) U)
    (β : DiffStructure (lineModel (n + 1)) (U × ℝ)) (O₀ O₁ : Opens (U × ℝ))
    (h₀ : ∀ (u : U) (r : ℝ), r ≤ 1 / 4 → (u, r) ∈ O₀) (h₁ : ∀ u : U, (u, (1 : ℝ)) ∈ O₁)
    (e₀ : β.restrict O₀ = (ρ.prod lineStructure).restrict O₀)
    (e₁ : β.restrict O₁ = (τ.prod lineStructure).restrict O₁) :
    ∃ Θ : ρ.Concordance τ,
      (∃ A : Opens (U × unitInterval), (∀ z : U × unitInterval, (z.2 : ℝ) < 1 / 4 → z ∈ A) ∧
        Θ.total.restrict A = (ρ.prod interval).restrict A) ∧
      (∃ C : Opens (U × unitInterval), (∀ u : U, (u, (1 : unitInterval)) ∈ C) ∧
        Θ.total.restrict C = (τ.prod interval).restrict C) ∧
      ∃ (B : Opens (U × unitInterval))
        (j : IsOpenEmbedding fun z : B => (z.1.1, (z.1.2 : ℝ))),
        (∀ z : U × unitInterval, 0 < (z.2 : ℝ) → (z.2 : ℝ) < 1 → z ∈ B) ∧
        (Θ.total.restrict B).Smooth (β.comap _ j) id ∧
        (β.comap _ j).Smooth (Θ.total.restrict B) id := by
  have tv : Continuous fun z : U × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have pc : Continuous fun z : U × unitInterval => (z.1, (z.2 : ℝ)) := continuous_fst.prodMk tv
  let A : Opens (U × unitInterval) := ⟨{z | (z.2 : ℝ) < 1 / 4}, isOpen_Iio.preimage tv⟩
  let B : Opens (U × unitInterval) := ⟨{z | 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1},
    (isOpen_Ioi.preimage tv).inter (isOpen_Iio.preimage tv)⟩
  let C : Opens (U × unitInterval) := ⟨{z | 1 / 4 < (z.2 : ℝ) ∧ (z.1, (z.2 : ℝ)) ∈ O₁},
    (isOpen_Ioi.preimage tv).inter (O₁.isOpen.preimage pc)⟩
  have emb : ∀ Q : Opens (U × unitInterval), (∀ z ∈ Q, 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1) →
      IsOpenEmbedding fun z : Q => (z.1.1, (z.1.2 : ℝ)) := by
    intro Q hQ
    let R : Set unitInterval := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
    let S : Set ℝ := Ioo 0 1
    have Ro : IsOpen R := (isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)
    let h : R ≃ₜ S :=
      { toFun := fun t => ⟨(t.1 : ℝ), t.2⟩
        invFun := fun r => ⟨⟨r.1, r.2.1.le, r.2.2.le⟩, r.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have o : IsOpenEmbedding fun t : R => ((t : unitInterval) : ℝ) :=
      (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
    let k : Q → U × R := fun z => (z.1.1, ⟨z.1.2, hQ z.1 z.2⟩)
    have ko : IsOpenEmbedding k := by
      refine IsOpenEmbedding.of_comp k (IsOpenEmbedding.id.prodMap Ro.isOpenEmbedding_subtypeVal) ?_
      exact Q.isOpen.isOpenEmbedding_subtypeVal
    exact (IsOpenEmbedding.id.prodMap o).comp ko
  have jB := emb B fun z hz => hz
  set γ := liftInterior (manifoldModel (n + 1)) (β.comap _ jB) with hγ
  have compat : ∀ (σ : DiffStructure (manifoldModel (n + 1)) U) (O : Opens (U × ℝ))
      (_ : β.restrict O = (σ.prod lineStructure).restrict O)
      (Q : Opens (U × unitInterval)) (hQB : Q ≤ B) (_ : ∀ z ∈ Q, (z.1, (z.2 : ℝ)) ∈ O),
      γ.comap (Opens.inclusion hQB) (Opens.isOpenEmbedding_of_le hQB)
        = (σ.prod interval).restrict Q := by
    intro σ O e Q hQB hO
    have hQ : ∀ z ∈ Q, 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 := fun z hz => hQB hz
    have i : IsOpenEmbedding (Opens.inclusion hQB) := Opens.isOpenEmbedding_of_le hQB
    refine eq_of_smooth_line σ β O e Q hQ hO (emb Q hQ) _ ?_ ?_
    · have c : (β.comap _ (emb Q hQ)) = (β.comap _ jB).comap (Opens.inclusion hQB) i := by
        rw [comap_comp]
        rfl
      rw [c]
      refine smooth_into_comap i ?_
      exact (smooth_of_lift _ (β.comap _ jB)).comp (γ.smooth_comap i)
    · have c : (β.comap _ (emb Q hQ)) = (β.comap _ jB).comap (Opens.inclusion hQB) i := by
        rw [comap_comp]
        rfl
      rw [c]
      refine smooth_into_comap i ?_
      exact (smooth_to_lift _ (β.comap _ jB)).comp ((β.comap _ jB).smooth_comap i)
  obtain ⟨G, GA, GB, GC⟩ : ∃ G : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1))
      (U × unitInterval), G.restrict A = (ρ.prod interval).restrict A ∧ G.restrict B = γ ∧
      G.restrict C = (τ.prod interval).restrict C := by
    let W : Fin 3 → Opens (U × unitInterval) := ![A, B, C]
    let θ : ∀ i, DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) (W i) :=
      Fin.cons ((ρ.prod interval).restrict A) (Fin.cons γ (Fin.cons
        ((τ.prod interval).restrict C) finZeroElim))
    have cov : ∀ z : U × unitInterval, ∃ i, z ∈ W i := by
      intro z
      by_cases h : (z.2 : ℝ) < 1 / 4
      · exact ⟨0, h⟩
      by_cases h' : (z.2 : ℝ) < 1
      · exact ⟨1, show 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 by
          exact ⟨by linarith, h'⟩⟩
      have t1 : z.2 = 1 := Subtype.ext (le_antisymm z.2.2.2 (not_lt.1 h'))
      refine ⟨2, ?_, ?_⟩
      · rw [t1, Set.Icc.coe_one]
        norm_num
      · rw [t1]
        exact h₁ z.1
    have c01 : ((ρ.prod interval).restrict A).comap
          (Opens.inclusion (inf_le_left : A ⊓ B ≤ A)) (Opens.isOpenEmbedding_of_le inf_le_left)
        = γ.comap (Opens.inclusion (inf_le_right : A ⊓ B ≤ B))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      rw [compat ρ O₀ e₀ (A ⊓ B) inf_le_right fun z hz => h₀ _ _ (le_of_lt hz.1)]
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    have c12 : γ.comap (Opens.inclusion (inf_le_left : B ⊓ C ≤ B))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = ((τ.prod interval).restrict C).comap (Opens.inclusion (inf_le_right : B ⊓ C ≤ C))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      rw [compat τ O₁ e₁ (B ⊓ C) inf_le_left fun z hz => hz.2.2]
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    have c02 : ((ρ.prod interval).restrict A).comap
          (Opens.inclusion (inf_le_left : A ⊓ C ≤ A)) (Opens.isOpenEmbedding_of_le inf_le_left)
        = ((τ.prod interval).restrict C).comap (Opens.inclusion (inf_le_right : A ⊓ C ≤ C))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      have : IsEmpty (A ⊓ C : Opens (U × unitInterval)) := ⟨fun w => by
        have a : (w.1.2 : ℝ) < 1 / 4 := w.2.1
        have b : 1 / 4 < (w.1.2 : ℝ) := w.2.2.1
        linarith⟩
      exact Subsingleton.elim _ _
    have cmp : ∀ i j, i < j →
        (θ i).comap (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (θ j).comap (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact absurd h (by decide)
        | exact c01
        | exact c02
        | exact c12
    obtain ⟨G, hG⟩ := exists_glue_of_lt W cov θ cmp
    exact ⟨G, hG 0, hG 1, hG 2⟩
  have z0 : ∀ u : U, (u, (0 : unitInterval)) ∈ A := fun u =>
    show ((0 : unitInterval) : ℝ) < 1 / 4 by norm_num
  have z1 : ∀ u : U, (u, (1 : unitInterval)) ∈ C := fun u => by
    refine ⟨show 1 / 4 < ((1 : unitInterval) : ℝ) by norm_num, ?_⟩
    change (u, ((1 : unitInterval) : ℝ)) ∈ O₁
    rw [Set.Icc.coe_one]
    exact h₁ u
  have s0 : ρ.IsSliceOf G 0 := (isSliceOf_prod ρ interval 0).of_restrict_eq GA.symm z0
  have s1 : τ.IsSliceOf G 1 := (isSliceOf_prod τ interval 1).of_restrict_eq GC.symm z1
  have corners : G.HasProductCorners ρ.boundary interval.boundary := by
    refine hasProductCorners_of_cornerChart (k := n) (L := ContinuousLinearEquiv.refl ℝ _)
      (φ := Homeomorph.refl _) (fun _ => rfl) fun z => ?_
    have push : ∀ (W : Opens (U × unitInterval)) (hz : z ∈ W) (P : Prop),
        CornerChart (G.restrict W) ⟨z, hz⟩ P → CornerChart G z P := fun W hz P h =>
      CornerChart.of_comap (z := (⟨z, hz⟩ : W)) W.isOpen.isOpenEmbedding_subtypeVal h
    have ends : ∀ (σ : DiffStructure (manifoldModel (n + 1)) U) (W : Opens (U × unitInterval))
        (hz : z ∈ W), G.restrict W = (σ.prod interval).restrict W →
        CornerChart G z (z.1 ∈ ρ.boundary ∧ z.2 ∈ interval.boundary) := by
      intro σ W hz e
      have c := CornerChart.comap (z := (⟨z, hz⟩ : W)) W.isOpen.isOpenEmbedding_subtypeVal
        (cornerChart_prod σ z)
      change CornerChart ((σ.prod interval).restrict W) ⟨z, hz⟩ _ at c
      rw [← e, boundary_congr σ ρ] at c
      exact push W hz _ c
    by_cases h : (z.2 : ℝ) < 1 / 4
    · exact ends ρ A h GA
    by_cases h' : (z.2 : ℝ) < 1
    swap
    · have t1 : z.2 = 1 := Subtype.ext (le_antisymm z.2.2.2 (not_lt.1 h'))
      have e : z = (z.1, 1) := Prod.ext rfl t1
      exact ends τ C (e ▸ z1 z.1) GC
    have hz : z ∈ B := show 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 from ⟨by linarith, h'⟩
    refine push B hz _ ?_
    rw [GB]
    obtain ⟨c, hc, hx⟩ := (β.comap _ jB).cover ⟨z, hz⟩
    refine ⟨c.trans expChart, mem_liftInterior _ _ hc, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, expChart_source, preimage_univ, inter_univ]
      exact hx
    have no : ¬ (𝓡∂ 1) ((c.trans expChart) ⟨z, hz⟩).2 ∈ frontier (range (𝓡∂ 1)) := by
      rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      change ¬ 0 = (expTime (c ⟨z, hz⟩).2).1 0
      rw [expTime_apply]
      exact (Real.exp_pos _).ne
    have tn : ¬ z.2 ∈ interval.boundary := by
      rw [mem_interval_boundary]
      rintro (t | t)
      · rw [t, Set.Icc.coe_zero] at h
        norm_num at h
      · rw [t, Set.Icc.coe_one] at h'
        exact lt_irrefl _ h'
    exact iff_of_false (fun k => no k.2) fun k => tn k.2
  refine ⟨⟨G, corners, s0, s1⟩, ⟨A, fun _ h => h, GA⟩, ⟨C, z1, GC⟩, B, jB,
    fun _ a b => ⟨a, b⟩, ?_, ?_⟩
  · change (G.restrict B).Smooth _ id
    rw [GB]
    exact smooth_of_lift _ _
  · change (β.comap _ jB).Smooth (G.restrict B) id
    rw [GB]
    exact smooth_to_lift _ _

end Ends

end Novikov
