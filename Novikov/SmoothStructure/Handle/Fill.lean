module

public import Novikov.SmoothStructure.Handle.Relative
public import Novikov.SmoothStructure.Handle.EndCobordism
public import Novikov.SmoothStructure.Handle.SphereDomain
public import Novikov.SmoothStructure.Handle.Coning

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing

theorem ofChartedSpace_restrict {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (O : Opens M) :
    (ofChartedSpace I M).restrict O = ofChartedSpace I O := by
  cases isEmpty_or_nonempty O
  · exact Subsingleton.elim _ _
  have hv : IsOpenEmbedding (Subtype.val : O → M) := O.isOpen.isOpenEmbedding_subtypeVal
  have s1 : (ofChartedSpace I O).Smooth (ofChartedSpace I M) Subtype.val :=
    smooth_ofChartedSpace contMDiff_subtype_val
  refine comap_eq_of_smooth hv s1 (g := invFun Subtype.val)
    (leftInverse_invFun hv.injective) ?_
  rw [show range (Subtype.val : O → M) = O from Subtype.range_coe]
  refine smoothOn_ofChartedSpace_general ?_ O.isOpen
  intro x hx
  have key : ContMDiff I I ∞ (fun y : O => invFun (Subtype.val : O → M) y.1) := by
    have e : (fun y : O => invFun (Subtype.val : O → M) y.1) = id :=
      funext fun y => leftInverse_invFun hv.injective y
    rw [e]
    exact contMDiff_id
  exact ((contMDiffAt_subtype_iff (U := O) (x := ⟨x, hx⟩)).1 (key ⟨x, hx⟩)).contMDiffWithinAt

theorem exists_timeSqueeze {p : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace p) M] [IsManifold (manifoldModel p) ∞ M] {l : ℝ}
    (hl : 0 < l) (hl1 : l < 1) {κ : M → ℝ} (κs : ContMDiff (manifoldModel p) 𝓘(ℝ, ℝ) ∞ κ)
    (κ0 : ∀ x, 0 < κ x) (κ1 : ∀ x, κ x < 1) :
    ∃ ρ : M × unitInterval ≃ₜ M × unitInterval,
      ContMDiff (collarModel p) (collarModel p) ∞ ρ ∧
      ContMDiff (collarModel p) (collarModel p) ∞ ρ.symm ∧
      (∀ z, (ρ z).1 = z.1) ∧ (∀ z, l ≤ (z.2 : ℝ) → ρ z = z) ∧
      (∀ z, (z.2 : ℝ) ≤ l / 3 → ((ρ z).2 : ℝ) = κ z.1 * z.2) ∧
      (∀ z, (ρ z).2 = 1 ↔ z.2 = 1) := by
  set h : M → ℝ → ℝ := fun x r => r * (κ x + (1 - κ x) * step (r / l)) with hh
  have h0 : ∀ x r, 0 ≤ r → 0 ≤ h x r := fun x r hr => mul_nonneg hr
    (add_nonneg (κ0 x).le (mul_nonneg (sub_nonneg.2 (κ1 x).le) (step_nonneg _)))
  have hle : ∀ x r, 0 ≤ r → h x r ≤ r := by
    intro x r hr
    refine mul_le_of_le_one_right hr ?_
    have := mul_le_mul_of_nonneg_left (step_le_one (r / l)) (sub_nonneg.2 (κ1 x).le)
    linarith
  have hge : ∀ x r, l ≤ r → h x r = r := by
    intro x r hr
    have e : step (r / l) = 1 :=
      step_of_ge (le_trans (by norm_num) ((one_le_div hl).2 hr))
    change r * (κ x + (1 - κ x) * step (r / l)) = r
    rw [e]
    ring
  have hsmall : ∀ x r, r ≤ l / 3 → h x r = κ x * r := by
    intro x r hr
    have e : step (r / l) = 0 := by
      refine step_of_le ?_
      rw [div_le_iff₀ hl]
      linarith
    change r * (κ x + (1 - κ x) * step (r / l)) = κ x * r
    rw [e]
    ring
  have hd : ∀ x r, 0 ≤ r → ∃ d, 0 < d ∧ HasDerivAt (h x) d r := by
    intro x r hr
    have s := (hasDerivAt_step (r / l)).comp r ((hasDerivAt_id r).div_const l)
    have m := (hasDerivAt_id r).mul (((s.const_mul (1 - κ x)).const_add (κ x)))
    refine ⟨_, ?_, m⟩
    have a : 0 ≤ (1 - κ x) * step (r / l) :=
      mul_nonneg (sub_nonneg.2 (κ1 x).le) (step_nonneg _)
    have b : 0 ≤ r * ((1 - κ x) * (deriv step (r / l) * (1 / l))) :=
      mul_nonneg hr (mul_nonneg (sub_nonneg.2 (κ1 x).le)
        (mul_nonneg (deriv_step_nonneg _) (div_nonneg zero_le_one hl.le)))
    change 0 < 1 * (κ x + (1 - κ x) * step (r / l))
      + r * ((1 - κ x) * (deriv step (r / l) * (1 / l)))
    have c := κ0 x
    linarith
  have hsm : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => h z.1 (time z.2) := by
    have a : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => κ z.1 :=
      κs.comp contMDiff_fst
    have b : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => time z.2 :=
      contMDiff_time.comp contMDiff_snd
    have c : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => step (time z.2 / l) :=
      contDiff_step.contMDiff.comp ((contDiff_id.div_const l).contMDiff.comp b)
    exact b.mul (a.add ((contMDiff_const.sub a).mul c))
  have td : ∀ z : M × Time, 0 < timeDeriv (fun z : M × Time => h z.1 (time z.2)) z := by
    intro z
    obtain ⟨d, d0, hd'⟩ := hd z.1 (time z.2) (time_nonneg _)
    have e : derivWithin (fun r => h z.1 (time (atTime r))) (Ici 0) (time z.2) = d := by
      have g : HasDerivWithinAt (fun r => h z.1 (time (atTime r))) d (Ici 0) (time z.2) := by
        refine hd'.hasDerivWithinAt.congr (fun r hr => ?_) ?_
        · rw [time_atTime_of_nonneg hr]
        · rw [time_atTime_of_nonneg (time_nonneg _)]
      exact g.derivWithin (uniqueDiffOn_Ici 0 _ (time_nonneg _))
    change 0 < derivWithin (fun r => h z.1 (time (atTime r))) (Ici 0) (time z.2)
    rw [e]
    exact d0
  let Y : FibreChange p M :=
    { toFun := fun z => h z.1 (time z.2)
      smooth := hsm
      zero := fun x => by
        rw [time_atTime_of_nonneg le_rfl]
        exact zero_mul _
      pos := td
      bound := fun _ => l
      continuous_bound := continuous_const
      eq_time := fun z hz => hge z.1 _ hz }
  have mono : ∀ x, StrictMonoOn (h x) (Ici 0) := by
    intro x a ha b hb hab
    have := Y.strictMonoOn x ha hb hab
    change h x (time (atTime a)) < h x (time (atTime b)) at this
    rwa [time_atTime_of_nonneg ha, time_atTime_of_nonneg hb] at this
  have m1 : ∀ z : M × unitInterval, h z.1 z.2 ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨h0 _ _ z.2.2.1, (hle _ _ z.2.2.1).trans z.2.2.2⟩
  set g : M × unitInterval → ℝ := fun z => time (Y.inverse (z.1, atTime z.2)).2 with hg
  have gh : ∀ z : M × unitInterval, h z.1 (g z) = z.2 := by
    intro z
    have := Y.toFun_inverse (z.1, atTime (z.2 : ℝ))
    change h (Y.inverse (z.1, atTime (z.2 : ℝ))).1 (g z) = time (atTime (z.2 : ℝ)) at this
    rwa [time_atTime_of_nonneg z.2.2.1] at this
  have m2 : ∀ z : M × unitInterval, g z ∈ Icc (0 : ℝ) 1 := by
    intro z
    refine ⟨time_nonneg _, le_of_not_gt fun c => ?_⟩
    have := mono z.1 (mem_Ici.2 zero_le_one) (mem_Ici.2 (time_nonneg _)) c
    change h z.1 1 < h z.1 (g z) at this
    rw [hge z.1 1 hl1.le, gh] at this
    exact absurd z.2.2.2 (not_le.2 this)
  set f : M × unitInterval → M × unitInterval := fun z => (z.1, projIcc 0 1 zero_le_one (h z.1 z.2))
    with hf
  set fi : M × unitInterval → M × unitInterval := fun z => (z.1, projIcc 0 1 zero_le_one (g z))
    with hfi
  have fv : ∀ z, ((f z).2 : ℝ) = h z.1 z.2 := fun z => by
    change ((projIcc (0 : ℝ) 1 zero_le_one (h z.1 z.2) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem zero_le_one (m1 z)]
  have fiv : ∀ z, ((fi z).2 : ℝ) = g z := fun z => by
    change ((projIcc (0 : ℝ) 1 zero_le_one (g z) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem zero_le_one (m2 z)]
  have right : ∀ z, f (fi z) = z := by
    intro z
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [fv, fiv]
    exact gh z
  have inj : Injective f := by
    intro a b e
    have e1 : a.1 = b.1 := (Prod.ext_iff.1 e).1
    have e2 : h a.1 a.2 = h b.1 b.2 := by
      rw [← fv, ← fv, e]
    rw [e1] at e2
    exact Prod.ext e1 (Subtype.ext ((mono b.1).injOn a.2.2.1 b.2.2.1 e2))
  have left : ∀ z, fi (f z) = z := fun z => inj (right _)
  have val : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × unitInterval => (z.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have fs : ContMDiff (collarModel p) (collarModel p) ∞ f := by
    have a : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × unitInterval => h z.1 z.2 := by
      have a : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × unitInterval => κ z.1 :=
        κs.comp contMDiff_fst
      have c : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞
          fun z : M × unitInterval => step ((z.2 : ℝ) / l) :=
        contDiff_step.contMDiff.comp ((contDiff_id.div_const l).contMDiff.comp val)
      exact val.mul (a.add ((contMDiff_const.sub a).mul c))
    refine contMDiff_fst.prodMk (contMDiffOn_univ.1 ?_)
    exact contMDiffOn_projIcc.comp a.contMDiffOn fun z _ => m1 z
  have gs : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ g := by
    have a : ContMDiff (collarModel p) (collarModel p) ∞
        fun z : M × unitInterval => (z.1, atTime (z.2 : ℝ)) := by
      refine contMDiff_fst.prodMk (contMDiffOn_univ.1 ?_)
      exact contMDiffOn_atTime.comp val.contMDiffOn fun z _ => z.2.2.1
    exact contMDiff_time.comp (contMDiff_snd.comp (Y.contMDiff_inverse.comp a))
  have fis : ContMDiff (collarModel p) (collarModel p) ∞ fi := by
    refine contMDiff_fst.prodMk (contMDiffOn_univ.1 ?_)
    exact contMDiffOn_projIcc.comp gs.contMDiffOn fun z _ => m2 z
  refine ⟨{ toFun := f
            invFun := fi
            left_inv := left
            right_inv := right
            continuous_toFun := fs.continuous
            continuous_invFun := fis.continuous }, fs, fis, fun _ => rfl, fun z hz => ?_,
    fun z hz => ?_, fun z => ?_⟩
  · refine Prod.ext rfl (Subtype.ext ?_)
    change ((f z).2 : ℝ) = z.2
    rw [fv, hge _ _ hz]
  · change ((f z).2 : ℝ) = κ z.1 * z.2
    rw [fv, hsmall _ _ hz]
  · change (f z).2 = 1 ↔ z.2 = 1
    have e1 : (f z).2 = 1 ↔ h z.1 z.2 = 1 := by
      rw [← fv]
      exact Subtype.ext_iff
    have e2 : z.2 = 1 ↔ (z.2 : ℝ) = 1 := Subtype.ext_iff
    rw [e1, e2]
    refine ⟨fun c => le_antisymm z.2.2.2 (c ▸ hle _ _ z.2.2.1), fun c => ?_⟩
    rw [c, hge z.1 1 hl1.le]


theorem contMDiffOn_invFun_val {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (O : Opens M) [Nonempty O] :
    ContMDiffOn I I ∞ (invFun (Subtype.val : O → M)) O := by
  intro x hx
  have key : ContMDiff I I ∞ (fun y : O => invFun (Subtype.val : O → M) y.1) := by
    have e : (fun y : O => invFun (Subtype.val : O → M) y.1) = id :=
      funext fun y => leftInverse_invFun Subtype.val_injective y
    rw [e]
    exact contMDiff_id
  exact ((contMDiffAt_subtype_iff (U := O) (x := ⟨x, hx⟩)).1 (key ⟨x, hx⟩)).contMDiffWithinAt

theorem ofChartedSpace_prod_interval {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] :
    (ofChartedSpace I M).prod interval = ofChartedSpace (I.prod (𝓡∂ 1)) (M × unitInterval) := by
  refine eq_of_forall_mem_common _ _ fun x => ?_
  refine ⟨(chartAt H x.1).prod (chartAt (EuclideanHalfSpace 1) x.2), ?_,
    IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x.1, mem_chart_source _ x.2⟩
  exact prod_mem_atlas _ _ (IsManifold.chart_mem_maximalAtlas x.1)
    (IsManifold.chart_mem_maximalAtlas x.2)

theorem restrict_of_id {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    {SY : DiffStructure I M} {Ψ : M ≃ₜ M} (O : Opens M) (h : ∀ z ∈ O, Ψ.symm z = z) :
    SY.restrict O = (SY.comap Ψ.symm Ψ.symm.isOpenEmbedding).restrict O := by
  refine restrict_eq_of_smoothOn_id ?_ ?_
  · refine (smoothOn_iff_restrict _ _ _ O).2 (smooth_into_comap Ψ.symm.isOpenEmbedding ?_)
    exact (smooth_comap SY O.isOpen.isOpenEmbedding_subtypeVal).congr_fun fun w => h w.1 w.2
  · refine ((smooth_comap SY Ψ.symm.isOpenEmbedding).smoothOn (O : Set M)).congr_fun
      fun w hw => (h w hw).symm

theorem boundary_eq_empty_of_isOpenEmbedding {m : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (ManifoldHalfSpace m) Y] {f : Y → EuclideanSpace ℝ (Fin m)}
    (hf : IsOpenEmbedding f) : (manifoldModel m).boundary Y = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  set J := manifoldModel m with hJ
  set c := chartAt (ManifoldHalfSpace m) x with hc
  change J (c x) ∈ frontier (range J) at hx
  rw [J.isClosed_range.frontier_eq] at hx
  refine hx.2 ?_
  have : Nonempty Y := ⟨x⟩
  set g := hf.toOpenPartialHomeomorph f with hg
  set L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _ with hL
  set O : Set (Fin m → ℝ) := L '' (g.target ∩ g.symm ⁻¹' c.source) with hO
  have Oo : IsOpen O := L.toHomeomorph.isOpenMap _ (g.isOpen_inter_preimage_symm c.open_source)
  set k : (Fin m → ℝ) → (Fin m → ℝ) := fun u => J (c (g.symm (L.symm u))) with hk
  have src : ∀ u ∈ O, L.symm u ∈ g.target ∧ g.symm (L.symm u) ∈ c.source := by
    rintro _ ⟨v, hv, rfl⟩
    rw [L.symm_apply_apply]
    exact hv
  have kc : ContinuousOn k O := by
    refine J.continuous.comp_continuousOn (c.continuousOn.comp
      (g.continuousOn_symm.comp L.symm.continuous.continuousOn fun u hu => (src u hu).1)
      fun u hu => (src u hu).2)
  have ki : InjOn k O := by
    intro u hu v hv h
    have h1 := c.injOn (src u hu).2 (src v hv).2 (J.injective h)
    have h2 := g.symm.injOn (src u hu).1 (src v hv).1 h1
    exact L.symm.injective h2
  have ko : IsOpen (k '' O) := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl kc ki Oo
  have gx : g.symm (f x) = x := g.left_inv (by simp [hg])
  have xO : L (f x) ∈ O := by
    refine ⟨f x, ⟨?_, ?_⟩, rfl⟩
    · change f x ∈ (hf.toOpenPartialHomeomorph f).target
      simp
    · change g.symm (f x) ∈ c.source
      rw [gx]
      exact mem_chart_source _ x
  refine interior_maximal ?_ ko ⟨L (f x), xO, ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact mem_range_self _
  · change J (c (g.symm (L.symm (L (f x))))) = J (c x)
    rw [L.symm_apply_apply, gx]

theorem exists_line_concordance {q : ℕ} (hq : 0 < q) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace q) M] [IsManifold (manifoldModel q) ∞ M] {V : Type*}
    [TopologicalSpace V] [ChartedSpace (ManifoldHalfSpace (q + 1)) V]
    [IsManifold (manifoldModel (q + 1)) ∞ V] {σ : DiffStructure (manifoldModel (q + 1)) V}
    (Γ : (ofChartedSpace (manifoldModel (q + 1)) V).Concordance σ) {ψ : M × ℝ → V}
    (ψe : IsOpenEmbedding ψ) (ψs : ContMDiff (lineModel q) (manifoldModel (q + 1)) ∞ ψ)
    {ψi : V → M × ℝ}
    (ψis : ContMDiffOn (manifoldModel (q + 1)) (lineModel q) ∞ ψi (range ψ))
    (left : ∀ p, ψi (ψ p) = p) (Fe : IsOpenEmbedding (Prod.map ψ (id : unitInterval → _))) :
    ∃ (σ' : DiffStructure (lineModel q) (M × ℝ)) (Γ' : (stdLine q M).Concordance σ'),
      Γ'.total = (Γ.total.comapLocal (Prod.map ψ id) Fe.isLocalHomeomorph).changeModel
        ((lineEquiv q hq).prodRight (𝓡∂ 1)).symm := by
  set μ := lineEquiv q hq with hμ
  set ν := μ.prodRight (𝓡∂ 1) with hν
  let S := ofChartedSpace (manifoldModel (q + 1)) V
  let D := ofChartedSpace (lineModel q) (M × ℝ)
  have pull : D.changeModel μ = S.comapLocal ψ ψe.isLocalHomeomorph := by
    refine eq_comapLocal_of_smooth _ ((smooth_ofChartedSpace ψs).comp
      (smooth_id_changeModel D μ).2) fun p => ?_
    refine ⟨range ψ, ψi, ψe.isOpen_range, mem_range_self p, ?_,
      Filter.Eventually.of_forall left⟩
    have a : S.SmoothOn D ψi (range ψ) := smoothOn_ofChartedSpace_general ψis ψe.isOpen_range
    exact (smooth_id_changeModel D μ).1.comp_smoothOn a
  set Γψ := Γ.comapLocal ψe.isLocalHomeomorph Fe.isLocalHomeomorph with hΓψ
  have corners : (Γψ.total.changeModel ν.symm).HasProductCorners D.boundary interval.boundary := by
    have b : D.boundary = (S.comapLocal ψ ψe.isLocalHomeomorph).boundary := by
      rw [← pull, boundary_changeModel]
    rw [b]
    exact hasProductCorners_changeModel Γψ.corners μ.symm ν.symm fun _ => rfl
  have z0 : D.IsSliceOf (Γψ.total.changeModel ν.symm) 0 := by
    have a : (D.changeModel μ).IsSliceOf Γψ.total 0 := by
      rw [pull]
      exact Γψ.slice_zero
    have b := a.changeModel μ.symm ν.symm
    rwa [changeModel_symm] at b
  exact ⟨(σ.comapLocal ψ ψe.isLocalHomeomorph).changeModel μ.symm,
    { total := Γψ.total.changeModel ν.symm
      corners := corners
      slice_zero := z0
      slice_one := Γψ.slice_one.changeModel μ.symm ν.symm }, rfl⟩

theorem exists_fill {q : ℕ} (hq : 3 ≤ q) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (ManifoldHalfSpace (q + 1 + 1)) Y]
    [IsManifold (manifoldModel (q + 1 + 1)) ∞ Y]
    (e : Y ≃ₜ EuclideanSpace ℝ (Fin (q + 1 + 1)))
    (es : ContMDiff (manifoldModel (q + 1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) ∞ e)
    (ei : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) (manifoldModel (q + 1 + 1)) ∞ e.symm)
    (Z : Opens Y) (hZ : ∀ y, y ∈ Z ↔ e y ≠ 0)
    (σa : DiffStructure (manifoldModel (q + 1 + 1)) Z)
    (Γa : (ofChartedSpace (manifoldModel (q + 1 + 1)) Z).Concordance σa) {l : ℝ} (hl : 0 < l)
    (hl1 : l < 1) (U : Opens (Z × unitInterval)) (hU : ∀ z, z ∈ U ↔ (z.2 : ℝ) < l)
    (ha : Γa.total.restrict U
      = (ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)) (Z × unitInterval)).restrict U) :
    ∃ (σ : DiffStructure (manifoldModel (q + 1 + 1)) Y)
      (Γ : (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).Concordance σ) (R : ℝ),
      (∀ W : Opens (Z × unitInterval), (∀ z ∈ W, R < ‖e z.1‖) →
        ∀ (ι : IsOpenEmbedding fun z : Z × unitInterval => ((z.1 : Y), z.2)),
          Γa.total.restrict W = (Γ.total.comap _ ι).restrict W) ∧
      ∀ W : Opens (Y × unitInterval), (∀ z ∈ W, (z.2 : ℝ) < l / 6) →
        Γ.total.restrict W
          = (ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)) (Y × unitInterval)).restrict
            W := by
  have dim : 0 + (q + 1 + 1) = q + 2 := by omega
  let M := HandleDomain.SphereDomain (k := 0) (n := q + 1 + 1) dim
  have bdM : (manifoldModel (q + 1)).boundary M = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun s hs => ?_
    have h1 := (HandleDomain.mem_boundary_iff (HandleDomain.sphereConstraint dim) s).1 hs
    have h0 : HandleDomain.first (HandleDomain.sphereConstraint dim) s = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have low : ∀ s : M, ‖HandleDomain.first (HandleDomain.sphereConstraint dim) s‖ < 1 := by
    intro s
    have h0 : HandleDomain.first (HandleDomain.sphereConstraint dim) s = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact zero_lt_one
  have sn : Nonempty M := ⟨HandleDomain.spherePoint dim 0 (EuclideanSpace.single 0 1)
    (by rw [norm_zero]; exact zero_le_one) (by rw [PiLp.norm_single, norm_one])⟩
  obtain ⟨s0⟩ := sn
  obtain ⟨P, -, Pf, Ps, Pt, Pi⟩ := HandleDomain.exists_local_polar dim (s0, 0) (low s0)
  have inT : ∀ y : Z, ((0 : EuclideanSpace ℝ (Fin 0)), e y) ∈ P.target := by
    intro y
    rw [Pt]
    exact ⟨by rw [norm_zero]; norm_num, (hZ _).1 y.2⟩
  have allS : ∀ w : M × ℝ, w ∈ P.source := by
    intro w
    rw [Ps]
    exact low w.1
  have val : ∀ w : M × ℝ, e.symm (HandleDomain.polar dim w).2 ∈ Z := by
    intro w
    refine (hZ _).2 ?_
    rw [e.apply_symm_apply]
    have := P.map_source (allS w)
    rw [Pt, Pf] at this
    exact this.2
  set χ : M × ℝ → Z := fun w => ⟨e.symm (HandleDomain.polar dim w).2, val w⟩ with hχ
  set χi : Z → M × ℝ := fun y => P.symm (0, e y) with hχi
  have pair : ∀ w : M × ℝ, ((0 : EuclideanSpace ℝ (Fin 0)), e (χ w)) = P w := by
    intro w
    rw [Pf]
    refine Prod.ext (Subsingleton.elim _ _) ?_
    exact e.apply_symm_apply _
  have left : ∀ w, χi (χ w) = w := by
    intro w
    change P.symm (0, e (χ w)) = w
    rw [pair, P.left_inv (allS w)]
  have right : ∀ y : Z, χ (χi y) = y := by
    intro y
    refine Subtype.ext ?_
    change e.symm (HandleDomain.polar dim (P.symm (0, e y))).2 = y
    have h := P.right_inv (inT y)
    rw [Pf] at h
    rw [h, e.symm_apply_apply]
  have χs : ContMDiff (lineModel (q + 1)) (manifoldModel (q + 1 + 1)) ∞ χ := by
    have a : ContMDiff (lineModel (q + 1)) (manifoldModel (q + 1 + 1)) ∞
        (fun w => (χ w : Y)) :=
      ei.comp (contDiff_snd.contMDiff.comp (HandleDomain.contMDiff_polar dim))
    intro w
    refine contMDiffWithinAt_univ.1 (contMDiffWithinAt_iff_target.2 ⟨?_, ?_⟩)
    · exact (a.continuous.subtype_mk val).continuousWithinAt
    · exact contMDiffWithinAt_univ.2 ((contMDiffWithinAt_iff_target.1
        (contMDiffWithinAt_univ.2 (a w))).2 |> contMDiffWithinAt_univ.1)
  have χis : ContMDiff (manifoldModel (q + 1 + 1)) (lineModel (q + 1)) ∞ χi := by
    have a : ContMDiff (manifoldModel (q + 1 + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (q + 1 + 1))) ∞
        (fun y : Z => ((0 : EuclideanSpace ℝ (Fin 0)), e y)) :=
      contMDiff_const.prodMk_space (es.comp contMDiff_subtype_val)
    exact contMDiffOn_univ.1 (Pi.comp a.contMDiffOn fun y _ => inT y)
  set χh : M × ℝ ≃ₜ Z :=
    { toFun := χ
      invFun := χi
      left_inv := left
      right_inv := right
      continuous_toFun := χs.continuous
      continuous_invFun := χis.continuous } with hχh
  have ψe : IsOpenEmbedding χ := χh.isOpenEmbedding
  have Fe : IsOpenEmbedding (Prod.map χ (id : unitInterval → unitInterval)) :=
    ψe.prodMap IsOpenEmbedding.id
  obtain ⟨σ', Γ', eΓ⟩ := exists_line_concordance (M := M) (V := Z) (q := q + 1)
    (Nat.succ_pos q) Γa ψe χs (ψi := χi) χis.contMDiffOn left Fe
  set JT := (manifoldModel (q + 1 + 1)).prod (𝓡∂ 1) with hJT
  let ST := ofChartedSpace JT (Z × unitInterval)
  set F : M × ℝ × unitInterval → Z × unitInterval := fun w => (χ (w.1, w.2.1), w.2.2) with hF
  set G : (M × ℝ) × unitInterval → Z × unitInterval := Prod.map χ id with hG
  set Gi : Z × unitInterval → (M × ℝ) × unitInterval := Prod.map χi id with hGi
  have Gs : ContMDiff (totalModel (q + 1)) JT ∞ G := χs.prodMap contMDiff_id
  have Gis : ContMDiff JT (totalModel (q + 1)) ∞ Gi := χis.prodMap contMDiff_id
  have GGi : ∀ z, G (Gi z) = z := fun z => Prod.ext (right z.1) rfl
  have GiG : ∀ w, Gi (G w) = w := fun w => Prod.ext (left w.1) rfl
  let T := ofChartedSpace (totalModel (q + 1)) ((M × ℝ) × unitInterval)
  have Teq : stdTotal (q + 1) M = T := by
    refine eq_of_forall_mem_common _ _ fun x => ?_
    refine ⟨(chartAt (ModelProd (ManifoldHalfSpace (q + 1)) ℝ) x.1).prod
      (chartAt (EuclideanHalfSpace 1) x.2), ?_, IsManifold.chart_mem_maximalAtlas x,
      mem_chart_source _ x.1, mem_chart_source _ x.2⟩
    exact prod_mem_atlas _ _ (IsManifold.chart_mem_maximalAtlas x.1)
      (IsManifold.chart_mem_maximalAtlas x.2)
  set Θ' := Γa.total.comapLocal G Fe.isLocalHomeomorph with hΘ'
  have Γ'Θ : Γ'.total.Smooth Θ' id := by
    rw [eΓ]
    exact (smooth_id_changeModel Θ' ((lineEquiv (q + 1) (Nat.succ_pos q)).prodRight
      (𝓡∂ 1)).symm).2
  have ΘΓ' : Θ'.Smooth Γ'.total id := by
    rw [eΓ]
    exact (smooth_id_changeModel Θ' ((lineEquiv (q + 1) (Nat.succ_pos q)).prodRight
      (𝓡∂ 1)).symm).1
  have GT : T.Smooth ST G := smooth_ofChartedSpace Gs
  have GiT : ST.Smooth T Gi := smooth_ofChartedSpace Gis
  have toA : ST.SmoothOn Γa.total id U := smoothOn_id_of_restrict_eq ha.symm
  have ofA : Γa.total.SmoothOn ST id U := smoothOn_id_of_restrict_eq ha
  have near : Γ'.total.AgreeNear (stdTotal (q + 1) M) (edge (q + 1) M) := by
    set O : Opens ((M × ℝ) × unitInterval) := ⟨G ⁻¹' U, U.isOpen.preimage Fe.continuous⟩ with hO
    refine ⟨O, ?_, ?_⟩
    · rintro z (⟨⟨hz, -⟩, -⟩ | ⟨-, hz⟩)
      · rw [bdM] at hz
        exact hz.elim
      · have h0 : z.2 = 0 := hz
        change G z ∈ U
        rw [hU]
        change (z.2 : ℝ) < l
        rw [h0]
        exact hl
    · rw [Teq]
      refine restrict_eq_of_smoothOn_id ?_ ?_
      · have a : Γ'.total.SmoothOn Γa.total G O :=
          (((smooth_comapLocal Γa.total Fe.isLocalHomeomorph).comp Γ'Θ).smoothOn _)
        have m : MapsTo G O U := fun w hw => hw
        have b : Γ'.total.SmoothOn ST (id ∘ G) O := smoothOn_comp_general ofA a m
        exact (GiT.comp_smoothOn b).congr_fun fun w _ => (GiG w).symm
      · have m : MapsTo G O U := fun w hw => hw
        have a : T.SmoothOn Γa.total (id ∘ G) O :=
          smoothOn_comp_general toA (GT.smoothOn (O : Set ((M × ℝ) × unitInterval))) m
        have b : T.SmoothOn Θ' id O :=
          smoothOn_into_comapLocal Γa.total Fe.isLocalHomeomorph O.isOpen continuousOn_id a
        exact ΘΓ'.comp_smoothOn b
  have sph : ∀ x : M, PathConnectedSpace M ∧
      ∃ r : ℕ, Nonempty (FundamentalGroup M x ≃* Multiplicative (Fin r → ℤ)) :=
    fun x => HandleDomain.exists_fundamentalGroup_sphereDomain dim (by omega) x
  have : PathConnectedSpace M := (sph s0).1
  obtain ⟨f, ⟨fo, fc⟩, W, Wo, We, Wf⟩ := exists_product_of_end_concordance (q := q + 1)
    (by omega) (M := M) (fun x => (sph x).2) σ' Γ' near
  have fs : T.Smooth Γ'.total f := by
    have a : (stdTotal (q + 1) M).Smooth Γ'.total f := by
      have h := smooth_comap Γ'.total fo
      rw [fc] at h
      exact h
    exact Teq ▸ a
  have fi : Γ'.total.Smooth T f.symm := by
    have h := smoothOn_invFun_comap Γ'.total fo
    rw [fc, f.surjective.range_eq] at h
    have h' : Γ'.total.SmoothOn T (invFun f) univ := Teq ▸ h
    have e : invFun f = f.symm := funext fun w => by
      apply f.injective
      rw [f.apply_symm_apply]
      exact invFun_eq (f.surjective w)
    rw [e] at h'
    exact smooth_of_locally fun x => ⟨univ, isOpen_univ, mem_univ x, h'⟩
  set Gh : (M × ℝ) × unitInterval ≃ₜ Z × unitInterval := χh.prodCongr (Homeomorph.refl _) with hGh
  set φ : Z × unitInterval ≃ₜ Z × unitInterval := Gh.symm.trans (f.trans Gh) with hφ
  have φs : ST.Smooth Γa.total φ := by
    have a : ST.Smooth Θ' (f ∘ Gi) := Γ'Θ.comp (fs.comp GiT)
    exact (smooth_comapLocal Γa.total Fe.isLocalHomeomorph).comp a
  have φi : Γa.total.Smooth ST φ.symm := by
    have a : Γa.total.Smooth Θ' Gi := by
      refine smooth_into_comapLocal Γa.total Fe.isLocalHomeomorph Gis.continuous ?_
      have e : G ∘ Gi = id := funext GGi
      rw [e]
      exact smooth_id_self _
    exact GT.comp (fi.comp (ΘΓ'.comp a))
  set W' : Set (Z × unitInterval) := Gh '' W with hW'
  have W'o : IsOpen W' := Gh.isOpenMap _ Wo
  have W'0 : ∀ z : Z, (z, (0 : unitInterval)) ∈ W' := by
    intro z
    refine ⟨(χi z, 0), We (Or.inr ⟨mem_univ _, rfl⟩), ?_⟩
    exact Prod.ext (right z) rfl
  have φW : ∀ z ∈ W', φ z = z := by
    rintro _ ⟨w, hw, rfl⟩
    change Gh (f (Gh.symm (Gh w))) = Gh w
    rw [Gh.symm_apply_apply, Wf hw]
    rfl
  have bdZ : (manifoldModel (q + 1 + 1)).boundary Z = ∅ := by
    have o : IsOpenEmbedding (fun z : Z => e z) :=
      e.isOpenEmbedding.comp Z.isOpen.isOpenEmbedding_subtypeVal
    exact boundary_eq_empty_of_isOpenEmbedding o
  have bdST : ST.boundary = univ ×ˢ {0, 1} := by
    rw [boundary_eq (I := JT), ModelWithCorners.boundary_prod, boundary_Icc, bdZ]
    change univ ×ˢ {0, 1} ∪ ∅ ×ˢ univ = univ ×ˢ {0, 1}
    rw [empty_prod, union_empty]
  have φbd : ∀ z, z ∈ ST.boundary ↔ φ z ∈ ST.boundary := by
    have a : ST = Γa.total.comapLocal φ φ.isLocalHomeomorph := by
      refine eq_comapLocal_of_smooth _ φs fun z => ?_
      exact ⟨univ, φ.symm, isOpen_univ, mem_univ _, φi.smoothOn _,
        Filter.Eventually.of_forall φ.symm_apply_apply⟩
    intro z
    have b := boundary_comapLocal Γa.total φ.isLocalHomeomorph
    rw [← a, boundary_structure_unique Γa.total ST] at b
    conv_lhs => rw [b]
    rfl
  have φtop : ∀ z, (φ z).2 = 1 ↔ z.2 = 1 := by
    have mem : ∀ z : Z × unitInterval, z ∈ ST.boundary ↔ z.2 = 0 ∨ z.2 = 1 := by
      intro z
      rw [bdST]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    have fix0 : ∀ z : Z × unitInterval, z.2 = 0 → φ z = z := fun z hz => by
      refine φW z ?_
      have e : z = (z.1, 0) := Prod.ext rfl hz
      rw [e]
      exact W'0 z.1
    intro z
    constructor
    · intro h1
      have := (mem z).1 ((φbd z).2 ((mem _).2 (Or.inr h1)))
      rcases this with h0 | h
      · rw [fix0 z h0, h0] at h1
        exact absurd h1 zero_ne_one
      · exact h
    · intro h1
      have := (mem _).1 ((φbd z).1 ((mem z).2 (Or.inr h1)))
      rcases this with h0 | h
      · have e : φ z = z := φ.injective (fix0 _ h0)
        rw [e, h1] at h0
        exact absurd h0 one_ne_zero
      · exact h
  have : SigmaCompactSpace Z := by
    have : LocallyCompactSpace Y := e.isClosedEmbedding.locallyCompactSpace
    have : LocallyCompactSpace Z := Z.isOpen.locallyCompactSpace
    infer_instance
  have small : ∃ τ : C^∞⟮manifoldModel (q + 1 + 1), Z; ℝ⟯, ∀ z, 0 < τ z ∧ τ z < l / 2 ∧
      ∀ s : unitInterval, (s : ℝ) ≤ τ z → (z, s) ∈ W' := by
    refine exists_contMDiffMap_forall_mem_convex_of_local_const (I := manifoldModel (q + 1 + 1))
      (t := fun z => {c : ℝ | 0 < c ∧ c < l / 2 ∧ ∀ s : unitInterval, (s : ℝ) ≤ c → (z, s) ∈ W'})
      (fun z => ?_) (fun z => ?_)
    · refine Set.OrdConnected.convex ⟨fun a ha b hb c hc => ?_⟩
      exact ⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2.1, fun s hs => hb.2.2 s (hs.trans hc.2)⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (W'o.mem_nhds (W'0 z))
      obtain ⟨η, η0, hη⟩ := Metric.mem_nhds_iff.1 hv
      refine ⟨min (η / 2) (l / 4), eventually_of_mem hu fun y hy =>
        ⟨lt_min (half_pos η0) (by linarith), (min_le_right _ _).trans_lt (by linarith),
          fun s hs => huv ⟨hy, hη ?_⟩⟩⟩
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg s.2.1]
      exact (hs.trans (min_le_left _ _)).trans_lt (half_lt_self η0)
  obtain ⟨τ, hτ⟩ := small
  have l2 : 0 < l / 2 := half_pos hl
  obtain ⟨ρ, ρs, ρi, ρfst, ρid, ρsmall, ρtop⟩ := exists_timeSqueeze (p := q + 1 + 1) (M := Z)
    l2 (by linarith) (κ := fun z => τ z / (l / 2))
    (τ.contMDiff.div_const _) (fun z => div_pos (hτ z).1 l2)
    (fun z => (div_lt_one l2).2 (hτ z).2.1)
  have keep : ∀ ρ' : Z × unitInterval ≃ₜ Z × unitInterval, ContMDiff JT JT ∞ ρ' →
      (∀ z, l / 2 ≤ (z.2 : ℝ) → ρ' z = z) → (∀ z, (z.2 : ℝ) < l → (ρ' z).2.1 < l) →
      Γa.total.Smooth Γa.total ρ' := by
    intro ρ' rs rid rU
    refine smooth_of_locally fun z => ?_
    by_cases hz : (z.2 : ℝ) < l
    · refine ⟨U, U.isOpen, (hU z).2 hz, ?_⟩
      have m : MapsTo ρ' U U := fun w hw => (hU _).2 (rU w ((hU w).1 hw))
      have a : Γa.total.SmoothOn ST ρ' U :=
        smoothOn_comp_general ((smooth_ofChartedSpace rs : ST.Smooth ST ρ').smoothOn univ) ofA
          (mapsTo_univ _ _)
      have b : Γa.total.SmoothOn Γa.total (id ∘ ρ') U := smoothOn_comp_general toA a m
      exact b
    · have o : IsOpen {w : Z × unitInterval | l / 2 < (w.2 : ℝ)} :=
        isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
      refine ⟨_, o, show l / 2 < (z.2 : ℝ) by linarith [not_lt.1 hz], ?_⟩
      exact ((smooth_id_self Γa.total).smoothOn _).congr_fun fun w hw => rid w (le_of_lt hw)
  have ρU : ∀ z : Z × unitInterval, (z.2 : ℝ) < l → (ρ z).2.1 < l := by
    intro z hz
    by_contra c
    have h1 : ρ (ρ z) = ρ z := ρid _ (le_trans (by linarith) (not_lt.1 c))
    rw [ρ.injective h1] at c
    exact c hz
  have ρiid : ∀ z : Z × unitInterval, l / 2 ≤ (z.2 : ℝ) → ρ.symm z = z := fun z hz => by
    conv_lhs => rw [← ρid z hz]
    exact ρ.symm_apply_apply z
  have ρiU : ∀ z : Z × unitInterval, (z.2 : ℝ) < l → (ρ.symm z).2.1 < l := by
    intro z hz
    by_contra c
    have h1 : ρ (ρ.symm z) = ρ.symm z := ρid _ (le_trans (by linarith) (not_lt.1 c))
    rw [ρ.apply_symm_apply] at h1
    rw [← h1] at c
    exact c hz
  set φ' : Z × unitInterval ≃ₜ Z × unitInterval := ρ.trans (φ.trans ρ.symm) with hφ'
  have ρS : ST.Smooth ST ρ := smooth_ofChartedSpace ρs
  have ρiS : ST.Smooth ST ρ.symm := smooth_ofChartedSpace ρi
  have φ's : ST.Smooth Γa.total φ' := (keep ρ.symm ρi ρiid ρiU).comp (φs.comp ρS)
  have φ'i : Γa.total.Smooth ST φ'.symm := ρiS.comp (φi.comp (keep ρ ρs ρid ρU))
  have φ'id : ∀ z : Z × unitInterval, (z.2 : ℝ) ≤ l / 6 → φ' z = z := by
    intro z hz
    have m : ρ z ∈ W' := by
      have e : ρ z = (z.1, (ρ z).2) := Prod.ext (ρfst z) rfl
      rw [e]
      refine (hτ z.1).2.2 _ ?_
      rw [ρsmall z (by linarith)]
      have t := hτ z.1
      have a : τ z.1 / (l / 2) * z.2 ≤ τ z.1 / (l / 2) * (l / 6) :=
        mul_le_mul_of_nonneg_left hz (div_nonneg t.1.le l2.le)
      have b : τ z.1 / (l / 2) * (l / 6) = τ z.1 / 3 := by
        field_simp
        ring
      linarith [t.1]
    change ρ.symm (φ (ρ z)) = z
    rw [φW _ m, ρ.symm_apply_apply]
  have φ'top : ∀ z, (φ' z).2 = 1 ↔ z.2 = 1 := by
    intro z
    have a : ∀ w, (ρ.symm w).2 = 1 ↔ w.2 = 1 := fun w => by
      conv_rhs => rw [← ρ.apply_symm_apply w]
      exact (ρtop _).symm
    change (ρ.symm (φ (ρ z))).2 = 1 ↔ _
    rw [a, φtop, ρtop]
  set E := EuclideanSpace ℝ (Fin (q + 1 + 1)) with hE
  set eZ : Z ≃ₜ {x : E | x ≠ 0} := e.subtype hZ with heZ
  set Hh : Z × unitInterval ≃ₜ {x : E | x ≠ 0} × unitInterval :=
    eZ.prodCongr (Homeomorph.refl _) with hHh
  set Φ0 := Hh.symm.trans (φ'.trans Hh) with hΦ0
  obtain ⟨Φ, Φid, Φtop, Φeq⟩ := exists_coning_fill (m := q + 1 + 1) (by omega) Φ0 (l / 6)
    (by linarith) (by linarith)
    (fun z hz => by
      change Hh (φ' (Hh.symm z)) = z
      rw [φ'id (Hh.symm z) hz, Hh.apply_symm_apply])
    (fun z => by
      change (φ' (Hh.symm z)).2 = 1 ↔ _
      exact φ'top _)
  set Ee : Y × unitInterval ≃ₜ E × unitInterval := e.prodCongr (Homeomorph.refl _) with hEe
  set ΦY : Y × unitInterval ≃ₜ Y × unitInterval := Ee.trans (Φ.trans Ee.symm) with hΦY
  have ΦYid : ∀ z : Y × unitInterval, (z.2 : ℝ) ≤ l / 6 → ΦY z = z := fun z hz => by
    change Ee.symm (Φ (Ee z)) = z
    rw [Φid (Ee z) hz, Ee.symm_apply_apply]
  have ΦYtop : ∀ z : Y × unitInterval, (ΦY z).2 = 1 ↔ z.2 = 1 := fun z => Φtop (Ee z)
  have ΦYiid : ∀ z : Y × unitInterval, (z.2 : ℝ) ≤ l / 6 → ΦY.symm z = z := fun z hz => by
    conv_lhs => rw [← ΦYid z hz]
    exact ΦY.symm_apply_apply z
  have ΦYitop : ∀ z : Y × unitInterval, (ΦY.symm z).2 = 1 ↔ z.2 = 1 := fun z => by
    conv_rhs => rw [← ΦY.apply_symm_apply z]
    exact (ΦYtop _).symm
  set SY := ofChartedSpace JT (Y × unitInterval) with hSY
  set α := SY.comap ΦY.symm ΦY.symm.isOpenEmbedding with hα
  obtain ⟨R0, hR0⟩ : ∃ R0, ∀ w : E × unitInterval, ‖w.1‖ ≤ 1 → ‖(Φ w).1‖ ≤ R0 := by
    have c : IsCompact (Φ '' (closedBall (0 : E) 1 ×ˢ univ)) :=
      ((isCompact_closedBall _ _).prod isCompact_univ).image Φ.continuous
    obtain ⟨R0, hR0⟩ := (c.image continuous_fst).isBounded.exists_norm_le
    exact ⟨R0, fun w hw => hR0 _ ⟨Φ w, ⟨w, ⟨mem_closedBall_zero_iff.2 hw, mem_univ _⟩, rfl⟩,
      rfl⟩⟩
  set ι : Z × unitInterval → Y × unitInterval := fun z => ((z.1 : Y), z.2) with hι
  have key : ∀ z : Z × unitInterval, R0 < ‖e z.1‖ → ΦY.symm (ι z) = ι (φ'.symm z) := by
    intro z hz
    set w := Φ.symm (Ee (ι z)) with hw
    have Φw : Φ w = Ee (ι z) := Φ.apply_symm_apply _
    have big : 1 ≤ ‖w.1‖ := by
      refine le_of_lt (not_le.1 fun c => ?_)
      have := hR0 w c
      rw [Φw] at this
      exact absurd this (not_le.2 hz)
    have w0 : w.1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos big)
    have h1 := Φeq ⟨w.1, w0⟩ w.2 big
    change Φ w = _ at h1
    rw [Φw] at h1
    set v := Hh.symm (⟨w.1, w0⟩, w.2) with hv
    have h2 : φ' v = z := by
      have c1 : e (z.1 : Y) = e ((φ' v).1 : Y) := (Prod.ext_iff.1 h1).1
      have c2 : z.2 = (φ' v).2 := (Prod.ext_iff.1 h1).2
      exact Prod.ext (Subtype.ext (e.injective c1.symm)) c2.symm
    have h3 : φ'.symm z = v := by
      rw [← h2, φ'.symm_apply_apply]
    rw [h3]
    change Ee.symm w = ι v
    refine Ee.injective ?_
    rw [Ee.apply_symm_apply]
    refine Prod.ext ?_ rfl
    change w.1 = e (eZ.symm ⟨w.1, w0⟩)
    exact (congrArg Subtype.val (eZ.apply_symm_apply ⟨w.1, w0⟩)).symm
  have ιo : IsOpenEmbedding ι := Z.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have : Nonempty Z := ⟨χ (s0, 0)⟩
  have STc : ST = SY.comap ι ιo := by
    have s1 : ST.Smooth SY ι :=
      smooth_ofChartedSpace (contMDiff_subtype_val.prodMap contMDiff_id)
    refine (comap_eq_of_smooth ιo s1 (g := invFun ι) (leftInverse_invFun ιo.injective) ?_).symm
    refine smoothOn_ofChartedSpace_general ?_ ιo.isOpen_range
    intro x hx
    obtain ⟨z, rfl⟩ := hx
    have c : ContMDiffOn JT JT ∞ (Prod.map (invFun (Subtype.val : Z → Y)) id)
        ((Z : Set Y) ×ˢ univ) :=
      (contMDiffOn_invFun_val Z).prodMap
        (contMDiffOn_id (I := 𝓡∂ 1) (M := unitInterval) (s := univ))
    refine ((c (ι z) ⟨z.1.2, mem_univ _⟩).mono ?_).congr ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨w.1.2, mem_univ _⟩
    · rintro _ ⟨w, rfl⟩
      rw [leftInverse_invFun ιo.injective]
      exact Prod.ext (leftInverse_invFun Subtype.val_injective w.1).symm rfl
    · rw [leftInverse_invFun ιo.injective]
      exact Prod.ext (leftInverse_invFun Subtype.val_injective z.1).symm rfl
  have SYp : SY = (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).prod interval :=
    ofChartedSpace_prod_interval.symm
  have bdY : (manifoldModel (q + 1 + 1)).boundary Y = ∅ :=
    boundary_eq_empty_of_isOpenEmbedding e.isOpenEmbedding
  set φ1 : Y ≃ₜ Y :=
    { toFun := fun y => (ΦY (y, 1)).1
      invFun := fun y => (ΦY.symm (y, 1)).1
      left_inv := fun y => by
        change (ΦY.symm ((ΦY (y, 1)).1, 1)).1 = y
        have a : ((ΦY (y, 1)).1, (1 : unitInterval)) = ΦY (y, 1) :=
          Prod.ext rfl ((ΦYtop _).2 rfl).symm
        rw [a, ΦY.symm_apply_apply]
      right_inv := fun y => by
        change (ΦY ((ΦY.symm (y, 1)).1, 1)).1 = y
        have a : ((ΦY.symm (y, 1)).1, (1 : unitInterval)) = ΦY.symm (y, 1) :=
          Prod.ext rfl ((ΦYitop _).2 rfl).symm
        rw [a, ΦY.apply_symm_apply]
      continuous_toFun := continuous_fst.comp (ΦY.continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp (ΦY.symm.continuous.comp
        (continuous_id.prodMk continuous_const)) } with hφ1
  set σ := (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).comap φ1.symm φ1.symm.isOpenEmbedding
    with hσ
  have corners : α.HasProductCorners (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).boundary
      interval.boundary := by
    refine hasProductCorners_of_charts (k := q + 1) fun z => ?_
    obtain ⟨c, hc, hz⟩ := SY.cover (ΦY.symm z)
    have : Nonempty (Y × unitInterval) := ⟨z⟩
    refine ⟨_, SY.mem_atlas_comap ΦY.symm.isOpenEmbedding hc, ⟨mem_univ _, hz⟩, ?_⟩
    have bσ : (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).boundary = ∅ :=
      (boundary_eq (I := manifoldModel (q + 1 + 1)) _).trans bdY
    refine iff_of_false (fun hc' => ?_) (fun h => by
      rw [bσ] at h
      exact h.1)
    have d : c ∈ ((ofChartedSpace (manifoldModel (q + 1 + 1)) Y).prod interval).atlas :=
      SYp ▸ hc
    have p := hasProductCorners_prod_interval (m := q + 1)
      (ofChartedSpace (manifoldModel (q + 1 + 1)) Y) c d (ΦY.symm z) hz
    have m := (p.1 hc').1
    change (ΦY.symm z).1 ∈ (manifoldModel (q + 1 + 1)).boundary Y at m
    rw [bdY] at m
    exact m
  have z0 : (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).IsSliceOf α 0 := by
    have a : (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).IsSliceOf SY 0 := by
      rw [SYp]
      exact isSliceOf_prod _ _ _
    set O : Opens (Y × unitInterval) := ⟨{z | (z.2 : ℝ) < l / 6},
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩ with hO
    refine a.of_restrict_eq (O := O) ?_ (fun y => ?_)
    · exact restrict_of_id (SY := SY) (Ψ := ΦY) O (fun z hz => ΦYiid z (le_of_lt hz))
    · change ((0 : unitInterval) : ℝ) < l / 6
      rw [Set.Icc.coe_zero]
      linarith
  have z1 : σ.IsSliceOf α 1 := by
    have a : (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).IsSliceOf SY 1 := by
      rw [SYp]
      exact isSliceOf_prod _ _ _
    refine a.comap φ1.symm.isOpenEmbedding ΦY.symm.isOpenEmbedding fun y => ?_
    exact Prod.ext rfl ((ΦYitop _).2 rfl)
  refine ⟨σ, { total := α, corners := corners, slice_zero := z0, slice_one := z1 }, R0,
    fun W hW ι' => ?_, fun W hW => ?_⟩
  · change Γa.total.restrict W = (α.comap ι ι').restrict W
    refine restrict_eq_of_smoothOn_id ?_ ?_
    · have a : (Γa.total.restrict W).Smooth (α.comap ι ι') Subtype.val := by
        refine smooth_into_comap ι' (smooth_into_comap ΦY.symm.isOpenEmbedding ?_)
        have b : (Γa.total.restrict W).Smooth SY (ι ∘ φ'.symm ∘ Subtype.val) := by
          have s1 : ST.Smooth SY ι := by
            rw [STc]
            exact smooth_comap _ _
          exact s1.comp (φ'i.comp (smooth_comap _ W.isOpen.isOpenEmbedding_subtypeVal))
        exact b.congr_fun fun w => key w.1 (hW _ w.2)
      exact (smoothOn_iff_restrict _ _ _ W).2 a
    · refine (smoothOn_iff_restrict _ _ _ W).2 ?_
      set β := (α.comap ι ι').restrict W with hβ
      have v : β.Smooth (α.comap ι ι') Subtype.val :=
        smooth_comap _ W.isOpen.isOpenEmbedding_subtypeVal
      have a : β.Smooth SY (ΦY.symm ∘ ι ∘ Subtype.val) :=
        (smooth_comap SY ΦY.symm.isOpenEmbedding).comp ((smooth_comap α ι').comp v)
      have b : β.Smooth ST (φ'.symm ∘ Subtype.val) := by
        rw [STc]
        refine smooth_into_comap ιo ?_
        exact a.congr_fun fun w => (key w.1 (hW _ w.2)).symm
      have c := φ's.comp b
      exact c.congr_fun fun w => (φ'.apply_symm_apply w.1).symm
  · exact (restrict_of_id (SY := SY) (Ψ := ΦY) W
      (fun z hz => ΦYiid z (le_of_lt (hW z hz)))).symm

end Novikov
