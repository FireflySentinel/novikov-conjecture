module

public import Novikov.WallSurgery.Realization.EndCollar
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.SmoothCobordism.Slide.Reverse
public import Novikov.SmoothCobordism.Slide.Transfer
public import Novikov.SmoothCobordism.Flow

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  BoundaryParametrization IsCorner)
open Novikov.SmoothCobordism.Slide (isSmoothEmbedding_comp_of_isLocalDiffeomorphAt
  exists_transported_chart exists_partialDiffeomorph_eqOn)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u

theorem isImmersionAtOfComplement_comp_isLocalDiffeomorphAt {E E' H G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G} {M M' N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold I ∞ M] [IsManifold I ∞ M']
    [IsManifold J ∞ N] {f : M → N} {μ : M' → M} {x : M'}
    (hF : Manifold.IsImmersionAtOfComplement F I J ∞ f (μ x))
    (hμ : IsLocalDiffeomorphAt I I ∞ μ x) :
    Manifold.IsImmersionAtOfComplement F I J ∞ (f ∘ μ) x := by
  have hc : ContinuousAt (f ∘ μ) x := hF.continuousAt.comp hμ.contMDiffAt.continuousAt
  obtain ⟨ψ, hx, he⟩ := exists_partialDiffeomorph_eqOn hμ
  set d := ψ.toOpenPartialHomeomorph.trans hF.domChart with hd
  have hdx : x ∈ d.source := by
    refine ⟨hx, ?_⟩
    change ψ x ∈ hF.domChart.source
    rw [← he hx]
    exact hF.mem_domChart_source
  have hψ : ContMDiffOn I I ∞ ψ.toOpenPartialHomeomorph ψ.toOpenPartialHomeomorph.source :=
    ψ.contMDiffOn_toFun
  have hψ' : ContMDiffOn I I ∞ ψ.toOpenPartialHomeomorph.symm
      ψ.toOpenPartialHomeomorph.target := ψ.contMDiffOn_invFun
  have hdm : d ∈ IsManifold.maximalAtlas I ∞ M' := by
    refine Novikov.WallSurgery.Normal.mem_maximalAtlas_of_contMDiffOn d ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hF.domChart_mem_maximalAtlas).comp
        (hψ.mono fun y hy => hy.1) fun y hy => hy.2
    · exact hψ'.comp ((contMDiffOn_symm_of_mem_maximalAtlas hF.domChart_mem_maximalAtlas).mono
        fun v hv => hv.1) fun v hv => hv.2
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc hF.equiv d hF.codChart hdx ?_
    hdm hF.codChart_mem_maximalAtlas fun v hv => ?_
  · change f (μ x) ∈ hF.codChart.source
    exact hF.mem_codChart_source
  · rw [OpenPartialHomeomorph.extend_target] at hv
    obtain ⟨⟨hv₁, hv₂⟩, hv₃⟩ := hv
    have hv' : v ∈ (hF.domChart.extend I).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨hv₁, hv₃⟩
    have h := hF.writtenInCharts hv'
    have hμv : μ ((d.extend I).symm v) = (hF.domChart.extend I).symm v := by
      change μ (ψ.toOpenPartialHomeomorph.symm (hF.domChart.symm (I.symm v))) =
        hF.domChart.symm (I.symm v)
      have m : ψ.toOpenPartialHomeomorph.symm (hF.domChart.symm (I.symm v)) ∈ ψ.source :=
        ψ.toOpenPartialHomeomorph.map_target hv₂
      rw [he m]
      exact ψ.toOpenPartialHomeomorph.right_inv hv₂
    change (hF.codChart.extend J) (f (μ ((d.extend I).symm v))) = hF.equiv (v, 0)
    rw [hμv]
    exact h

theorem cone_coord_nonneg {k : ℕ} {a v : Model k}
    (hv : v ∈ posTangentConeAt (range (cobordismModel (k + 1))) a) (i : Fin 2)
    (h : coord k i a = 0) : 0 ≤ coord k i v := by
  have hmin : IsLocalMinOn (coord k i) (range (cobordismModel (k + 1))) a := by
    refine Eventually.mono self_mem_nhdsWithin fun b hb => ?_
    have hb' : b ∈ range (cobordismModel (k + 1)) := hb
    rw [range_cobordismModel] at hb'
    rw [h]
    exact hb' i
  exact hmin.hasFDerivWithinAt_nonneg (coord k i).hasFDerivAt.hasFDerivWithinAt hv

theorem cone_map {k : ℕ} {W W' : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    [IsManifold (cobordismModel (k + 1)) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W']
    [IsManifold (cobordismModel (k + 1)) ∞ W'] {Φ : W → W'} {y : W}
    (hΦ : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) Φ y) {v : Model k}
    (hv : v ∈ posTangentConeAt (range (cobordismModel (k + 1)))
      (extChartAt (cobordismModel (k + 1)) y y)) :
    (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) Φ y v) ∈
      posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) (Φ y) (Φ y)) := by
  set I := cobordismModel (k + 1) with hI
  set a := extChartAt I y y with ha
  set g : Model k → Model k := writtenInExtChartAt I I y Φ with hg
  set D : Model k →L[ℝ] Model k := mfderiv I I Φ y with hD
  have hd : HasFDerivWithinAt g D (range I) a := hΦ.hasMFDerivAt.2
  have har : a ∈ range I := by
    rw [ha, extChartAt_coe]
    exact mem_range_self _
  have hline : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • v ∈ range I := by
    have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ coord k i (a + t • v) := by
      refine eventually_all.2 fun i => ?_
      have h₀ : 0 ≤ coord k i a := by
        have := har
        rw [range_cobordismModel] at this
        exact this i
      rcases h₀.eq_or_lt with h | h
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [map_add, map_smul, ← h, zero_add, smul_eq_mul]
        exact mul_nonneg (le_of_lt ht) (cone_coord_nonneg hv i h.symm)
      · have hc : Continuous fun t : ℝ => coord k i (a + t • v) := by fun_prop
        have ht : ∀ᶠ t : ℝ in 𝓝 0, 0 < coord k i (a + t • v) :=
          (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using h))
        exact (ht.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
    exact h.mono fun t ht => by
      rw [range_cobordismModel]
      exact ht
  have hg0 : g a = extChartAt I (Φ y) (Φ y) := by
    change extChartAt I (Φ y) (Φ ((extChartAt I y).symm (extChartAt I y y))) = _
    rw [extChartAt_to_inv]
  have hgr : ∀ b, g b ∈ range I := fun b => by
    change extChartAt I (Φ y) _ ∈ range I
    rw [extChartAt_coe]
    exact mem_range_self _
  have htl : Tendsto (fun t : ℝ => a + t • v) (𝓝[>] 0) (𝓝[range I] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hline⟩
    have : Continuous fun t : ℝ => a + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmul : Tendsto (fun t : ℝ => t⁻¹ • (g (a + t • v) - g a)) (𝓝[>] 0) (𝓝 (D v)) := by
    have h₁ : HasDerivWithinAt (fun t : ℝ => g (a + t • v)) (D v)
        {t : ℝ | 0 < t ∧ a + t • v ∈ range I} 0 := by
      have hl : HasDerivWithinAt (fun t : ℝ => a + t • v) v
          {t : ℝ | 0 < t ∧ a + t • v ∈ range I} 0 := by
        have := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a
        rw [one_smul] at this
        exact this.hasDerivWithinAt
      have h0 : a + (0 : ℝ) • v = a := by rw [zero_smul, add_zero]
      exact (h0.symm ▸ hd : HasFDerivWithinAt g D (range I) (a + (0 : ℝ) • v)).comp_hasDerivWithinAt
        (f := fun t : ℝ => a + t • v) 0 hl fun t ht => ht.2
    have h₂ := hasDerivWithinAt_iff_tendsto_slope.1 h₁
    have hf : 𝓝[{t : ℝ | 0 < t ∧ a + t • v ∈ range I} \ {0}] 0 = 𝓝[>] (0 : ℝ) := by
      refine le_antisymm (nhdsWithin_mono _ fun t ht => ht.1.1) (le_inf nhdsWithin_le_nhds ?_)
      refine le_principal_iff.2 ?_
      filter_upwards [hline, self_mem_nhdsWithin] with t h₃ (h₄ : 0 < t)
      exact ⟨⟨h₄, h₃⟩, h₄.ne'⟩
    rw [hf] at h₂
    refine h₂.congr fun t => ?_
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
  rw [← hg0]
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => Real.toNNReal t⁻¹)
    (fun t => g (a + t • v) - g a) ?_ ?_ ?_
  · have h₁ := (hd.continuousWithinAt.tendsto.comp htl).sub (tendsto_const_nhds (x := g a))
    simpa using h₁
  · refine Eventually.of_forall fun t => ?_
    rw [add_sub_cancel]
    exact hgr _
  · refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 ht.le)]

theorem isCorner_of_isLocalDiffeomorphAt {k : ℕ} {W W' : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    [IsManifold (cobordismModel (k + 1)) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W']
    [IsManifold (cobordismModel (k + 1)) ∞ W'] {Φ : W → W'} {y : W}
    (hΦ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ Φ y)
    (hy : IsCorner (n := k + 1) y) : IsCorner (n := k + 1) (Φ y) := by
  set I := cobordismModel (k + 1) with hI
  obtain ⟨ψ, hψy, he⟩ := exists_partialDiffeomorph_eqOn hΦ
  set e := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) y with hee
  have hem : e ∈ IsManifold.maximalAtlas I ∞ W := IsManifold.chart_mem_maximalAtlas y
  have hey : y ∈ e.source := mem_chart_source _ y
  obtain ⟨d, hdm, hsrc, hval⟩ := exists_transported_chart (J := I) ψ.toOpenPartialHomeomorph
    ψ.contMDiffOn_toFun ψ.contMDiffOn_invFun e hem
  have hΦy : Φ y = ψ y := he hψy
  have h := hval y hψy
  have h₀ := coord_extend_eq_zero_of_isCorner (e := e) hem hey hy
  have hv : d (ψ y) = e y := I.injective h
  refine Novikov.WallSurgery.Normal.isCorner_of_chart (W := W') hdm (hΦy ▸ hsrc y hψy hey) ?_ ?_
  · rw [hΦy, hv]
    exact h₀ 0
  · rw [hΦy, hv]
    exact h₀ 1

theorem isLocalDiffeomorphAt_scaleInterval {a : ℝ} (ha : 1 ≤ a) (t : unitInterval)
    (ht : a * t < 1) : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (a * t)) t := by
  have a0 : 0 < a := lt_of_lt_of_le one_pos ha
  have val : ∀ (b : ℝ), 0 ≤ b → ∀ t : unitInterval, b * t < 1 →
      (projIcc (0 : ℝ) 1 zero_le_one (b * t) : ℝ) = b * t := fun b hb t h =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨mul_nonneg hb t.2.1, h.le⟩)
  have smooth : ∀ (b : ℝ), 0 ≤ b → ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (b * t)) {t | b * t < 1} := by
    intro b hb
    have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : unitInterval => b * (t : ℝ) :=
      contMDiff_const.mul contMDiff_subtypeVal_Icc
    exact contMDiffOn_projIcc.comp h.contMDiffOn fun s hs =>
      ⟨mul_nonneg hb s.2.1, le_of_lt hs⟩
  have opn : ∀ b : ℝ, IsOpen {t : unitInterval | b * t < 1 ∧ (t : ℝ) < 1} := fun b =>
    (isOpen_lt (continuous_const.mul continuous_subtype_val) continuous_const).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have inv : ∀ t : unitInterval, a * t < 1 → a⁻¹ * (projIcc (0 : ℝ) 1 zero_le_one (a * t) : ℝ) = t :=
    fun t h => by rw [val a a0.le t h, inv_mul_cancel_left₀ a0.ne']
  have inv' : ∀ s : unitInterval, a⁻¹ * s < 1 →
      a * (projIcc (0 : ℝ) 1 zero_le_one (a⁻¹ * s) : ℝ) = s := fun s h => by
    rw [val a⁻¹ (inv_nonneg.2 a0.le) s h, mul_inv_cancel_left₀ a0.ne']
  have small : (t : ℝ) < 1 := (le_mul_of_one_le_left t.2.1 ha).trans_lt ht
  let Φ : PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) unitInterval unitInterval ∞ := {
    toFun := fun t => projIcc (0 : ℝ) 1 zero_le_one (a * t)
    invFun := fun s => projIcc (0 : ℝ) 1 zero_le_one (a⁻¹ * s)
    source := {t | a * t < 1 ∧ (t : ℝ) < 1}
    target := {s | a⁻¹ * s < 1 ∧ (s : ℝ) < 1}
    map_source' := fun t ht => by
      refine ⟨?_, ?_⟩
      · change a⁻¹ * (projIcc (0 : ℝ) 1 zero_le_one (a * t) : ℝ) < 1
        rw [inv t ht.1]
        exact ht.2
      · change (projIcc (0 : ℝ) 1 zero_le_one (a * t) : ℝ) < 1
        rw [val a a0.le t ht.1]
        exact ht.1
    map_target' := fun s hs => by
      refine ⟨?_, ?_⟩
      · change a * (projIcc (0 : ℝ) 1 zero_le_one (a⁻¹ * s) : ℝ) < 1
        rw [inv' s hs.1]
        exact hs.2
      · change (projIcc (0 : ℝ) 1 zero_le_one (a⁻¹ * s) : ℝ) < 1
        rw [val a⁻¹ (inv_nonneg.2 a0.le) s hs.1]
        exact hs.1
    left_inv' := fun t ht => by
      change projIcc (0 : ℝ) 1 zero_le_one (a⁻¹ * (projIcc (0 : ℝ) 1 zero_le_one (a * t) : ℝ)) = t
      rw [inv t ht.1, projIcc_val]
    right_inv' := fun s hs => by
      change projIcc (0 : ℝ) 1 zero_le_one (a * (projIcc (0 : ℝ) 1 zero_le_one (a⁻¹ * s) : ℝ)) = s
      rw [inv' s hs.1, projIcc_val]
    open_source := opn a
    open_target := opn a⁻¹
    contMDiffOn_toFun := (smooth a a0.le).mono fun _ h => h.1
    contMDiffOn_invFun := (smooth a⁻¹ (inv_nonneg.2 a0.le)).mono fun _ h => h.1 }
  exact Φ.isLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ ⟨ht, small⟩

def halfFlip (t : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (1 / 2 - t)

theorem coe_halfFlip {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (halfFlip t : ℝ) = 1 / 2 - t := by
  have h : (1 / 2 - (t : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.1]⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)

theorem halfFlip_halfFlip {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    halfFlip (halfFlip t) = t := by
  have h₁ := coe_halfFlip ht
  have h₂ : (halfFlip t : ℝ) ≤ 1 / 2 := by
    rw [h₁]
    linarith [t.2.1]
  refine Subtype.ext ?_
  rw [coe_halfFlip h₂, h₁, sub_sub_cancel]

theorem continuous_halfFlip : Continuous halfFlip :=
  continuous_projIcc.comp (continuous_const.sub continuous_subtype_val)

theorem contMDiffAt_halfFlip {t : unitInterval} (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1 / 2) :
    ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ halfFlip t := by
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun s : unitInterval => 1 / 2 - (s : ℝ) :=
    contMDiff_const.sub contMDiff_subtypeVal_Icc
  have hp : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_projIcc
  have hm : (1 / 2 - (t : ℝ)) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact (hp.contMDiffAt (Icc_mem_nhds hm.1 hm.2)).comp t hs.contMDiffAt

section Matching

variable {k : ℕ} {Q M M' : Type*} [TopologicalSpace Q] [ChartedSpace (ManifoldHalfSpace (k + 1)) Q]
  [IsManifold (manifoldModel (k + 1)) ∞ Q] [TopologicalSpace M]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M]
  [IsManifold (cobordismModel (k + 1)) ∞ M] [TopologicalSpace M']
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M']
  [IsManifold (cobordismModel (k + 1)) ∞ M']

omit [IsManifold (manifoldModel (k + 1)) ∞ Q] [IsManifold (cobordismModel (k + 1)) ∞ M]
  [IsManifold (cobordismModel (k + 1)) ∞ M'] in
theorem exists_matching_map (κ : Q × unitInterval → M) (κ' : Q × unitInterval → M')
    (A : Opens M) (B : Opens M')
    (hκ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p)
    (hκ' : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ' p)
    (hB : ∀ (q : Q) (t : unitInterval), 0 < (t : ℝ) → κ' (q, t) ∈ B) (a : A) (b : B) (q : Q) (t : unitInterval)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1 / 2) (ha : (a : M) = κ (q, t)) :
    ∃ g : A → B, ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ g a ∧
      ∀ᶠ a' : A in 𝓝 a, ∃ (q' : Q) (t' : unitInterval), 0 < (t' : ℝ) ∧ (t' : ℝ) < 1 / 2 ∧ (a' : M) = κ (q', t') ∧
        (g a' : M') = κ' (q', halfFlip t') := by
  classical
  have hl := hκ (q, t) (by linarith : (t : ℝ) < 1)
  set inv := hl.localInverse with hinv
  have hmem : (a : M) ∈ inv.source := ha ▸ hl.localInverse_mem_source
  have hia : inv (a : M) = (q, t) := by
    rw [ha]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  set F : M → M' := fun x => κ' ((inv x).1, halfFlip (inv x).2) with hF
  have htf : 0 < (halfFlip t : ℝ) ∧ (halfFlip t : ℝ) < 1 := by
    rw [coe_halfFlip ht₁.le]
    exact ⟨by linarith, by linarith⟩
  have hFa : F a ∈ B := by
    change κ' ((inv (a : M)).1, halfFlip (inv (a : M)).2) ∈ B
    rw [hia]
    exact hB _ _ htf.1
  have hinvs : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ inv (a : M) :=
    hl.contMDiffOn_localInverse.contMDiffAt (inv.open_source.mem_nhds hmem)
  have hFs : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ F (a : M) := by
    have h₀ : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ halfFlip (inv (a : M)).2 := by
      rw [hia]
      exact contMDiffAt_halfFlip ht₀ ht₁
    have h₁ : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
        (fun x => ((inv x).1, halfFlip (inv x).2)) (a : M) :=
      hinvs.fst.prodMk
        (ContMDiffAt.comp (g := halfFlip) (f := fun x => (inv x).2) (a : M) h₀ hinvs.snd)
    have h₂ : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ'
        ((inv (a : M)).1, halfFlip (inv (a : M)).2) := by
      rw [hia]
      exact (hκ' _ htf.2).contMDiffAt
    exact h₂.comp (a : M) h₁
  refine ⟨liftTo B b fun a' : A => F a', ?_, ?_⟩
  · exact contMDiffAt_liftTo B b (hFs.comp a contMDiff_subtype_val.contMDiffAt) hFa
  · have h₁ : ∀ᶠ x in 𝓝 (a : M), x ∈ inv.source := inv.open_source.mem_nhds hmem
    have h₂ : ∀ᶠ x in 𝓝 (a : M), 0 < ((inv x).2 : ℝ) ∧ ((inv x).2 : ℝ) < 1 / 2 := by
      have hc : ContinuousAt (fun x => ((inv x).2 : ℝ)) (a : M) :=
        continuous_subtype_val.continuousAt.comp hinvs.continuousAt.snd
      have hv₀ : 0 < ((inv (a : M)).2 : ℝ) := by
        rw [hia]
        exact ht₀
      have hv₁ : ((inv (a : M)).2 : ℝ) < 1 / 2 := by
        rw [hia]
        exact ht₁
      exact (hc.eventually (lt_mem_nhds hv₀)).and (hc.eventually (gt_mem_nhds hv₁))
    have h₃ := (continuous_subtype_val.continuousAt (x := a)).tendsto.eventually (h₁.and h₂)
    filter_upwards [h₃] with a' ha'
    obtain ⟨h₄, h₅, h₆⟩ := ha'
    have hr : κ (inv (a' : M)) = a' := hl.localInverse_right_inv h₄
    have hFB : F a' ∈ B := hB _ _ (by
      rw [coe_halfFlip h₆.le]
      linarith)
    refine ⟨(inv (a' : M)).1, (inv (a' : M)).2, h₅, h₆, hr.symm, ?_⟩
    change ((if h : F a' ∈ B then (⟨F a', h⟩ : B) else b : B) : M') = F a'
    rw [dite_eq_left hFB]

end Matching

theorem isLocalDiffeomorphAt_congr {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N] {f g : M → N}
    {x : M} (h : IsLocalDiffeomorphAt J J ∞ f x) (he : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt J J ∞ g x := by
  obtain ⟨ψ, hx, hψ⟩ := exists_partialDiffeomorph_eqOn h
  obtain ⟨U, hU, Uo, xU⟩ := eventually_nhds_iff.1 he
  set r := ψ.toOpenPartialHomeomorph.restrOpen U Uo with hr
  have eq : EqOn g ψ (ψ.source ∩ U) := fun z hz => (hU z hz.2).symm.trans (hψ hz.1)
  let χ : PartialDiffeomorph J J M N ∞ := {
    toFun := g
    invFun := ψ.invFun
    source := ψ.source ∩ U
    target := r.target
    map_source' := fun z hz => by
      rw [eq hz]
      exact r.map_source hz
    map_target' := fun w hw => r.map_target hw
    left_inv' := fun z hz => by
      rw [eq hz]
      exact ψ.left_inv' hz.1
    right_inv' := fun w hw => by
      have m : ψ.invFun w ∈ ψ.source ∩ U := r.map_target hw
      rw [eq m]
      exact ψ.right_inv' hw.1
    open_source := r.open_source
    open_target := r.open_target
    contMDiffOn_toFun := (ψ.contMDiffOn_toFun.mono fun z hz => hz.1).congr eq
    contMDiffOn_invFun := ψ.contMDiffOn_invFun.mono fun z hz => hz.1 }
  exact χ.isLocalDiffeomorphAt J J ∞ ⟨hx, xU⟩

theorem isLocalDiffeomorphAt_extend {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N P : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold J ∞ N] [TopologicalSpace P] [ChartedSpace H P] (A : Opens N)
    {ι : A → P} (hι : IsLocalDiffeomorph J J ∞ ι) {Φ : N → P}
    (hΦ : ∀ y (h : y ∈ A), Φ y = ι ⟨y, h⟩) (y : N) (hy : y ∈ A) :
    IsLocalDiffeomorphAt J J ∞ Φ y := by
  have hv := isLocalDiffeomorphAt_val (J := J) A ⟨y, hy⟩
  set inv := hv.localInverse with hinv
  have hmem : y ∈ inv.source := hv.localInverse_mem_source
  have h₁ : IsLocalDiffeomorphAt J J ∞ inv y := hv.localInverse_isLocalDiffeomorphAt
  have h₂ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hι (inv y))
  refine isLocalDiffeomorphAt_congr h₂ ?_
  filter_upwards [inv.open_source.mem_nhds hmem] with z hz
  have hr : ((inv z : A) : N) = z := hv.localInverse_right_inv hz
  have hzA : z ∈ A := hr ▸ (inv z).2
  rw [hΦ z hzA]
  exact congrArg ι (Subtype.ext hr)

theorem isImmersionAtOfComplement_isLocalDiffeomorphAt_comp {E E' H G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G} {M N P : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    [TopologicalSpace P] [ChartedSpace G P] [IsManifold I ∞ M] [IsManifold J ∞ N]
    [IsManifold J ∞ P] {S : M → N} {Φ : N → P} {x : M}
    (hS : Manifold.IsImmersionAtOfComplement F I J ∞ S x)
    (hΦ : IsLocalDiffeomorphAt J J ∞ Φ (S x)) :
    Manifold.IsImmersionAtOfComplement F I J ∞ (Φ ∘ S) x := by
  have hcont : ContinuousAt (Φ ∘ S) x := hΦ.contMDiffAt.continuousAt.comp hS.continuousAt
  obtain ⟨ψ, hψx, hψ⟩ := exists_partialDiffeomorph_eqOn hΦ
  obtain ⟨d, hdm, hmem, hval⟩ := exists_transported_chart (J := J) ψ.toOpenPartialHomeomorph
    ψ.contMDiffOn_toFun ψ.contMDiffOn_invFun hS.codChart hS.codChart_mem_maximalAtlas
  have hpre : S ⁻¹' ψ.source ∈ 𝓝 x :=
    hS.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hψx)
  obtain ⟨U, hU, Uo, xU⟩ := mem_nhds_iff.1 hpre
  obtain ⟨e, hem, hesrc, hext⟩ := Novikov.SmoothCobordism.Slide.exists_restricted_chart (I := I)
    hS.domChart hS.domChart_mem_maximalAtlas U Uo
  have hΦψ : ∀ z, S z ∈ ψ.source → (Φ ∘ S) z = ψ (S z) := fun z hz => hψ hz
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hcont hS.equiv e d
    ((hesrc x).2 ⟨hS.mem_domChart_source, xU⟩)
    (by rw [hΦψ x hψx]; exact hmem _ hψx hS.mem_codChart_source) hem hdm fun v hv => ?_
  obtain ⟨hv₁, hv₂, hv₃⟩ := hext v hv
  have h₁ := hS.writtenInCharts hv₁
  change (d.extend J) (Φ (S ((e.extend I).symm v))) = hS.equiv (v, 0)
  rw [hv₃]
  have m : S ((hS.domChart.extend I).symm v) ∈ ψ.source := hU hv₂
  have e₁ : Φ (S ((hS.domChart.extend I).symm v)) = ψ (S ((hS.domChart.extend I).symm v)) := hψ m
  rw [e₁]
  exact (hval _ m).trans h₁

theorem isSmoothEmbedding_comp_opens {E E' H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
    {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [TopologicalSpace N]
    [ChartedSpace G N] [TopologicalSpace P] [ChartedSpace G P] [T2Space P] [IsManifold I ∞ M]
    [IsManifold J ∞ N] [IsManifold J ∞ P] {S : M → N}
    (hS : Manifold.IsSmoothEmbedding I J ∞ S) (A : Opens N) (hmem : ∀ x, S x ∈ A) {ι : A → P}
    (hι : IsLocalDiffeomorph J J ∞ ι) (hinj : Injective ι) :
    Manifold.IsSmoothEmbedding I J ∞ fun x => ι ⟨S x, hmem x⟩ := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    refine ⟨(show Manifold.IsImmersionOfComplement E' I J ∞ fun x => ι ⟨S x, hmem x⟩ from
      fun x => (hM.false x).elim).isImmersion, ?_⟩
    exact (isEmbedding_iff _).2 ⟨IsInducing.of_subsingleton _, fun x => (hM.false x).elim⟩
  | inr hM =>
    obtain ⟨x₀⟩ := hM
    let Φ : N → P := fun y => if h : y ∈ A then ι ⟨y, h⟩ else ι ⟨S x₀, hmem x₀⟩
    have hΦv : ∀ y (h : y ∈ A), Φ y = ι ⟨y, h⟩ := fun y h => dite_eq_left h
    have hΦ : ∀ y ∈ (A : Set N), IsLocalDiffeomorphAt J J ∞ Φ y := fun y hy =>
      isLocalDiffeomorphAt_extend A hι hΦv y hy
    have h := isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (O := (A : Set N)) hS hmem hΦ
      (fun a ha b hb e => by
        rw [hΦv a ha, hΦv b hb] at e
        exact congrArg Subtype.val (hinj e))
    exact (funext fun x => hΦv _ (hmem x) : Φ ∘ S = fun x => ι ⟨S x, hmem x⟩) ▸ h

theorem mem_boundary_iff_of_isLocalDiffeomorphAt {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N P : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace P] [ChartedSpace H P] {Φ : N → P}
    {y : N} (h : IsLocalDiffeomorphAt J J ∞ Φ y) : Φ y ∈ J.boundary P ↔ y ∈ J.boundary N := by
  change J.IsBoundaryPoint (Φ y) ↔ J.IsBoundaryPoint y
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  exact not_congr (h.isInteriorPoint_iff (by simp)).symm

theorem fst_mem_boundary {k : ℕ} {Q M : Type*} [TopologicalSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [TopologicalSpace M]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M]
    [IsManifold (manifoldModel (k + 1)) ∞ Q] {κ : Q × unitInterval → M} {q : Q} {t : unitInterval}
    (h : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ (q, t))
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (hb : κ (q, t) ∈ (cobordismModel (k + 1)).boundary M) :
    q ∈ (manifoldModel (k + 1)).boundary Q := by
  have h₁ := (mem_boundary_iff_of_isLocalDiffeomorphAt h).1 hb
  change (q, t) ∈ ((manifoldModel (k + 1)).prod (𝓡∂ 1)).boundary (Q × unitInterval) at h₁
  rw [ModelWithCorners.boundary_prod, boundary_Icc] at h₁
  rcases h₁ with h₁ | h₁
  · rcases h₁.2 with h₂ | h₂
    · have : t = 0 := h₂
      rw [this] at ht₀
      exact absurd ht₀ (lt_irrefl 0)
    · have : t = 1 := h₂
      rw [this] at ht₁
      exact absurd ht₁ (lt_irrefl 1)
  · exact h₁.1

abbrev upperCompl {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) : Opens c.total :=
  ⟨(range c.upper)ᶜ,
    (isCompact_range c.upper_isSmoothEmbedding.isEmbedding.continuous).isClosed.isOpen_compl⟩

abbrev lowerCompl {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) : Opens c.total :=
  ⟨(range c.lower)ᶜ,
    (isCompact_range c.lower_isSmoothEmbedding.isEmbedding.continuous).isClosed.isOpen_compl⟩

structure Composition {k : ℕ} {V Q V'' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B B' : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V Q B)
    (c' : RelativeCobordism Q V'' B') where
  κ₁ : Q × unitInterval → c.total
  κ₂ : Q × unitInterval → c'.total
  continuous₁ : Continuous κ₁
  continuous₂ : Continuous κ₂
  injective₁ : Injective κ₁
  injective₂ : Injective κ₂
  zero₁ : ∀ q, κ₁ (q, 0) = c.upper q
  zero₂ : ∀ q, κ₂ (q, 0) = c'.lower q
  local₁ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
    IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ₁ p
  local₂ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
    IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ₂ p
  side₁ : ∀ b t, ∃ s, κ₁ (c.boundary₁ b, t) = c.side (b, s)
  side₂ : ∀ b t, ∃ s, κ₂ (c'.boundary₀ b, t) = c'.side (b, s)
  notMem₁ : ∀ p, κ₁ p ∉ range c.lower
  notMem₂ : ∀ p, κ₂ p ∉ range c'.upper
  d : RelativeCobordism V V'' B
  first : upperCompl c → d.total
  second : lowerCompl c' → d.total
  first_local : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ first
  second_local : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ second
  first_injective : Injective first
  second_injective : Injective second
  cover : ∀ z, (∃ a, first a = z) ∨ ∃ b, second b = z
  matching : ∀ a b, first a = second b ↔ ∃ (q : Q) (t : unitInterval), 0 < (t : ℝ) ∧ (t : ℝ) < 1 / 2 ∧
    (a : c.total) = κ₁ (q, t) ∧ (b : c'.total) = κ₂ (q, halfFlip t)
  boundary₀_eq : ∀ b, d.boundary₀ b = c.boundary₀ b
  lower_eq : ∀ v, ∃ h : c.lower v ∈ upperCompl c, d.lower v = first ⟨c.lower v, h⟩
  upper_eq : ∀ v, ∃ h : c'.upper v ∈ lowerCompl c', d.upper v = second ⟨c'.upper v, h⟩
  side_eq : ∀ b t, (∃ s, ∃ h : c.side (b, s) ∈ upperCompl c, d.side (b, t) = first ⟨_, h⟩) ∨
    ∃ b' s, c'.boundary₀ b' = c.boundary₁ b ∧
      ∃ h : c'.side (b', s) ∈ lowerCompl c', d.side (b, t) = second ⟨_, h⟩

theorem nonempty_composition {k : ℕ} {V Q V'' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B B' : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V Q B)
    (c' : RelativeCobordism Q V'' B') : Nonempty (Composition c c') := by
  classical
  obtain ⟨κ₁, δ₁, δ₁0, δ₁1, κ₁c, κ₁i, κ₁z, κ₁s, κ₁l, κ₁u, κ₁0⟩ := exists_endCollar c.reverse
  obtain ⟨κ₂, δ₂, δ₂0, δ₂1, κ₂c, κ₂i, κ₂z, κ₂s, κ₂l, κ₂u, κ₂0⟩ := exists_endCollar c'
  change Q × unitInterval → c.total at κ₁
  have κ₁z' : ∀ q, κ₁ (q, 0) = c.upper q := κ₁z
  have κ₁side : ∀ b (t s : unitInterval), (s : ℝ) = δ₁ * t →
      κ₁ (c.boundary₁ b, t) = c.side (b, unitInterval.symm s) := κ₁s
  have κ₁low : ∀ p, κ₁ p ∉ range c.lower := κ₁u
  have κ₁up : ∀ p, κ₁ p ∈ range c.upper → p.2 = 0 := κ₁0
  have κ₁loc : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ₁ p := κ₁l
  set A := upperCompl c with hA
  set A' := lowerCompl c' with hA'
  have κ₁A : ∀ (q : Q) (t : unitInterval), 0 < (t : ℝ) → κ₁ (q, t) ∈ A := fun q t ht h => by
    have h₀ : t = 0 := κ₁up _ h
    rw [h₀] at ht
    exact absurd ht (lt_irrefl 0)
  have κ₂A : ∀ (q : Q) (t : unitInterval), 0 < (t : ℝ) → κ₂ (q, t) ∈ A' := fun q t ht h => by
    have h₀ : t = 0 := κ₂0 _ h
    rw [h₀] at ht
    exact absurd ht (lt_irrefl 0)
  set R : A → A' → Prop := fun a b => ∃ (q : Q) (t : unitInterval), 0 < (t : ℝ) ∧
    (t : ℝ) < 1 / 2 ∧ (a : c.total) = κ₁ (q, t) ∧ (b : c'.total) = κ₂ (q, halfFlip t) with hR
  have flip_mem : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 / 2 →
      0 < (halfFlip t : ℝ) ∧ (halfFlip t : ℝ) < 1 / 2 := fun t h₀ h₁ => by
    rw [coe_halfFlip h₁.le]
    exact ⟨by linarith, by linarith⟩
  have hRs : IsSmoothMatching (cobordismModel (k + 1)) R := by
    refine { right_unique := ?_, left_unique := ?_, isClosed := ?_, extendLeft := ?_,
             extendRight := ?_ }
    · rintro a b b' ⟨q, t, -, -, ha, hb⟩ ⟨q', t', -, -, ha', hb'⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (κ₁i (ha.symm.trans ha'))
      dsimp only at h₁ h₂
      refine Subtype.ext (hb.trans (Eq.trans ?_ hb'.symm))
      rw [h₁, h₂]
    · rintro a a' b ⟨q, t, -, ht, ha, hb⟩ ⟨q', t', -, ht', ha', hb'⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (κ₂i (hb.symm.trans hb'))
      dsimp only at h₁ h₂
      have h₃ : t = t' := by
        rw [← halfFlip_halfFlip ht.le, h₂, halfFlip_halfFlip ht'.le]
      refine Subtype.ext (ha.trans (Eq.trans ?_ ha'.symm))
      rw [h₁, h₃]
    · set C : Set (c.total × c'.total) := (fun p : Q × unitInterval => (κ₁ p, κ₂ (p.1, halfFlip p.2)))
        '' {p | (p.2 : ℝ) ≤ 1 / 2} with hC
      have Cc : IsClosed C := by
        refine (IsCompact.image ?_ (κ₁c.prodMk (κ₂c.comp (continuous_fst.prodMk
          (continuous_halfFlip.comp continuous_snd))))).isClosed
        exact (isClosed_le (continuous_subtype_val.comp continuous_snd)
          continuous_const).isCompact
      have e : {p : A × A' | R p.1 p.2} = (fun p : A × A' => ((p.1 : c.total), (p.2 : c'.total)))
          ⁻¹' C := by
        ext p
        constructor
        · rintro ⟨q, t, -, ht, ha, hb⟩
          exact ⟨(q, t), ht.le, Prod.ext ha.symm hb.symm⟩
        · rintro ⟨⟨q, t⟩, ht, h⟩
          obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
          dsimp only at ha hb
          change (t : ℝ) ≤ 1 / 2 at ht
          refine ⟨q, t, ?_, ?_, ha.symm, hb.symm⟩
          · refine lt_of_le_of_ne t.2.1 fun h₀ => p.1.2 ?_
            have h₁ : t = 0 := Subtype.ext h₀.symm
            rw [← ha, h₁, κ₁z']
            exact mem_range_self _
          · refine lt_of_le_of_ne ht fun h₀ => p.2.2 ?_
            have h₁ : halfFlip t = 0 := Subtype.ext (by
              rw [coe_halfFlip ht, h₀, sub_self]
              rfl)
            rw [← hb, h₁, κ₂z]
            exact mem_range_self _
      rw [e]
      exact Cc.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    · rintro a b ⟨q, t, ht₀, ht₁, ha, hb⟩
      obtain ⟨g, hg, h⟩ := exists_matching_map κ₁ κ₂ A A' κ₁loc κ₂l κ₂A a b q t ht₀ ht₁ ha
      refine ⟨g, hg, h.mono fun a' ⟨q', t', h₀, h₁, ha', hb'⟩ => ⟨q', t', h₀, h₁, ha', hb'⟩⟩
    · rintro a b ⟨q, t, ht₀, ht₁, ha, hb⟩
      obtain ⟨f₀, f₁⟩ := flip_mem t ht₀ ht₁
      obtain ⟨g, hg, h⟩ := exists_matching_map κ₂ κ₁ A' A κ₂l κ₁loc κ₁A b a q (halfFlip t) f₀ f₁ hb
      refine ⟨g, hg, h.mono fun b' ⟨q', t', h₀, h₁, hb', ha'⟩ => ?_⟩
      obtain ⟨g₀, g₁⟩ := flip_mem t' h₀ h₁
      exact ⟨q', halfFlip t', g₀, g₁, ha', by rw [halfFlip_halfFlip h₁.le]; exact hb'⟩
  have hMo := hRs.isOpenMatching
  obtain ⟨cs, sm, hl, hr⟩ := exists_isManifold_glued hRs
  have T2 : T2Space (Glued hRs.toIsPartialMatching) := t2Space_glued _ hMo hRs.isClosed
  have SC : SecondCountableTopology (Glued hRs.toIsPartialMatching) :=
    secondCountableTopology_glued _ hMo
  have CS : CompactSpace (Glued hRs.toIsPartialMatching) := by
    have small : ∀ {Y : Type u} [TopologicalSpace Y]
        [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) Y]
        (κ : Q × unitInterval → Y), (∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
          IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p) →
        IsOpen (κ '' {p | (p.2 : ℝ) < 1 / 4}) := by
      intro Y _ _ κ hκ
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp' : (p.2 : ℝ) < 1 / 4 := hp
      obtain ⟨ψ, hψ, he⟩ := exists_partialDiffeomorph_eqOn (hκ p (by linarith))
      have hO : IsOpen (ψ.source ∩ {p : Q × unitInterval | (p.2 : ℝ) < 1 / 4}) :=
        ψ.open_source.inter (isOpen_lt (continuous_subtype_val.comp continuous_snd)
          continuous_const)
      have h₁ := ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO inter_subset_left
      refine mem_of_superset (h₁.mem_nhds ⟨p, ⟨hψ, hp⟩, (he hψ).symm⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz.2, he hz.1⟩
    set K : Set A := Subtype.val ⁻¹' (κ₁ '' {p | (p.2 : ℝ) < 1 / 4})ᶜ with hK
    set L : Set A' := Subtype.val ⁻¹' (κ₂ '' {p | (p.2 : ℝ) < 1 / 4})ᶜ with hL
    have Kc : IsCompact K := by
      refine Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
        (small κ₁ κ₁loc).isClosed_compl.isCompact fun w hw => ?_
      refine ⟨⟨w, fun ⟨q, hq⟩ => hw ⟨(q, 0), ?_, (κ₁z' q).trans hq⟩⟩, rfl⟩
      change ((0 : unitInterval) : ℝ) < 1 / 4
      norm_num
    have Lc : IsCompact L := by
      refine Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
        (small κ₂ κ₂l).isClosed_compl.isCompact fun w hw => ?_
      refine ⟨⟨w, fun ⟨q, hq⟩ => hw ⟨(q, 0), ?_, (κ₂z q).trans hq⟩⟩, rfl⟩
      change ((0 : unitInterval) : ℝ) < 1 / 4
      norm_num
    refine compactSpace_glued _ Kc Lc fun z _ => ?_
    have hz : z ∈ range (glueInl hRs.toIsPartialMatching) ∪ range (glueInr hRs.toIsPartialMatching) :=
      range_glueInl_union_range_glueInr hRs.toIsPartialMatching ▸ mem_univ z
    rcases hz with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ K
      · exact Or.inl (mem_image_of_mem _ ha)
      obtain ⟨⟨q, t⟩, ht, h⟩ := not_not.1 ha
      change (t : ℝ) < 1 / 4 at ht
      have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h₀ => a.2 (by
        have h₁ : t = 0 := Subtype.ext h₀.symm
        rw [← h, h₁, κ₁z']
        exact mem_range_self _)
      obtain ⟨g₀, g₁⟩ := flip_mem t t0 (by linarith)
      set b : A' := ⟨κ₂ (q, halfFlip t), κ₂A q _ g₀⟩ with hb
      refine Or.inr ⟨b, ?_, ((glueInl_eq_glueInr _).2 ⟨q, t, t0, by linarith, h.symm, rfl⟩).symm⟩
      rintro ⟨⟨q', t'⟩, ht', h'⟩
      change (t' : ℝ) < 1 / 4 at ht'
      have h₂ := congrArg (fun p : Q × unitInterval => (p.2 : ℝ)) (κ₂i h')
      dsimp only at h₂
      rw [coe_halfFlip (by linarith : (t : ℝ) ≤ 1 / 2)] at h₂
      linarith
    · by_cases hb : b ∈ L
      · exact Or.inr (mem_image_of_mem _ hb)
      obtain ⟨⟨q, t⟩, ht, h⟩ := not_not.1 hb
      change (t : ℝ) < 1 / 4 at ht
      have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h₀ => b.2 (by
        have h₁ : t = 0 := Subtype.ext h₀.symm
        rw [← h, h₁, κ₂z]
        exact mem_range_self _)
      obtain ⟨g₀, g₁⟩ := flip_mem t t0 (by linarith)
      set a : A := ⟨κ₁ (q, halfFlip t), κ₁A q _ g₀⟩ with ha
      refine Or.inl ⟨a, ?_, (glueInl_eq_glueInr _).2 ⟨q, halfFlip t, g₀, g₁, rfl, by
        rw [halfFlip_halfFlip (by linarith : (t : ℝ) ≤ 1 / 2)]
        exact h.symm⟩⟩
      rintro ⟨⟨q', t'⟩, ht', h'⟩
      change (t' : ℝ) < 1 / 4 at ht'
      have h₂ := congrArg (fun p : Q × unitInterval => (p.2 : ℝ)) (κ₁i h')
      dsimp only at h₂
      rw [coe_halfFlip (by linarith : (t : ℝ) ≤ 1 / 2)] at h₂
      linarith
  let G : CompactManifold.{u} (cobordismModel (k + 1)) :=
    { carrier := Glued hRs.toIsPartialMatching
      hausdorff := T2
      secondCountable := SC
      compact := CS
      charts := cs
      smooth := sm }
  set first : A → G := glueInl hRs.toIsPartialMatching with hfirst
  set second : A' → G := glueInr hRs.toIsPartialMatching with hsecond
  have fl : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ first := hl
  have sl : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ second := hr
  have fi : Injective first := glueInl_injective _
  have si : Injective second := glueInr_injective _
  have cover : ∀ z : G, (∃ a, first a = z) ∨ ∃ b, second b = z := fun z =>
    (range_glueInl_union_range_glueInr hRs.toIsPartialMatching ▸ mem_univ z :
      z ∈ range first ∪ range second)
  have matching : ∀ a b, first a = second b ↔ R a b := fun a b => glueInl_eq_glueInr _
  have hβ : ∀ b, ∃ b', c'.boundary₀ b' = c.boundary₁ b := fun b => by
    change c.boundary₁ b ∈ range c'.boundary₀.toFun
    rw [c'.boundary₀.range_eq, ← c.boundary₁.range_eq]
    exact mem_range_self _
  have hβ' : ∀ b, ∃ b', c.boundary₁ b' = c'.boundary₀ b := fun b => by
    change c'.boundary₀ b ∈ range c.boundary₁.toFun
    rw [c.boundary₁.range_eq, ← c'.boundary₀.range_eq]
    exact mem_range_self _
  choose β hβ using hβ
  choose β' hβ' using hβ'
  have βs : ContMDiff (closedModel k) (closedModel k) ∞ β := by
    refine Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding
      c'.boundary₀.isSmoothEmbedding ?_
    rw [show c'.boundary₀.toFun ∘ β = c.boundary₁.toFun from funext hβ]
    exact c.boundary₁.isSmoothEmbedding.contMDiff
  have β's : ContMDiff (closedModel k) (closedModel k) ∞ β' := by
    refine Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding
      c.boundary₁.isSmoothEmbedding ?_
    rw [show c.boundary₁.toFun ∘ β' = c'.boundary₀.toFun from funext hβ']
    exact c'.boundary₀.isSmoothEmbedding.contMDiff
  let Β : B ≃ₘ⟮closedModel k, closedModel k⟯ B' :=
    { toFun := β
      invFun := β'
      left_inv := fun b => c.boundary₁.isSmoothEmbedding.isEmbedding.injective
        ((hβ' _).trans (hβ b))
      right_inv := fun b => c'.boundary₀.isSmoothEmbedding.isEmbedding.injective
        ((hβ _).trans (hβ' b))
      contMDiff_toFun := βs
      contMDiff_invFun := β's }
  let boundary₁ : BoundaryParametrization B V'' :=
    { toFun := c'.boundary₁.toFun ∘ Β
      isSmoothEmbedding := Novikov.SmoothCobordism.isSmoothEmbedding_comp_diffeomorph Β
        c'.boundary₁.isSmoothEmbedding
      range_eq := by
        rw [← c'.boundary₁.range_eq]
        exact Β.toEquiv.surjective.range_comp _ }
  have low : ∀ v, c.lower v ∈ A := fun v ⟨q, hq⟩ =>
    Set.disjoint_left.1 c.disjoint_lower_upper (mem_range_self v) ⟨q, hq⟩
  have up : ∀ v, c'.upper v ∈ A' := fun v ⟨q, hq⟩ =>
    Set.disjoint_left.1 c'.disjoint_lower_upper ⟨q, hq⟩ (mem_range_self v)
  set lower : V → G := fun v => first ⟨c.lower v, low v⟩ with hlower
  set upper : V'' → G := fun v => second ⟨c'.upper v, up v⟩ with hupper
  have lower_emb : Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      lower := isSmoothEmbedding_comp_opens c.lower_isSmoothEmbedding A low fl fi
  have upper_emb : Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      upper := isSmoothEmbedding_comp_opens c'.upper_isSmoothEmbedding A' up sl si
  set T : ℝ := 1 - δ₁ / 2 + δ₁ / δ₂ with hT
  set τ₀ : ℝ := 1 - δ₁ / 2 with hτ₀
  set a₂ : ℝ := δ₂ / δ₁ * T with ha₂
  have key : ∀ u : ℝ, δ₂ / δ₁ * (T * u - τ₀) = 1 - a₂ * (1 - u) := fun u => by
    rw [ha₂, hT, hτ₀]
    field_simp
    ring
  have T1 : 1 ≤ T := by
    have h : δ₁ / 2 ≤ δ₁ / δ₂ := div_le_div_of_nonneg_left δ₁0.le δ₂0 (by linarith)
    rw [hT]
    linarith
  have T0 : 0 < T := lt_of_lt_of_le one_pos T1
  have a₂1 : 1 ≤ a₂ := by
    have h := key 0
    rw [mul_zero, zero_sub, sub_zero, mul_one] at h
    have h₂ : 0 ≤ δ₂ / δ₁ * τ₀ := mul_nonneg (div_nonneg δ₂0.le δ₁0.le) (by
      rw [hτ₀]
      linarith)
    linarith
  have a₂0 : 0 < a₂ := lt_of_lt_of_le one_pos a₂1
  set s₁ : unitInterval → unitInterval := fun u => projIcc 0 1 zero_le_one (T * u) with hs₁
  set s₂ : unitInterval → unitInterval := fun u =>
    unitInterval.symm (projIcc 0 1 zero_le_one (a₂ * (1 - u))) with hs₂
  have s₁v : ∀ u : unitInterval, T * u ≤ 1 → (s₁ u : ℝ) = T * u := fun u h =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨mul_nonneg T0.le u.2.1, h⟩)
  have s₂v : ∀ u : unitInterval, τ₀ ≤ T * u → (s₂ u : ℝ) = δ₂ / δ₁ * (T * u - τ₀) := fun u h => by
    have h₁ : a₂ * (1 - u) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg a₂0.le (sub_nonneg.2 u.2.2), ?_⟩
      have h₂ : 0 ≤ δ₂ / δ₁ * (T * u - τ₀) :=
        mul_nonneg (div_nonneg δ₂0.le δ₁0.le) (sub_nonneg.2 h)
      rw [key] at h₂
      linarith
    change 1 - ((projIcc (0 : ℝ) 1 zero_le_one (a₂ * (1 - u)) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem zero_le_one h₁, key]
  have smem₁ : ∀ b (u : unitInterval), T * u < 1 → c.side (b, s₁ u) ∈ A := fun b u h hm => by
    have h₁ := congrArg Subtype.val (c.eq_one_of_side_mem_upper _ hm)
    change (s₁ u : ℝ) = 1 at h₁
    rw [s₁v u h.le] at h₁
    exact h.ne h₁
  have s₂pos : ∀ u : unitInterval, τ₀ < T * u → 0 < (s₂ u : ℝ) := fun u h => by
    rw [s₂v u h.le]
    exact mul_pos (div_pos δ₂0 δ₁0) (sub_pos.2 h)
  have smem₂ : ∀ b (u : unitInterval), τ₀ < T * u → c'.side (b, s₂ u) ∈ A' := fun b u h hm => by
    have h₁ := congrArg Subtype.val (c'.eq_zero_of_side_mem_lower _ hm)
    change (s₂ u : ℝ) = 0 at h₁
    exact (s₂pos u h).ne' h₁
  have τ₁ : τ₀ < 1 - δ₁ / 4 ∧ 1 - δ₁ / 4 < 1 := by
    rw [hτ₀]
    exact ⟨by linarith, by linarith⟩
  have past : ∀ u : unitInterval, ¬T * u ≤ 1 - δ₁ / 4 → τ₀ < T * u := fun u h =>
    τ₁.1.trans (not_le.1 h)
  set side : B × unitInterval → G := fun p =>
    if h : T * p.2 ≤ 1 - δ₁ / 4 then first ⟨c.side (p.1, s₁ p.2), smem₁ _ _ (h.trans_lt τ₁.2)⟩
    else second ⟨c'.side (β p.1, s₂ p.2), smem₂ _ _ (past _ h)⟩ with hside
  have overlap : ∀ b (u : unitInterval) (h₀ : τ₀ < T * u) (h₁ : T * u < 1),
      first ⟨c.side (b, s₁ u), smem₁ b u h₁⟩ = second ⟨c'.side (β b, s₂ u), smem₂ (β b) u h₀⟩ := by
    intro b u h₀ h₁
    set r : ℝ := (1 - T * u) / δ₁ with hr
    have r0 : 0 < r := div_pos (by linarith) δ₁0
    have r2 : r < 1 / 2 := by
      rw [hr, div_lt_iff₀ δ₁0]
      rw [hτ₀] at h₀
      linarith
    set t : unitInterval := ⟨r, r0.le, by linarith⟩ with ht
    have δr : δ₁ * r = 1 - T * u := mul_div_cancel₀ _ δ₁0.ne'
    have hs : δ₁ * r ∈ Icc (0 : ℝ) 1 := by
      rw [δr]
      exact ⟨by linarith, by linarith [mul_nonneg T0.le u.2.1]⟩
    refine (matching _ _).2 ⟨c.boundary₁ b, t, r0, r2, ?_, ?_⟩
    · change c.side (b, s₁ u) = κ₁ (c.boundary₁ b, t)
      rw [κ₁side b t ⟨δ₁ * r, hs⟩ rfl]
      refine congrArg (fun s => c.side (b, s)) (Subtype.ext ?_)
      change (s₁ u : ℝ) = 1 - δ₁ * r
      rw [s₁v u h₁.le, δr, sub_sub_cancel]
    · change c'.side (β b, s₂ u) = κ₂ (c.boundary₁ b, halfFlip t)
      rw [← hβ b, κ₂s (β b) (halfFlip t) (s₂ u)]
      rw [s₂v u h₀.le, coe_halfFlip r2.le]
      change δ₂ / δ₁ * (T * u - τ₀) = δ₂ * (1 / 2 - r)
      rw [hr, hτ₀]
      field_simp
      ring
  have left : ∀ b (u : unitInterval) (h : T * u < 1),
      side (b, u) = first ⟨c.side (b, s₁ u), smem₁ b u h⟩ := by
    intro b u h
    change dite _ _ _ = _
    split_ifs with h'
    · rfl
    · exact (overlap b u (past u h') h).symm
  have right : ∀ b (u : unitInterval) (h : τ₀ < T * u),
      side (b, u) = second ⟨c'.side (β b, s₂ u), smem₂ (β b) u h⟩ := by
    intro b u h
    change dite _ _ _ = _
    split_ifs with h'
    · exact overlap b u h (h'.trans_lt τ₁.2)
    · rfl
  have side_imm : Manifold.IsImmersion ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞
      side := by
    have h₁ := c.side_isSmoothEmbedding.isImmersion
    have h₂ := c'.side_isSmoothEmbedding.isImmersion
    refine Manifold.IsImmersionOfComplement.isImmersion (F := h₁.complement) fun p => ?_
    obtain ⟨b, u⟩ := p
    have μ₁ : ∀ u : unitInterval, T * u < 1 → IsLocalDiffeomorphAt ((closedModel k).prod (𝓡∂ 1))
        ((closedModel k).prod (𝓡∂ 1)) ∞ (Prod.map (id : B → B) s₁) (b, u) := fun u hu =>
      Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
        (show IsLocalDiffeomorphAt (closedModel k) (closedModel k) ∞ (id : B → B) b from
          (Diffeomorph.refl (closedModel k) B ∞).isLocalDiffeomorph b)
        (isLocalDiffeomorphAt_scaleInterval T1 u hu)
    have μ₂ : ∀ u : unitInterval, τ₀ < T * u → IsLocalDiffeomorphAt ((closedModel k).prod (𝓡∂ 1))
        ((closedModel k).prod (𝓡∂ 1)) ∞ (Prod.map β s₂) (b, u) := fun u hu => by
      have h₃ : a₂ * (unitInterval.symm u : ℝ) < 1 := by
        rw [unitInterval.coe_symm_eq]
        have h₄ : 0 < δ₂ / δ₁ * (T * u - τ₀) := mul_pos (div_pos δ₂0 δ₁0) (sub_pos.2 hu)
        rw [key] at h₄
        linarith
      have h₄ := isLocalDiffeomorphAt_scaleInterval a₂1 (unitInterval.symm u) h₃
      have h₅ : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ s₂ u := by
        have r₁ : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm u :=
          Novikov.SmoothCobordism.RelativeCobordism.reverseInterval.isLocalDiffeomorph u
        have r₂ := IsLocalDiffeomorphAt.comp (hf := r₁) (hg := h₄)
        exact IsLocalDiffeomorphAt.comp (hf := r₂)
          (hg := Novikov.SmoothCobordism.RelativeCobordism.reverseInterval.isLocalDiffeomorph _)
      exact Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
        (show IsLocalDiffeomorphAt (closedModel k) (closedModel k) ∞ β b from
          Β.isLocalDiffeomorph b) h₅
    by_cases hu : T * u < 1
    · have hS := isImmersionAtOfComplement_comp_isLocalDiffeomorphAt
        (h₁.isImmersionOfComplement_complement (Prod.map id s₁ (b, u))) (μ₁ u hu)
      set y₀ : G := first ⟨c.side (b, s₁ u), smem₁ b u hu⟩ with hy₀
      set Φ : c.total → G := fun y => if h : y ∈ A then first ⟨y, h⟩ else y₀ with hΦ
      have hΦv : ∀ y (h : y ∈ A), Φ y = first ⟨y, h⟩ := fun y h => dite_eq_left h
      have h₃ := isImmersionAtOfComplement_isLocalDiffeomorphAt_comp hS
        (isLocalDiffeomorphAt_extend A fl hΦv _ (smem₁ b u hu))
      refine h₃.congr_of_eventuallyEq ?_
      have ho : ∀ᶠ p : B × unitInterval in 𝓝 (b, u), T * p.2 < 1 :=
        (isOpen_lt (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
          continuous_const).mem_nhds hu
      filter_upwards [ho] with p hp
      rw [left p.1 p.2 hp]
      exact hΦv _ (smem₁ p.1 p.2 hp)
    · have hu' : τ₀ < T * u := (τ₁.1.trans τ₁.2).trans_le (not_lt.1 hu)
      have e : h₂.complement ≃L[ℝ] h₁.complement := by
        have a := (h₁.isImmersionOfComplement_complement (b, s₁ 0)).equiv
        have a' := (h₂.isImmersionOfComplement_complement (β b, s₁ 0)).equiv
        have f : FiniteDimensional ℝ h₁.complement :=
          FiniteDimensional.of_injective (a.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ _ _))
            (a.injective.comp LinearMap.inr_injective)
        have f' : FiniteDimensional ℝ h₂.complement :=
          FiniteDimensional.of_injective (a'.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ _ _))
            (a'.injective.comp LinearMap.inr_injective)
        refine ContinuousLinearEquiv.ofFinrankEq ?_
        have d := a.toLinearEquiv.finrank_eq
        have d' := a'.toLinearEquiv.finrank_eq
        rw [finrank_prod] at d d'
        omega
      have hS := isImmersionAtOfComplement_comp_isLocalDiffeomorphAt
        ((h₂.isImmersionOfComplement_complement (Prod.map β s₂ (b, u))).trans_F e) (μ₂ u hu')
      set y₀ : G := second ⟨c'.side (β b, s₂ u), smem₂ (β b) u hu'⟩ with hy₀
      set Φ : c'.total → G := fun y => if h : y ∈ A' then second ⟨y, h⟩ else y₀ with hΦ
      have hΦv : ∀ y (h : y ∈ A'), Φ y = second ⟨y, h⟩ := fun y h => dite_eq_left h
      have h₃ := isImmersionAtOfComplement_isLocalDiffeomorphAt_comp hS
        (isLocalDiffeomorphAt_extend A' sl hΦv _ (smem₂ (β b) u hu'))
      refine h₃.congr_of_eventuallyEq ?_
      have ho : ∀ᶠ p : B × unitInterval in 𝓝 (b, u), τ₀ < T * p.2 :=
        (isOpen_lt continuous_const
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).mem_nhds hu'
      filter_upwards [ho] with p hp
      rw [right p.1 p.2 hp]
      exact hΦv _ (smem₂ (β p.1) p.2 hp)
  have cross : ∀ (b b' : B) (u u' : unitInterval), T * u ≤ τ₀ → 1 ≤ T * u' →
      side (b, u) ≠ side (b', u') := by
    intro b b' u u' hu hu' h
    have h₁ : T * u < 1 := hu.trans_lt (τ₁.1.trans τ₁.2)
    have h₂ : τ₀ < T * u' := (τ₁.1.trans τ₁.2).trans_le hu'
    rw [left b u h₁, right b' u' h₂, matching] at h
    obtain ⟨q, t, t0, t2, ha, -⟩ := h
    change c.side (b, s₁ u) = κ₁ (q, t) at ha
    have hbd : κ₁ (q, t) ∈ (cobordismModel (k + 1)).boundary c.total := by
      rw [← ha, c.boundary_total]
      exact Or.inl (Or.inr (mem_range_self _))
    have hq := fst_mem_boundary (κ₁loc (q, t) (by change (t : ℝ) < 1; linarith)) t0
      (by linarith) hbd
    obtain ⟨b₀, hb₀⟩ : q ∈ range c.boundary₁.toFun := by
      rw [c.boundary₁.range_eq]
      exact hq
    have hs : δ₁ * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg δ₁0.le t.2.1, (mul_le_of_le_one_right δ₁0.le t.2.2).trans (by linarith)⟩
    change c.boundary₁ b₀ = q at hb₀
    rw [← hb₀, κ₁side b₀ t ⟨δ₁ * t, hs⟩ rfl] at ha
    have h₃ := congrArg (fun p : B × unitInterval => (p.2 : ℝ))
      (c.side_isSmoothEmbedding.isEmbedding.injective ha)
    change (s₁ u : ℝ) = 1 - δ₁ * t at h₃
    rw [s₁v u h₁.le] at h₃
    have h₄ : δ₁ * (t : ℝ) < δ₁ * (1 / 2) := mul_lt_mul_of_pos_left t2 δ₁0
    rw [hτ₀] at hu
    linarith
  have cases₃ : ∀ u u' : unitInterval, (T * u < 1 ∧ T * u' < 1) ∨ (τ₀ < T * u ∧ τ₀ < T * u') ∨
      (T * u ≤ τ₀ ∧ 1 ≤ T * u') ∨ (T * u' ≤ τ₀ ∧ 1 ≤ T * u) := fun u u' => by
    have h01 : τ₀ < 1 := τ₁.1.trans τ₁.2
    rcases lt_or_ge (T * u) 1 with h | h <;> rcases lt_or_ge (T * u') 1 with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · rcases le_or_gt (T * u) τ₀ with k₁ | k₁
      · exact Or.inr (Or.inr (Or.inl ⟨k₁, h'⟩))
      · exact Or.inr (Or.inl ⟨k₁, h01.trans_le h'⟩)
    · rcases le_or_gt (T * u') τ₀ with k₁ | k₁
      · exact Or.inr (Or.inr (Or.inr ⟨k₁, h⟩))
      · exact Or.inr (Or.inl ⟨h01.trans_le h, k₁⟩)
    · exact Or.inr (Or.inl ⟨h01.trans_le h, h01.trans_le h'⟩)
  have side_inj : Injective side := by
    rintro ⟨b, u⟩ ⟨b', u'⟩ h
    rcases cases₃ u u' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [left b u h₁, left b' u' h₂] at h
      have h₃ := c.side_isSmoothEmbedding.isEmbedding.injective (congrArg Subtype.val (fi h))
      obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₃
      dsimp only at h₄ h₅
      have h₆ := congrArg Subtype.val h₅
      rw [s₁v u h₁.le, s₁v u' h₂.le] at h₆
      exact Prod.ext h₄ (Subtype.ext (mul_left_cancel₀ T0.ne' h₆))
    · rw [right b u h₁, right b' u' h₂] at h
      have h₃ := c'.side_isSmoothEmbedding.isEmbedding.injective (congrArg Subtype.val (si h))
      obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₃
      dsimp only at h₄ h₅
      have h₆ := congrArg Subtype.val h₅
      rw [s₂v u h₁.le, s₂v u' h₂.le] at h₆
      have h₇ := mul_left_cancel₀ (div_pos δ₂0 δ₁0).ne' h₆
      exact Prod.ext (Β.injective h₄)
        (Subtype.ext (mul_left_cancel₀ T0.ne' (sub_left_injective h₇)))
    · exact absurd h (cross b b' u u' h₁ h₂)
    · exact absurd h.symm (cross b' b u' u h₁ h₂)
  have side_cont : Continuous side := continuous_iff_continuousAt.2 fun p =>
    (side_imm.isImmersionOfComplement_complement p).continuousAt
  have side_emb : Manifold.IsSmoothEmbedding ((closedModel k).prod (𝓡∂ 1))
      (cobordismModel (k + 1)) ∞ side :=
    ⟨side_imm, (side_cont.isClosedEmbedding side_inj).isEmbedding⟩
  have s₁0 : s₁ 0 = 0 := by
    change projIcc (0 : ℝ) 1 zero_le_one (T * ((0 : unitInterval) : ℝ)) = 0
    rw [Set.Icc.coe_zero, mul_zero, projIcc_left]
    rfl
  have s₂1 : s₂ 1 = 1 := by
    change unitInterval.symm (projIcc (0 : ℝ) 1 zero_le_one (a₂ * (1 - ((1 : unitInterval) : ℝ)))) = 1
    rw [Set.Icc.coe_one, sub_self, mul_zero, projIcc_left]
    exact unitInterval.symm_zero
  have at0 : T * ((0 : unitInterval) : ℝ) < 1 := by
    rw [Set.Icc.coe_zero, mul_zero]
    exact one_pos
  have at1 : τ₀ < T * ((1 : unitInterval) : ℝ) := by
    rw [Set.Icc.coe_one, mul_one]
    exact (τ₁.1.trans τ₁.2).trans_le T1
  have side0 : ∀ b, side (b, 0) = first ⟨c.side (b, 0), s₁0 ▸ smem₁ b 0 at0⟩ := fun b => by
    rw [left b 0 at0]
    exact congrArg first (Subtype.ext (congrArg (fun s => c.side (b, s)) s₁0))
  have side1 : ∀ b, side (b, 1) = second ⟨c'.side (β b, 1), s₂1 ▸ smem₂ (β b) 1 at1⟩ := fun b => by
    rw [right b 1 at1]
    exact congrArg second (Subtype.ext (congrArg (fun s => c'.side (β b, s)) s₂1))
  have bd₁ : ∀ a : A, first a ∈ (cobordismModel (k + 1)).boundary G ↔
      (a : c.total) ∈ (cobordismModel (k + 1)).boundary c.total := fun a =>
    (mem_boundary_iff_of_isLocalDiffeomorphAt (fl a)).trans
      (mem_boundary_iff_of_isLocalDiffeomorphAt
        (Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_val A a)).symm
  have bd₂ : ∀ a : A', second a ∈ (cobordismModel (k + 1)).boundary G ↔
      (a : c'.total) ∈ (cobordismModel (k + 1)).boundary c'.total := fun a =>
    (mem_boundary_iff_of_isLocalDiffeomorphAt (sl a)).trans
      (mem_boundary_iff_of_isLocalDiffeomorphAt
        (Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_val A' a)).symm
  have side_cases : ∀ (b : B) (u : unitInterval), (∃ h : T * (u : ℝ) < 1, side (b, u) =
      first ⟨c.side (b, s₁ u), smem₁ b u h⟩) ∨ ∃ h : τ₀ < T * (u : ℝ),
      side (b, u) = second ⟨c'.side (β b, s₂ u), smem₂ (β b) u h⟩ := fun b u => by
    rcases lt_or_ge (T * (u : ℝ)) 1 with h | h
    · exact Or.inl ⟨h, left b u h⟩
    · have h' := (τ₁.1.trans τ₁.2).trans_le h
      exact Or.inr ⟨h', right b u h'⟩
  have total : (cobordismModel (k + 1)).boundary G = range lower ∪ range side ∪ range upper := by
    ext y
    constructor
    · intro hy
      rcases cover y with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have h := (bd₁ a).1 hy
        rw [c.boundary_total] at h
        rcases h with (⟨v, hv⟩ | ⟨⟨b, s⟩, hs⟩) | hu
        · exact Or.inl (Or.inl ⟨v, congrArg first (Subtype.ext hv)⟩)
        · have s1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h₁ => a.2 (by
            have h₂ : s = 1 := Subtype.ext h₁
            rw [← hs, h₂, c.side_one]
            exact mem_range_self _)
          set u : unitInterval := ⟨s / T, div_nonneg s.2.1 T0.le,
            (div_le_one T0).2 (s.2.2.trans T1)⟩ with hu
          have Tu : T * (u : ℝ) = s := mul_div_cancel₀ _ T0.ne'
          have h₁ : T * (u : ℝ) < 1 := Tu ▸ s1
          have e : s₁ u = s := Subtype.ext ((s₁v u h₁.le).trans Tu)
          refine Or.inl (Or.inr ⟨(b, u), ?_⟩)
          rw [left b u h₁]
          refine congrArg first (Subtype.ext ?_)
          change c.side (b, s₁ u) = a
          rw [e, hs]
        · exact absurd hu a.2
      · have h := (bd₂ a).1 hy
        rw [c'.boundary_total] at h
        rcases h with (hl' | ⟨⟨b, s⟩, hs⟩) | ⟨v, hv⟩
        · exact absurd hl' a.2
        · have s0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h₁ => a.2 (by
            have h₂ : s = 0 := Subtype.ext h₁.symm
            rw [← hs, h₂, c'.side_zero]
            exact mem_range_self _)
          have hu : 1 - (1 - (s : ℝ)) / a₂ ∈ Icc (0 : ℝ) 1 := by
            have h₁ : (1 - (s : ℝ)) / a₂ ≤ 1 :=
              (div_le_one a₂0).2 (le_trans (by linarith) a₂1)
            have h₂ : 0 ≤ (1 - (s : ℝ)) / a₂ := div_nonneg (by linarith [s.2.2]) a₂0.le
            exact ⟨by linarith, by linarith⟩
          set u : unitInterval := ⟨_, hu⟩ with hu'
          have au : a₂ * (1 - (u : ℝ)) = 1 - s := by
            change a₂ * (1 - (1 - (1 - (s : ℝ)) / a₂)) = 1 - s
            rw [sub_sub_cancel, mul_div_cancel₀ _ a₂0.ne']
          have Tu : δ₂ / δ₁ * (T * u - τ₀) = s := by
            rw [key, au, sub_sub_cancel]
          have h₁ : τ₀ < T * (u : ℝ) :=
            sub_pos.1 (pos_of_mul_pos_right (Tu ▸ s0) (div_pos δ₂0 δ₁0).le)
          have e : s₂ u = s := Subtype.ext ((s₂v u h₁.le).trans Tu)
          refine Or.inl (Or.inr ⟨(β' b, u), ?_⟩)
          rw [right (β' b) u h₁]
          refine congrArg second (Subtype.ext ?_)
          change c'.side (β (β' b), s₂ u) = a
          have hb : β (β' b) = b := Β.apply_symm_apply b
          rw [e, hb, hs]
        · exact Or.inr ⟨v, congrArg second (Subtype.ext hv)⟩
    · rintro ((⟨v, rfl⟩ | ⟨⟨b, u⟩, rfl⟩) | ⟨v, rfl⟩)
      · refine (bd₁ _).2 ?_
        rw [c.boundary_total]
        exact Or.inl (Or.inl (mem_range_self _))
      · rcases side_cases b u with ⟨h, e⟩ | ⟨h, e⟩
        · rw [e]
          refine (bd₁ _).2 ?_
          rw [c.boundary_total]
          exact Or.inl (Or.inr (mem_range_self _))
        · rw [e]
          refine (bd₂ _).2 ?_
          rw [c'.boundary_total]
          exact Or.inl (Or.inr (mem_range_self _))
      · refine (bd₂ _).2 ?_
        rw [c'.boundary_total]
        exact Or.inr (mem_range_self _)
  have corner : ∀ {Y : Type u} [TopologicalSpace Y]
      [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) Y]
      [IsManifold (cobordismModel (k + 1)) ∞ Y] (O : Opens Y) (ι : O → G),
      IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ ι →
      ∀ a : O, IsCorner (n := k + 1) (a : Y) → IsCorner (n := k + 1) (ι a) := by
    intro Y _ _ _ O ι hι a ha
    have hv := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_val (J := cobordismModel (k + 1)) O a
    have h₁ := isCorner_of_isLocalDiffeomorphAt hv.localInverse_isLocalDiffeomorphAt ha
    rw [hv.localInverse_left_inv hv.localInverse_mem_target] at h₁
    exact isCorner_of_isLocalDiffeomorphAt (hι a) h₁
  let d : RelativeCobordism V V'' B :=
    { boundary₀ := c.boundary₀
      boundary₁ := boundary₁
      total := G
      lower := lower
      upper := upper
      side := side
      lower_isSmoothEmbedding := lower_emb
      upper_isSmoothEmbedding := upper_emb
      side_isSmoothEmbedding := side_emb
      disjoint_lower_upper := by
        refine disjoint_range_iff.2 fun x y h => ?_
        obtain ⟨q, t, -, -, ha, -⟩ := (matching _ _).1 h
        change c.lower x = κ₁ (q, t) at ha
        exact κ₁low (q, t) (ha ▸ mem_range_self x)
      side_zero := fun b => (side0 b).trans (congrArg first (Subtype.ext (c.side_zero b)))
      side_one := fun b => (side1 b).trans (congrArg second (Subtype.ext (c'.side_one (β b))))
      eq_zero_of_side_mem_lower := by
        rintro ⟨b, u⟩ ⟨v, hv⟩
        change lower v = side (b, u) at hv
        rcases lt_or_ge (T * (u : ℝ)) 1 with h | h
        · rw [left b u h] at hv
          have h₂ := c.eq_zero_of_side_mem_lower (b, s₁ u) ⟨v, congrArg Subtype.val (fi hv)⟩
          have h₃ := congrArg Subtype.val h₂
          change (s₁ u : ℝ) = 0 at h₃
          rw [s₁v u h.le] at h₃
          exact Subtype.ext ((mul_eq_zero.1 h₃).resolve_left T0.ne')
        · rw [right b u ((τ₁.1.trans τ₁.2).trans_le h)] at hv
          obtain ⟨q, t, -, -, ha, -⟩ := (matching _ _).1 hv
          change c.lower v = κ₁ (q, t) at ha
          exact absurd (ha ▸ mem_range_self v) (κ₁low (q, t))
      eq_one_of_side_mem_upper := by
        rintro ⟨b, u⟩ ⟨v, hv⟩
        change upper v = side (b, u) at hv
        rcases lt_or_ge τ₀ (T * (u : ℝ)) with h | h
        · rw [right b u h] at hv
          have h₂ := c'.eq_one_of_side_mem_upper (β b, s₂ u) ⟨v, congrArg Subtype.val (si hv)⟩
          have h₃ := congrArg Subtype.val h₂
          change (s₂ u : ℝ) = 1 at h₃
          rw [s₂v u h.le, key] at h₃
          have h₄ : a₂ * (1 - (u : ℝ)) = 0 := by linarith
          have h₅ := (mul_eq_zero.1 h₄).resolve_left a₂0.ne'
          exact Subtype.ext (show (u : ℝ) = 1 by linarith)
        · rw [left b u (h.trans_lt (τ₁.1.trans τ₁.2))] at hv
          obtain ⟨q, t, -, -, -, hb⟩ := (matching _ _).1 hv.symm
          change c'.upper v = κ₂ (q, halfFlip t) at hb
          exact absurd (hb ▸ mem_range_self v) (κ₂u (q, halfFlip t))
      boundary_total := total
      isCorner_side_zero := fun b => by
        rw [side0 b]
        exact corner A first fl _ (c.isCorner_side_zero b)
      isCorner_side_one := fun b => by
        rw [side1 b]
        exact corner A' second sl _ (c'.isCorner_side_one (β b)) }
  refine ⟨{
    κ₁ := κ₁
    κ₂ := κ₂
    continuous₁ := κ₁c
    continuous₂ := κ₂c
    injective₁ := κ₁i
    injective₂ := κ₂i
    zero₁ := κ₁z'
    zero₂ := κ₂z
    local₁ := κ₁loc
    local₂ := κ₂l
    side₁ := fun b t => ?_
    side₂ := fun b t => ?_
    notMem₁ := κ₁low
    notMem₂ := κ₂u
    d := d
    first := first
    second := second
    first_local := fl
    second_local := sl
    first_injective := fi
    second_injective := si
    cover := cover
    matching := matching
    boundary₀_eq := fun _ => rfl
    lower_eq := fun v => ⟨low v, rfl⟩
    upper_eq := fun v => ⟨up v, rfl⟩
    side_eq := fun b u => ?_ }⟩
  · have hs : δ₁ * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg δ₁0.le t.2.1, (mul_le_of_le_one_right δ₁0.le t.2.2).trans (by linarith)⟩
    exact ⟨_, κ₁side b t ⟨_, hs⟩ rfl⟩
  · have hs : δ₂ * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg δ₂0.le t.2.1, (mul_le_of_le_one_right δ₂0.le t.2.2).trans (by linarith)⟩
    exact ⟨_, κ₂s b t ⟨_, hs⟩ rfl⟩
  · rcases side_cases b u with ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inl ⟨s₁ u, smem₁ b u h, e⟩
    · exact Or.inr ⟨β b, s₂ u, hβ b, smem₂ (β b) u h, e⟩

end Novikov.WallSurgery.Realization
