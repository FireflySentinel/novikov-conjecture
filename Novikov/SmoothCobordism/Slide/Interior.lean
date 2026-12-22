module

public import Novikov.SmoothCobordism.Slide.IsotopyDiffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def ManifoldInterior : Type _ := I.interior M

namespace ManifoldInterior

instance : TopologicalSpace (ManifoldInterior I M) :=
  inferInstanceAs (TopologicalSpace (I.interior M))

instance [T2Space M] : T2Space (ManifoldInterior I M) := inferInstanceAs (T2Space (I.interior M))

instance [SecondCountableTopology M] : SecondCountableTopology (ManifoldInterior I M) :=
  inferInstanceAs (SecondCountableTopology (I.interior M))

variable {I M}

def val (y : ManifoldInterior I M) : M := Subtype.val (p := fun x => x ∈ I.interior M) y

def mk (x : M) (h : x ∈ I.interior M) : ManifoldInterior I M := ⟨x, h⟩

omit [IsManifold I ∞ M] in
theorem val_mem (y : ManifoldInterior I M) : y.val ∈ I.interior M :=
  Subtype.prop (p := fun x => x ∈ I.interior M) y

theorem isOpenEmbedding_val : IsOpenEmbedding (val : ManifoldInterior I M → M) :=
  (ModelWithCorners.isOpen_interior (I := I) (M := M) (n := ∞)
    (by simp)).isOpenEmbedding_subtypeVal

theorem continuous_val : Continuous (val : ManifoldInterior I M → M) :=
  isOpenEmbedding_val.continuous

theorem val_injective : Injective (val : ManifoldInterior I M → M) :=
  isOpenEmbedding_val.injective

omit [IsManifold I ∞ M] in
theorem range_val : range (val : ManifoldInterior I M → M) = I.interior M :=
  Subtype.range_coe

variable (I) in
def modelChart : OpenPartialHomeomorph H E where
  toFun := I
  invFun := I.symm
  source := I ⁻¹' interior (range I)
  target := interior (range I)
  map_source' _ h := h
  map_target' v h := by
    rw [mem_preimage, I.right_inv (interior_subset h)]
    exact h
  left_inv' x _ := I.left_inv x
  right_inv' _ h := I.right_inv (interior_subset h)
  open_source := isOpen_interior.preimage I.continuous
  open_target := isOpen_interior
  continuousOn_toFun := I.continuous.continuousOn
  continuousOn_invFun := I.continuous_symm.continuousOn

def chart (y : ManifoldInterior I M) : OpenPartialHomeomorph (ManifoldInterior I M) E :=
  haveI : Nonempty (ManifoldInterior I M) := ⟨y⟩
  (isOpenEmbedding_val.toOpenPartialHomeomorph val).trans
    ((chartAt H y.val).trans (modelChart I))

instance : ChartedSpace E (ManifoldInterior I M) where
  atlas := range (chart (I := I) (M := M))
  chartAt := chart
  mem_chart_source y := ⟨mem_univ _, mem_chart_source H y.val, val_mem y⟩
  chart_mem_atlas y := mem_range_self y

theorem val_chart_symm (y : ManifoldInterior I M) {v : E} (hv : v ∈ (chart y).target) :
    ((chart y).symm v).val = (extChartAt I y.val).symm v := by
  have : Nonempty (ManifoldInterior I M) := ⟨y⟩
  have h : (chartAt H y.val).symm (I.symm v) ∈ range (val : ManifoldInterior I M → M) := by
    have := hv.2
    change (chartAt H y.val).symm (I.symm v) ∈
      (isOpenEmbedding_val.toOpenPartialHomeomorph val).target at this
    simpa using this
  change ((isOpenEmbedding_val.toOpenPartialHomeomorph val).symm
    ((chartAt H y.val).symm (I.symm v))).val = _
  exact (isOpenEmbedding_val.toOpenPartialHomeomorph val).right_inv (by simpa using h)

instance : IsManifold 𝓘(ℝ, E) ∞ (ManifoldInterior I M) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ _ fun e e' he he' => ?_
  obtain ⟨y, rfl⟩ := he
  obtain ⟨y', rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    preimage_id_eq, id_eq, range_id, inter_univ]
  have h := contDiffOn_ext_coord_change (I := I) (n := ∞) y'.val y.val
  have hsub : ((chart y).symm.trans (chart y')).source ⊆
      ((extChartAt I y.val).symm.trans (extChartAt I y'.val)).source := by
    intro v hv
    have h₁ : v ∈ (chart y).target := hv.1
    have h₂ : (chart y).symm v ∈ (chart y').source := hv.2
    refine ⟨?_, ?_⟩
    · change v ∈ (extChartAt I y.val).target
      rw [extChartAt_target]
      exact ⟨h₁.1.2, interior_subset h₁.1.1⟩
    · change (extChartAt I y.val).symm v ∈ (extChartAt I y'.val).source
      rw [← val_chart_symm y h₁, extChartAt_source]
      exact h₂.2.1
  refine (h.mono hsub).congr fun v hv => ?_
  change I (chartAt H y'.val ((chart y).symm v).val) = _
  rw [val_chart_symm y hv.1]
  rfl

theorem chartAt_apply (y z : ManifoldInterior I M) :
    chartAt E y z = extChartAt I y.val z.val := rfl

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {K : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem continuousAt_iff_val {F : N → ManifoldInterior I M} {x : N} :
    ContinuousAt F x ↔ ContinuousAt (val ∘ F) x :=
  isOpenEmbedding_val.isInducing.continuousAt_iff

theorem contMDiffAt_iff_val {F : N → ManifoldInterior I M} {x : N} {n : ℕ∞ω} :
    ContMDiffAt K 𝓘(ℝ, E) n F x ↔ ContMDiffAt K I n (val ∘ F) x := by
  rw [contMDiffAt_iff, contMDiffAt_iff, continuousAt_iff_val]
  rfl

theorem contMDiff_val : ContMDiff 𝓘(ℝ, E) I ∞ (val : ManifoldInterior I M → M) := fun _ =>
  (contMDiffAt_iff_val (F := id)).mp contMDiffAt_id

theorem mfderiv_eq_val (F : N → ManifoldInterior I M) (x : N) :
    (show E' →L[ℝ] E from mfderiv K 𝓘(ℝ, E) F x) =
      (show E' →L[ℝ] E from mfderiv K I (val ∘ F) x) := by
  have h : MDifferentiableAt K 𝓘(ℝ, E) F x ↔ MDifferentiableAt K I (val ∘ F) x := by
    rw [mdifferentiableAt_iff, mdifferentiableAt_iff, continuousAt_iff_val]
    rfl
  by_cases hF : MDifferentiableAt K 𝓘(ℝ, E) F x
  · rw [hF.mfderiv, (h.mp hF).mfderiv]
    rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt hF,
      mfderiv_zero_of_not_mdifferentiableAt fun hc => hF (h.mpr hc)]
    rfl

theorem mfderiv_val (y : ManifoldInterior I M) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I (val : ManifoldInterior I M → M) y) =
      ContinuousLinearMap.id ℝ E := by
  have h := mfderiv_eq_val (K := 𝓘(ℝ, E)) (I := I) (M := M) id y
  rw [mfderiv_id] at h
  exact h.symm

theorem contMDiffOn_symm_val [Nonempty (ManifoldInterior I M)] :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (isOpenEmbedding_val.toOpenPartialHomeomorph
      (val : ManifoldInterior I M → M)).symm (I.interior M) := by
  intro x hx
  have hopen : IsOpen (I.interior M) := ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  refine (contMDiffAt_iff_val.mpr ?_).contMDiffWithinAt
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hx] with z hz
  exact (isOpenEmbedding_val.toOpenPartialHomeomorph val).right_inv
    (show z ∈ (isOpenEmbedding_val.toOpenPartialHomeomorph val).target by
      simpa [range_val] using hz)

theorem isLocalDiffeomorphAt_val (y : ManifoldInterior I M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (val : ManifoldInterior I M → M) y := by
  have : Nonempty (ManifoldInterior I M) := ⟨y⟩
  set e := isOpenEmbedding_val.toOpenPartialHomeomorph (val : ManifoldInterior I M → M) with he
  refine PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiff_val.contMDiffOn
      contMDiffOn_invFun := contMDiffOn_symm_val.mono fun z hz => by
        rw [← range_val]
        simpa [he] using hz } (mem_univ y)

theorem isSmoothEmbedding_mk [IsManifold K ∞ N] {f : N → M}
    (hf : Manifold.IsSmoothEmbedding K I ∞ f) (h : ∀ x, f x ∈ I.interior M) :
    Manifold.IsSmoothEmbedding K 𝓘(ℝ, E) ∞ fun x => mk (f x) (h x) := by
  have hcont : Continuous fun x => mk (I := I) (f x) (h x) :=
    hf.isEmbedding.continuous.subtype_mk h
  refine ⟨?_, Topology.IsEmbedding.of_comp hcont continuous_val hf.isEmbedding⟩
  have hF : Manifold.IsImmersionOfComplement hf.isImmersion.complement K 𝓘(ℝ, E) ∞
      fun x => mk (I := I) (f x) (h x) := by
    intro x
    have hx := hf.isImmersion.isImmersionOfComplement_complement x
    have : Nonempty (ManifoldInterior I M) := ⟨mk (f x) (h x)⟩
    set e := isOpenEmbedding_val.toOpenPartialHomeomorph (val : ManifoldInterior I M → M) with he
    set d : OpenPartialHomeomorph (ManifoldInterior I M) E :=
      e.trans (hx.codChart.trans (modelChart I)) with hd
    have hsource : mk (f x) (h x) ∈ d.source := by
      refine ⟨mem_univ _, hx.mem_codChart_source, ?_⟩
      change I (hx.codChart (f x)) ∈ interior (range I)
      let ψ : PartialDiffeomorph I I M H ∞ :=
        { toPartialEquiv := hx.codChart.toPartialEquiv
          open_source := hx.codChart.open_source
          open_target := hx.codChart.open_target
          contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas
          contMDiffOn_invFun :=
            contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas }
      have h₁ := ((ψ.isLocalDiffeomorphAt I I ∞ hx.mem_codChart_source).isInteriorPoint_iff
        (by simp)).mp (h x)
      exact h₁
    have hmax : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (ManifoldInterior I M) := by
      refine DiffStructure.mem_maximalAtlas_of_contMDiffOn ?_ ?_
      · have h₁ : ContMDiffOn I 𝓘(ℝ, E) ∞ (I ∘ hx.codChart) hx.codChart.source :=
          I.contMDiff.comp_contMDiffOn
            (contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas)
        exact h₁.comp contMDiff_val.contMDiffOn fun z hz => hz.2.1
      · intro v hv
        refine (contMDiffAt_iff_val.mpr ?_).contMDiffWithinAt
        have hv₁ : v ∈ interior (range I) := hv.1.1
        have hv₂ : I.symm v ∈ hx.codChart.target := hv.1.2
        have h₁ : ContMDiffAt 𝓘(ℝ, E) I ∞ (hx.codChart.symm ∘ I.symm) v := by
          have h₂ : ContMDiffAt 𝓘(ℝ, E) I ∞ I.symm v :=
            (I.contMDiffOn_symm v (interior_subset hv₁)).contMDiffAt
              (mem_of_superset (isOpen_interior.mem_nhds hv₁) interior_subset)
          exact ((contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).contMDiffAt
            (hx.codChart.open_target.mem_nhds hv₂)).comp v h₂
        refine h₁.congr_of_eventuallyEq ?_
        filter_upwards [d.open_target.mem_nhds hv] with w hw
        change (e.symm (hx.codChart.symm (I.symm w))).val = hx.codChart.symm (I.symm w)
        exact e.right_inv (show hx.codChart.symm (I.symm w) ∈ e.target from hw.2)
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hcont.continuousAt hx.equiv
      hx.domChart d hx.mem_domChart_source hsource hx.domChart_mem_maximalAtlas hmax ?_
    intro v hv
    have h₁ := hx.writtenInCharts hv
    exact h₁
  exact hF.isImmersion

theorem contMDiffAt_of_comp_val {E'' H'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''} {P Q : Type*}
    [TopologicalSpace P] [ChartedSpace H'' P] [TopologicalSpace Q] [ChartedSpace H' Q]
    {g : Q × M → P} {q : Q} {y : ManifoldInterior I M} {n : ℕ∞ω} (hn : n ≤ ∞)
    (hg : ContMDiffAt (K.prod 𝓘(ℝ, E)) J n (g ∘ Prod.map id val) (q, y)) :
    ContMDiffAt (K.prod I) J n g (q, y.val) := by
  have hloc := isLocalDiffeomorphAt_val y
  have hinv : ContMDiffAt I 𝓘(ℝ, E) n hloc.localInverse y.val :=
    ((hloc.contMDiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source))).of_le hn
  have hy : hloc.localInverse y.val = y :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hpair : ContMDiffAt (K.prod I) (K.prod 𝓘(ℝ, E)) n
      (Prod.map id hloc.localInverse : Q × M → Q × ManifoldInterior I M) (q, y.val) :=
    contMDiffAt_id.prodMap hinv
  have hg' : ContMDiffAt (K.prod 𝓘(ℝ, E)) J n (g ∘ Prod.map id val)
      (Prod.map id hloc.localInverse (q, y.val)) := by
    change ContMDiffAt (K.prod 𝓘(ℝ, E)) J n (g ∘ Prod.map id val) (q, hloc.localInverse y.val)
    rw [hy]
    exact hg
  refine (hg'.comp (q, y.val) hpair).congr_of_eventuallyEq ?_
  have h : ∀ᶠ p : Q × M in 𝓝 (q, y.val), val (hloc.localInverse p.2) = p.2 :=
    (continuous_snd.tendsto (q, y.val)).eventually
      (show ∀ᶠ z in 𝓝 y.val, val (hloc.localInverse z) = z from
        hloc.localInverse_eventuallyEq_right)
  filter_upwards [h] with p hp
  change g p = g (p.1, val (hloc.localInverse p.2))
  rw [hp]

end ManifoldInterior

open ManifoldInterior

variable {I M}

theorem exists_isotopy_extend [T2Space M]
    (F : Isotopy (ManifoldInterior I M) (ManifoldInterior I M))
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, E) (ManifoldInterior I M))
      (DiffStructure.ofChartedSpace 𝓘(ℝ, E) (ManifoldInterior I M)))
    (h0 : F.slice 0 = Homeomorph.refl (ManifoldInterior I M)) (hc : IsCompact F.support) :
    ∃ G : Isotopy M M,
      G.IsSmooth (DiffStructure.ofChartedSpace I M) (DiffStructure.ofChartedSpace I M) ∧
      G.slice 0 = Homeomorph.refl M ∧ G.support ⊆ I.interior M ∧
      ∀ t y, G.slice t y.val = (F.slice t y).val := by
  classical
  set K : Set M := val '' F.support with hK
  have hKc : IsCompact K := hc.image continuous_val
  have hKint : K ⊆ I.interior M := by
    rintro _ ⟨y, -, rfl⟩
    exact val_mem y
  have hfix : ∀ t y, y ∉ F.support → F.slice t y = y := by
    intro t y hy
    by_contra h
    refine hy (subset_closure ⟨t, ?_⟩)
    rw [h0]
    exact h
  have hfix' : ∀ t y, y ∉ F.support → (F.slice t).symm y = y := by
    intro t y hy
    rw [Homeomorph.symm_apply_eq]
    exact (hfix t y hy).symm
  let ext : (ManifoldInterior I M → ManifoldInterior I M) → M → M := fun φ x =>
    if h : x ∈ I.interior M then (φ (mk x h)).val else x
  have hext : ∀ φ y, ext φ (val y) = (φ y).val := fun φ y => dite_eq_left (val_mem y)
  have hout : ∀ φ : ManifoldInterior I M → ManifoldInterior I M,
      (∀ y, y ∉ F.support → φ y = y) → ∀ x, x ∉ K → ext φ x = x := by
    intro φ hφ x hx
    by_cases h : x ∈ I.interior M
    · have hy : mk (I := I) x h ∉ F.support := fun hy => hx ⟨_, hy, rfl⟩
      exact (dite_eq_left h).trans (congrArg val (hφ _ hy))
    · exact dite_eq_right h
  have hcomp : ∀ (φ ψ : ManifoldInterior I M → ManifoldInterior I M), (∀ y, ψ (φ y) = y) →
      ∀ x, ext ψ (ext φ x) = x := by
    intro φ ψ hinv x
    by_cases h : x ∈ I.interior M
    · have e : ext φ x = (φ (mk x h)).val := dite_eq_left h
      rw [e, hext, hinv]
      rfl
    · have e : ∀ χ, ext χ x = x := fun χ => dite_eq_right h
      rw [e, e]
  obtain ⟨hsm, hsm'⟩ := contMDiff_of_isSmooth F hF
  have key : ∀ (Θ : unitInterval → ManifoldInterior I M → ManifoldInterior I M),
      (∀ t y, y ∉ F.support → Θ t y = y) →
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun z : unitInterval × ManifoldInterior I M => Θ z.1 z.2) →
      ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
        fun z : unitInterval × M => (z.1, ext (Θ z.1) z.2) := by
    intro Θ hΘ hsmΘ
    refine contMDiff_fst.prodMk ?_
    rintro ⟨t, x⟩
    by_cases hx : x ∈ K
    · obtain ⟨y, -, rfl⟩ := hx
      refine contMDiffAt_of_comp_val (I := I) (M := M) (K := 𝓡∂ 1) (J := I) (Q := unitInterval)
        (P := M) le_rfl ?_
      have h : (fun z : unitInterval × M => ext (Θ z.1) z.2) ∘ Prod.map id val =
          val ∘ fun z : unitInterval × ManifoldInterior I M => Θ z.1 z.2 :=
        funext fun z => hext _ _
      rw [h]
      exact contMDiff_val.contMDiffAt.comp (t, y) (hsmΘ (t, y))
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      have h : ∀ᶠ z : unitInterval × M in 𝓝 (t, x), z.2 ∈ Kᶜ :=
        continuous_snd.continuousAt.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds hx)
      filter_upwards [h] with z hz
      exact hout _ (hΘ z.1) z.2 hz
  have h₁ := key (fun t => F.slice t) hfix (contMDiff_snd.comp hsm)
  have h₂ := key (fun t => (F.slice t).symm) hfix' (contMDiff_snd.comp hsm')
  let G : Isotopy M M :=
    { toFun := fun z => (z.1, ext (F.slice z.1) z.2)
      invFun := fun z => (z.1, ext (F.slice z.1).symm z.2)
      left_inv := fun z => Prod.ext rfl (hcomp _ _ (fun y => (F.slice z.1).symm_apply_apply y) _)
      right_inv := fun z => Prod.ext rfl (hcomp _ _ (fun y => (F.slice z.1).apply_symm_apply y) _)
      continuous_toFun := h₁.continuous
      continuous_invFun := h₂.continuous
      fst_apply := fun _ => rfl }
  have hslice : ∀ t x, G.slice t x = ext (F.slice t) x := fun _ _ => rfl
  refine ⟨G, ?_, ?_, ?_, fun t y => hext _ y⟩
  · change (DiffStructure.interval.prod (DiffStructure.ofChartedSpace I M)).IsImbedding
      (DiffStructure.interval.prod (DiffStructure.ofChartedSpace I M)) G.toHomeomorph
    rw [Isotopy.interval_prod_ofChartedSpace]
    exact DiffStructure.isImbedding_of_contMDiff _ h₁ h₂
  · refine Homeomorph.ext fun x => ?_
    rw [hslice, h0]
    by_cases h : x ∈ I.interior M
    · exact dite_eq_left h
    · exact dite_eq_right h
  · refine (closure_minimal (fun x hx => ?_) hKc.isClosed).trans hKint
    obtain ⟨t, ht⟩ := hx
    by_contra hxK
    rw [hslice, hslice, hout _ (hfix t) x hxK, hout _ (hfix 0) x hxK] at ht
    exact ht rfl

end Novikov.SmoothCobordism.Slide
