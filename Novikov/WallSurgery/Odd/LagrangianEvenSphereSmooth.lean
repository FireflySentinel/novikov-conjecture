module

public import Novikov.WallSurgery.Odd.LagrangianEvenSphereCover
public import Novikov.WallSurgery.Odd.LagrangianEvenDefs
public import Novikov.LefschetzDuality.Statements

@[expose] public section

noncomputable section

open Set Function Metric Topology
open Novikov.LefschetzDuality
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism Novikov.SmoothCobordism.Slide
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

universe u v

@[reducible]
def chartedSpaceOfIsLocalHomeomorph {H : Type*} [TopologicalSpace H] {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [ChartedSpace H Z] {p : X → Z}
    (hp : IsLocalHomeomorph p) : ChartedSpace H X :=
  let e (x : X) : OpenPartialHomeomorph X H := (Classical.choose (hp x)).trans (chartAt H (p x))
  { atlas := range e
    chartAt := e
    mem_chart_source := fun x => by
      have h := Classical.choose_spec (hp x)
      refine ⟨h.1, ?_⟩
      change Classical.choose (hp x) x ∈ (chartAt H (p x)).source
      rw [← h.2]
      exact mem_chart_source H (p x)
    chart_mem_atlas := fun x => mem_range_self x }

variable {π : Type} [Group π] {n : ℕ} {W : Type u} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace n) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel n) ∞ W] {Y : Type v} [TopologicalSpace Y]
  (U : UniversalCover π Y) (φ : C(W, Y))

omit [IsManifold (cobordismModel n) ∞ W] in
theorem isClosed_coverBoundary (h : IsClosed ((cobordismModel n).boundary W)) :
    IsClosed (coverBoundary U n φ) := h.preimage (Cover.base U φ).continuous

abbrev CoverInterior : Type (max u v) := ↥((coverBoundary U n φ)ᶜ)

omit [IsManifold (cobordismModel n) ∞ W] in
lemma base_mem_interior (v : CoverInterior (n := n) U φ) :
    Cover.base U φ v.1 ∈ (cobordismModel n).interior W := by
  by_contra h
  exact v.2 ((Set.ext_iff.1 ((cobordismModel n).compl_interior (M := W)) _).1 h)

def interiorProjection :
    C(CoverInterior (n := n) U φ, ManifoldInterior (cobordismModel n) W) :=
  ⟨fun v => ManifoldInterior.mk (Cover.base U φ v.1) (base_mem_interior U φ v),
    ManifoldInterior.isOpenEmbedding_val.isEmbedding.continuous_iff.2
      ((Cover.base U φ).continuous.comp continuous_subtype_val)⟩

variable (h : IsClosed ((cobordismModel n).boundary W))

include h in
lemma isLocalHomeomorph_interiorProjection :
    IsLocalHomeomorph (interiorProjection (n := n) U φ) := by
  have h1 : IsOpenEmbedding ((↑) : CoverInterior (n := n) U φ → Cover U φ) :=
    (isClosed_coverBoundary U φ h).isOpen_compl.isOpenEmbedding_subtypeVal
  have h3 : IsLocalHomeomorph
      ((ManifoldInterior.val : ManifoldInterior (cobordismModel n) W → W) ∘
        interiorProjection U φ) :=
    (Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base
      U φ).isCoveringMap.isLocalHomeomorph.comp h1.isLocalHomeomorph
  exact h3.of_comp ManifoldInterior.isOpenEmbedding_val.isLocalHomeomorph
    (interiorProjection U φ).continuous

variable (n) in
def interiorLinear : ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun])

def interiorSheet (v : CoverInterior (n := n) U φ) :
    OpenPartialHomeomorph (CoverInterior (n := n) U φ)
      (ManifoldInterior (cobordismModel n) W) :=
  Classical.choose (isLocalHomeomorph_interiorProjection U φ h v)

lemma coe_interiorSheet (v : CoverInterior (n := n) U φ) :
    ⇑(interiorSheet U φ h v) = interiorProjection U φ :=
  (Classical.choose_spec (isLocalHomeomorph_interiorProjection U φ h v)).2.symm

def coverChart (v : CoverInterior (n := n) U φ) :
    OpenPartialHomeomorph (CoverInterior (n := n) U φ) (Fin (n + 1) → ℝ) :=
  ((interiorSheet U φ h v).trans (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
    (interiorProjection U φ v))).trans (interiorLinear n).toHomeomorph.toOpenPartialHomeomorph

lemma mem_coverChart_source (v : CoverInterior (n := n) U φ) : v ∈ (coverChart U φ h v).source := by
  refine ⟨⟨(Classical.choose_spec (isLocalHomeomorph_interiorProjection U φ h v)).1, ?_⟩,
    mem_univ _⟩
  change interiorSheet U φ h v v ∈ (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
    (interiorProjection U φ v)).source
  rw [coe_interiorSheet]
  exact mem_chart_source _ _

@[reducible]
def coverChartedSpace : ChartedSpace (Fin (n + 1) → ℝ) (CoverInterior (n := n) U φ) where
  atlas := range (coverChart U φ h)
  chartAt := coverChart U φ h
  mem_chart_source := mem_coverChart_source U φ h
  chart_mem_atlas v := mem_range_self v

lemma coverChart_source_spec {v w : CoverInterior (n := n) U φ}
    (hw : w ∈ (coverChart U φ h v).source) :
    interiorProjection U φ w ∈ (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
        (interiorProjection U φ v)).source ∧
      coverChart U φ h v w = interiorLinear n (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
        (interiorProjection U φ v) (interiorProjection U φ w)) := by
  have h1 : interiorSheet U φ h v w = interiorProjection U φ w :=
    congrFun (coe_interiorSheet U φ h v) w
  constructor
  · have := hw.1.2
    change interiorSheet U φ h v w ∈ (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
      (interiorProjection U φ v)).source at this
    rwa [h1] at this
  · change interiorLinear n (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
      (interiorProjection U φ v) (interiorSheet U φ h v w)) = _
    rw [h1]

lemma interiorProjection_coverChart_symm {v : CoverInterior (n := n) U φ} {z : Fin (n + 1) → ℝ}
    (hz : z ∈ (coverChart U φ h v).target) :
    interiorProjection U φ ((coverChart U φ h v).symm z) =
      (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) (interiorProjection U φ v)).symm
        ((interiorLinear n).symm z) := by
  have h1 := (coverChart U φ h v).map_target hz
  obtain ⟨h2, h3⟩ := coverChart_source_spec U φ h h1
  rw [(coverChart U φ h v).right_inv hz] at h3
  have h4 := (congrArg (interiorLinear n).symm h3).trans ((interiorLinear n).symm_apply_apply _)
  exact (((chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
    (interiorProjection U φ v)).left_inv h2).symm).trans (congrArg _ h4.symm)

lemma coverChart_target_spec {v : CoverInterior (n := n) U φ} {z : Fin (n + 1) → ℝ}
    (hz : z ∈ (coverChart U φ h v).target) :
    (interiorLinear n).symm z ∈
      (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) (interiorProjection U φ v)).target := by
  have h1 := (coverChart U φ h v).map_target hz
  obtain ⟨h2, h3⟩ := coverChart_source_spec U φ h h1
  rw [(coverChart U φ h v).right_inv hz] at h3
  have h4 := (congrArg (interiorLinear n).symm h3).trans ((interiorLinear n).symm_apply_apply _)
  rw [h4]
  exact (chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
    (interiorProjection U φ v)).map_source h2

theorem isManifold_coverInterior :
    letI := coverChartedSpace (n := n) U φ h
    IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (CoverInterior (n := n) U φ) := by
  let := coverChartedSpace (n := n) U φ h
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ _ fun e e' he he' => ?_
  obtain ⟨v, rfl⟩ := he
  obtain ⟨v', rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    preimage_id_eq, id_eq, range_id, inter_univ]
  have hc := contDiffOn_ext_coord_change (I := 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)))
    (n := ∞) (M := ManifoldInterior (cobordismModel n) W) (interiorProjection U φ v')
    (interiorProjection U φ v)
  set c := chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) (interiorProjection U φ v) with hcd
  set c' := chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) (interiorProjection U φ v')
    with hcd'
  have hmap : ∀ z ∈ ((coverChart U φ h v).symm.trans (coverChart U φ h v')).source,
      (interiorLinear n).symm z ∈ (c.symm.trans c').source ∧
        (coverChart U φ h v).symm.trans (coverChart U φ h v') z =
          interiorLinear n (c' (c.symm ((interiorLinear n).symm z))) := by
    intro z hz
    have h1 := coverChart_target_spec U φ h hz.1
    have h2 := interiorProjection_coverChart_symm U φ h hz.1
    obtain ⟨h3, h4⟩ := coverChart_source_spec U φ h (v := v')
      (w := (coverChart U φ h v).symm z) hz.2
    rw [h2] at h3 h4
    exact ⟨⟨h1, h3⟩, h4⟩
  have hs : ContDiffOn ℝ ∞ (fun z => interiorLinear n (c' (c.symm ((interiorLinear n).symm z))))
      ((coverChart U φ h v).symm.trans (coverChart U φ h v')).source := by
    refine (interiorLinear n).contDiff.comp_contDiffOn
      (ContDiffOn.comp (t := (c.symm.trans c').source) (g := fun y => c' (c.symm y)) ?_
        (interiorLinear n).symm.contDiff.contDiffOn fun z hz => (hmap z hz).1)
    refine (hc.mono fun y hy => ?_).congr fun y _ => ?_
    · rw [hcd, hcd'] at hy
      simpa [extChartAt] using hy
    · simp [extChartAt, hcd, hcd']
  exact hs.congr fun z hz => (hmap z hz).2

theorem contMDiff_interiorProjection :
    letI := coverChartedSpace (n := n) U φ h
    ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (interiorProjection (n := n) U φ) ∧
      ∀ v, Bijective (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ)
        𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) (interiorProjection (n := n) U φ) v) := by
  let := coverChartedSpace (n := n) U φ h
  have := isManifold_coverInterior (n := n) U φ h
  have key : ∀ v : CoverInterior (n := n) U φ,
      ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (interiorProjection (n := n) U φ) v ∧ Bijective (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ)
        𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) (interiorProjection (n := n) U φ) v) := by
    intro v
    set c := chartAt ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) (interiorProjection U φ v) with hcd
    set e := coverChart U φ h v with hed
    set p := interiorProjection (n := n) U φ with hpd
    set r : ManifoldInterior (cobordismModel n) W → CoverInterior (n := n) U φ :=
      fun y => e.symm (interiorLinear n (c y)) with hrd
    have hve : v ∈ e.source := mem_coverChart_source U φ h v
    have hpv : p v ∈ c.source := (coverChart_source_spec U φ h hve).1
    have hp_eq : ∀ w ∈ e.source, p w = c.symm ((interiorLinear n).symm (e w)) := by
      intro w hw
      have := interiorProjection_coverChart_symm U φ h (e.map_source hw)
      rwa [e.left_inv hw] at this
    have hL : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (interiorLinear n).symm := (interiorLinear n).symm.contDiff.contMDiff
    have hL' : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        (interiorLinear n) := (interiorLinear n).contDiff.contMDiff
    have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (CoverInterior (n := n) U φ) :=
      IsManifold.subset_maximalAtlas (mem_range_self v)
    have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (ManifoldInterior (cobordismModel n) W) := IsManifold.chart_mem_maximalAtlas _
    have hps : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ)
        𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ p v := by
      have h1 : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ e v :=
        contMDiffAt_of_mem_maximalAtlas hem hve
      have h2 : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ c.symm
          ((interiorLinear n).symm (e v)) :=
        contMDiffAt_symm_of_mem_maximalAtlas hcm
          (coverChart_target_spec U φ h (e.map_source hve))
      refine (h2.comp v (hL.contMDiffAt.comp v h1)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hve] with w hw
      exact hp_eq w hw
    have hcr : c (p v) = (interiorLinear n).symm (e v) := by
      rw [hp_eq v hve]
      exact c.right_inv (coverChart_target_spec U φ h (e.map_source hve))
    have hce : interiorLinear n (c (p v)) = e v := by
      rw [hcr, (interiorLinear n).apply_symm_apply]
    have hrs : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
        𝓘(ℝ, Fin (n + 1) → ℝ) ∞ r (p v) := by
      have h1 : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ c (p v) :=
        contMDiffAt_of_mem_maximalAtlas hcm hpv
      have h2 : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ e.symm
          (interiorLinear n (c (p v))) := by
        rw [hce]
        exact contMDiffAt_symm_of_mem_maximalAtlas hem (e.map_source hve)
      exact h2.comp (p v) (hL'.contMDiffAt.comp (p v) h1)
    have hrp : r ∘ p =ᶠ[𝓝 v] id := by
      filter_upwards [e.open_source.mem_nhds hve] with w hw
      change e.symm (interiorLinear n (c (p w))) = w
      rw [hp_eq w hw, c.right_inv (coverChart_target_spec U φ h (e.map_source hw)),
        (interiorLinear n).apply_symm_apply, e.left_inv hw]
    have hrv : r (p v) = v := hrp.self_of_nhds
    have hpr : p ∘ r =ᶠ[𝓝 (p v)] id := by
      have h1 : ∀ᶠ y in 𝓝 (p v), y ∈ c.source := c.open_source.mem_nhds hpv
      have h2 : ∀ᶠ y in 𝓝 (p v), interiorLinear n (c y) ∈ e.target := by
        have hc : ContinuousAt (fun y => interiorLinear n (c y)) (p v) :=
          (interiorLinear n).continuous.continuousAt.comp (c.continuousAt hpv)
        refine hc.preimage_mem_nhds (e.open_target.mem_nhds ?_)
        rw [hce]
        exact e.map_source hve
      filter_upwards [h1, h2] with y hy hy'
      change p (e.symm (interiorLinear n (c y))) = y
      have := interiorProjection_coverChart_symm U φ h hy'
      rw [← hed, ← hcd, ← hpd] at this
      rw [this, (interiorLinear n).symm_apply_apply, c.left_inv hy]
    have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hpd' := hps.mdifferentiableAt hne
    have hrd' := hrs.mdifferentiableAt hne
    have c1 : (mfderiv 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, Fin (n + 1) → ℝ) r (p v)).comp (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ)
          𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) p v) =
        mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) id v := by
      rw [← mfderiv_comp v hrd' hpd']
      exact hrp.mfderiv_eq
    have c2 : (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ)
          𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) p (r (p v))).comp
          (mfderiv 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, Fin (n + 1) → ℝ) r (p v)) =
        mfderiv 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) id (p v) := by
      rw [← mfderiv_comp (p v) (hrv.symm ▸ hpd') hrd']
      exact hpr.mfderiv_eq
    rw [hrv] at c2
    rw [mfderiv_id] at c1 c2
    refine ⟨hps, fun a b hab => ?_, fun y => ?_⟩
    · have h1 := DFunLike.congr_fun c1 a
      have h2 := DFunLike.congr_fun c1 b
      exact h1.symm.trans ((congrArg _ hab).trans h2)
    · exact ⟨_, DFunLike.congr_fun c2 y⟩
  exact ⟨fun v => (key v).1, fun v => (key v).2⟩

theorem contMDiff_coverInterior_base :
    letI := coverChartedSpace (n := n) U φ h
    ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) (cobordismModel n) ∞
        (fun v : CoverInterior (n := n) U φ => Cover.base U φ v.1) ∧
      ∀ v, Bijective (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) (cobordismModel n)
        (fun v : CoverInterior (n := n) U φ => Cover.base U φ v.1) v) := by
  let := coverChartedSpace (n := n) U φ h
  obtain ⟨hs, hb⟩ := contMDiff_interiorProjection (n := n) U φ h
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have e : (fun v : CoverInterior (n := n) U φ => Cover.base U φ v.1) =
      (ManifoldInterior.val : ManifoldInterior (cobordismModel n) W → W) ∘
        interiorProjection U φ := rfl
  rw [e]
  refine ⟨ManifoldInterior.contMDiff_val.comp hs, fun v => ?_⟩
  rw [mfderiv_comp v (ManifoldInterior.contMDiff_val.contMDiffAt.mdifferentiableAt hne)
    (hs.contMDiffAt.mdifferentiableAt hne)]
  have hv := ManifoldInterior.mfderiv_val (I := cobordismModel n) (interiorProjection U φ v)
  have hvb : Bijective (mfderiv 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) (cobordismModel n)
      (ManifoldInterior.val : ManifoldInterior (cobordismModel n) W → W)
      (interiorProjection U φ v)) := by
    refine ⟨fun a b hab => ?_, fun y => ⟨y, ?_⟩⟩
    · exact ((DFunLike.congr_fun hv a).symm.trans hab).trans (DFunLike.congr_fun hv b)
    · exact DFunLike.congr_fun hv y
  exact hvb.comp (hb v)

theorem isCollaredManifold_coverBoundary
    (hW : IsCollaredManifold n ((cobordismModel n).boundary W))
    (hA : IsClosed ((cobordismModel n).boundary W)) :
    IsCollaredManifold n (coverBoundary U n φ) := by
  have hf := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U φ
  let l : W ≃ₜ ULift.{v} W := Homeomorph.ulift.symm
  let p : C(Cover U φ, ULift.{v} W) := ⟨fun x => ULift.up (Cover.base U φ x),
    continuous_uliftUp.comp (Cover.base U φ).continuous⟩
  have hp : IsQuotientCoveringMap p π :=
    { toIsQuotientMap := l.isQuotientMap.comp hf.toIsQuotientMap
      continuous_const_smul := fun g => continuous_const_smul g
      apply_eq_iff_mem_orbit := fun {a b} =>
        ⟨fun e => hf.apply_eq_iff_mem_orbit.1 (congrArg ULift.down e),
          fun e => congrArg ULift.up (hf.apply_eq_iff_mem_orbit.2 e)⟩
      disjoint := hf.disjoint }
  obtain ⟨⟨C⟩, hc⟩ := hW.exists_collar
  let B' : Set (ULift.{v} W) := ULift.down ⁻¹' (cobordismModel n).boundary W
  let C₀ : Collar B' :=
    { map := fun q => ULift.up (C.map (⟨q.1.1.down, q.1.2⟩, q.2))
      closedEmbedding := by
        let e : B' ≃ₜ (cobordismModel n).boundary W :=
          { toFun := fun a => ⟨a.1.down, a.2⟩
            invFun := fun a => ⟨ULift.up a.1, a.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun :=
              (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
            continuous_invFun :=
              (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
        exact l.isClosedEmbedding.comp (C.closedEmbedding.comp
          (e.prodCongr (Homeomorph.refl _)).isClosedEmbedding)
      zero := fun a => ULift.down_injective (C.zero ⟨a.1.down, a.2⟩)
      open_initial := by
        have e : (fun q : B' × unitInterval => ULift.up.{v} (C.map (⟨q.1.1.down, q.1.2⟩, q.2))) ''
            {q | (q.2 : ℝ) < 1} = ULift.down ⁻¹' (C.map '' {q | (q.2 : ℝ) < 1}) := by
          ext x
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨(⟨q.1.1.down, q.1.2⟩, q.2), hq, rfl⟩
          · rintro ⟨q, hq, e⟩
            exact ⟨(⟨ULift.up q.1.1, q.1.2⟩, q.2), hq, ULift.down_injective e⟩
        rw [e]
        exact C.open_initial.preimage continuous_uliftDown }
  refine ⟨?_, ⟨coverChartedSpace U φ hA⟩, ?_⟩
  · let C' := C₀.lift hp.isCoveringMap
    exact ⟨C'.map, C'.closedEmbedding, C'.zero, C'.open_initial⟩
  · obtain ⟨cs⟩ := hW.boundaryCharts
    have hq := restrictCover_covering hp B'
    let d : C(B', (cobordismModel n).boundary W) := ⟨fun a => ⟨a.1.down, a.2⟩,
      (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _⟩
    have hd : IsLocalHomeomorph d := by
      let e : B' ≃ₜ (cobordismModel n).boundary W :=
        { toFun := d
          invFun := fun a => ⟨ULift.up a.1, a.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := d.continuous
          continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
      exact e.isLocalHomeomorph
    exact ⟨chartedSpaceOfIsLocalHomeomorph (hd.comp hq.isCoveringMap.isLocalHomeomorph)⟩

end Novikov.WallSurgery.Odd
