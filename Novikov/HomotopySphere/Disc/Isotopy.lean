module

public import Novikov.HomotopySphere.Framed.SumLemma.Transport
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import OAI.DifferentialTopology.ManifoldRetracts
public import OAI.DifferentialTopology.MovingPoints
public import OAI.DifferentialTopology.MatchGerms
public import OAI.DifferentialTopology.Homotheties

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Filter Topology TopologicalSpace Metric
open OAI OAI.DifferentialTopology OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n : ℕ}

instance instChartedSpaceModel (M : OrientedHomotopySphere.{u} n) :
    ChartedSpace (Fin n → ℝ) (Model M) where
  atlas := {e | ∃ φ ∈ atlas (Fin n → ℝ) M.space, e = modelChart M φ}
  chartAt y := modelChart M (chartAt (Fin n → ℝ) ((modelHomeomorph M).symm y))
  mem_chart_source _ := mem_modelChart_source.2 (mem_chart_source _ _)
  chart_mem_atlas _ := ⟨_, chart_mem_atlas _ _, rfl⟩

instance instIsManifoldModel (M : OrientedHomotopySphere.{u} n) :
    IsManifold (closedModel n) ∞ (Model M) :=
  have : HasGroupoid (Model M) (contDiffGroupoid ∞ (closedModel n)) := ⟨by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    refine (contDiffGroupoid ∞ (closedModel n)).mem_of_eqOnSource
      (HasGroupoid.compatible hφ hψ) ⟨?_, fun x _ => ?_⟩
    · ext x
      simp [modelChart]
    · simp [modelChart]⟩
  IsManifold.mk' _ _ _

def modelDiffeomorph (M : OrientedHomotopySphere.{u} n) :
    M.space ≃ₘ⟮closedModel n, closedModel n⟯ Model M where
  toEquiv := (modelHomeomorph M).toEquiv
  contMDiff_toFun x := by
    refine contMDiffAt_iff.2 ⟨(modelHomeomorph M).continuous.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    change chartAt (Fin n → ℝ) ((modelHomeomorph M).symm (modelHomeomorph M x))
      ((modelHomeomorph M).symm (modelHomeomorph M ((extChartAt (closedModel n) x).symm z))) = z
    rw [(modelHomeomorph M).symm_apply_apply, (modelHomeomorph M).symm_apply_apply]
    exact (extChartAt (closedModel n) x).right_inv hz
  contMDiff_invFun y := by
    refine contMDiffAt_iff.2 ⟨(modelHomeomorph M).symm.continuous.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
    filter_upwards [extChartAt_target_mem_nhdsWithin y] with z hz
    exact (extChartAt (closedModel n) y).right_inv hz

theorem det_fderiv_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : OpenPartialHomeomorph E E) (hg : ContDiffOn ℝ ∞ g g.source)
    (hg' : ContDiffOn ℝ ∞ g.symm g.target) {z : E} (hz : z ∈ g.source) :
    (fderiv ℝ g z).det ≠ 0 := by
  have a₁ := ((hg.contDiffAt (g.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have a₂ := ((hg'.contDiffAt (g.open_target.mem_nhds (g.map_source hz))).differentiableAt
    (by simp)).hasFDerivAt
  have ident : HasFDerivAt (g.symm ∘ g) (ContinuousLinearMap.id ℝ E) z := by
    refine (hasFDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [g.open_source.mem_nhds hz] with x hx using g.left_inv hx
  have h := (a₂.comp z a₁).unique ident
  have hdet := congrArg (fun A : E →L[ℝ] E => LinearMap.det A.toLinearMap) h
  change LinearMap.det ((fderiv ℝ g.symm (g z)).toLinearMap ∘ₗ (fderiv ℝ g z).toLinearMap) =
    LinearMap.det LinearMap.id at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

structure ChartSmooth (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin n → ℝ) Y]
    [SmoothRetract Y] : Prop where
  chart_retract : ∀ y : Y, ∀ᶠ a in 𝓝 (embed y),
    ContDiffAt ℝ ∞ (fun a => extChartAt (closedModel n) y (retract (h := ⟨y⟩) a)) a
  embed_chart : ∀ y : Y, ∀ᶠ z in 𝓝 (extChartAt (closedModel n) y y),
    ContDiffAt ℝ ∞ (fun z => embed ((extChartAt (closedModel n) y).symm z)) z

theorem exists_chartSmooth (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin n → ℝ) Y]
    [IsManifold (closedModel n) ∞ Y] [CompactSpace Y] [T2Space Y] :
    ∃ _ : SmoothRetract Y, ChartSmooth n Y := by
  obtain ⟨R, -, hs⟩ := exists_retract_of_manifold (closedModel n) (X := Y)
  have h (y : Y) := hs y y (mem_extChartAt_source (I := closedModel n) y)
  refine ⟨R, fun y => ?_, fun y => ?_⟩
  · have g := (h y).smoothAt
    unfold DifferentialTopology.SmoothAt SmoothNear at g
    have : Nonempty Y := ⟨y⟩
    rw [ambientMap_eq_comp] at g
    exact g
  · have g := (h y).inverseSmoothAt
    unfold DifferentialTopology.SmoothAt SmoothNear at g
    have : Nonempty (extendedChart (closedModel n) y).targetSpace := ⟨(0 : Fin n → ℝ)⟩
    rw [ambientMap_eq_comp] at g
    exact g

namespace ChartSmooth

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Fin n → ℝ) Y]
  [IsManifold (closedModel n) ∞ Y] [SmoothRetract Y]

omit [IsManifold (closedModel n) ∞ Y] in
theorem contMDiff_embed (H : ChartSmooth n Y) :
    ContMDiff (closedModel n) 𝓘(ℝ, Ambient Y) ∞ (embed : Y → Ambient Y) := fun y => by
  have h₁ := (H.embed_chart y).self_of_nhds
  have h₂ := h₁.contMDiffAt.comp y (contMDiffAt_extChartAt (I := closedModel n) (n := ∞) (x := y))
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := closedModel n) y] with w hw
  exact (congrArg embed ((extChartAt (closedModel n) y).left_inv hw)).symm

theorem inverseGerms (H : ChartSmooth n Y)
    (d : OpenPartialHomeomorph (Fin n → ℝ) Y)
    (hd : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ d d.source)
    (hd' : ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ d.symm d.target)
    {x : Fin n → ℝ} (hx : x ∈ d.source) : InverseGerms d d.symm x := by
  have hy : d x ∈ d.target := d.map_source hx
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have h := (H.contMDiff_embed.comp_contMDiffOn hd).contDiffOn
    exact SmoothAt.of_embed (SmoothAt.of_contDiffOn h (d.open_source.mem_nhds hx))
  · have : Nonempty Y := ⟨d x⟩
    unfold DifferentialTopology.SmoothAt SmoothNear
    rw [ambientMap_eq_comp]
    set y := d x with hyd
    set c := extChartAt (closedModel n) y with hc
    have hg : ContDiffOn ℝ ∞ (d.symm ∘ c.symm) (c.target ∩ c.symm ⁻¹' d.target) :=
      (hd'.comp ((contMDiffOn_extChartAt_symm y).mono inter_subset_left)
        inter_subset_right).contDiffOn
    have hopen : IsOpen (c.target ∩ c.symm ⁻¹' d.target) :=
      (continuousOn_extChartAt_symm y).isOpen_inter_preimage (isOpen_extChartAt_target y)
        d.open_target
    have hmem : c y ∈ c.target ∩ c.symm ⁻¹' d.target :=
      ⟨mem_extChartAt_target y, by
        change c.symm (c y) ∈ d.target
        rwa [c.left_inv (mem_extChartAt_source y)]⟩
    have hr : ContinuousAt (retract (X := Y)) (embed y) := (continuousAt_retract y).self_of_nhds
    have hre : retract (embed y) = y := SmoothRetract.retract_embed y
    have h1 : ∀ᶠ a in 𝓝 (embed y), retract (X := Y) a ∈ c.source :=
      hr.eventually (hre.symm ▸ extChartAt_source_mem_nhds y)
    have h2 := H.chart_retract y
    have h3 : ContinuousAt (fun a => c (retract (X := Y) a)) (embed y) :=
      h2.self_of_nhds.continuousAt
    have h4 : ∀ᶠ a in 𝓝 (embed y), c (retract (X := Y) a) ∈ c.target ∩ c.symm ⁻¹' d.target :=
      h3.eventually (hopen.mem_nhds (by change c (retract (embed y)) ∈ _; rwa [hre]))
    filter_upwards [h1.eventually_nhds, h2, h4] with a a1 a2 a4
    have h5 : ContDiffAt ℝ ∞ ((d.symm ∘ c.symm) ∘ fun a => c (retract (X := Y) a)) a :=
      (hg.contDiffAt (hopen.mem_nhds a4)).comp a a2
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [a1] with b hb
    change d.symm (retract b) = d.symm (c.symm (c (retract b)))
    rw [c.left_inv hb]
  · filter_upwards [d.open_source.mem_nhds hx] with z hz using d.left_inv hz
  · filter_upwards [d.open_target.mem_nhds hy] with z hz using d.right_inv hz

omit [IsManifold (closedModel n) ∞ Y] in
theorem contMDiff_of_smoothAt (H : ChartSmooth n Y) (e : Y → Y) (he : Continuous e)
    (h : ∀ y, DifferentialTopology.SmoothAt e y) :
    ContMDiff (closedModel n) (closedModel n) ∞ e := fun y => by
  have : Nonempty Y := ⟨y⟩
  refine contMDiffAt_iff.2 ⟨he.continuousAt, ?_⟩
  have h₁ := (h y)
  unfold DifferentialTopology.SmoothAt SmoothNear at h₁
  rw [ambientMap_eq_comp] at h₁
  have h₂ := h₁.self_of_nhds
  have h₃ := (H.embed_chart y).self_of_nhds
  set c := extChartAt (closedModel n) y with hc
  have hl : c.symm (c y) = y := c.left_inv (mem_extChartAt_source y)
  have h₄ : ContDiffAt ℝ ∞ ((embed ∘ e ∘ retract (X := Y)) ∘ fun z => embed (c.symm z)) (c y) := by
    refine ContDiffAt.comp _ ?_ h₃
    rw [hl]
    exact h₂
  have h₅ := (H.chart_retract (e y)).self_of_nhds
  have h₆ : ContDiffAt ℝ ∞ ((fun a => extChartAt (closedModel n) (e y) (retract (X := Y) a)) ∘
      ((embed ∘ e ∘ retract (X := Y)) ∘ fun z => embed (c.symm z))) (c y) := by
    refine ContDiffAt.comp _ ?_ h₄
    have hv : ((embed ∘ e ∘ retract (X := Y)) ∘ fun z => embed (c.symm z)) (c y) =
        embed (e y) := by
      change embed (e (retract (embed (c.symm (c y))))) = embed (e y)
      rw [SmoothRetract.retract_embed, hl]
    rw [hv]
    exact h₅
  refine (h₆.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).contDiffWithinAt
  change extChartAt (closedModel n) (e y) (e (c.symm z)) =
    extChartAt (closedModel n) (e y) (retract (embed (e (retract (embed (c.symm z))))))
  rw [SmoothRetract.retract_embed, SmoothRetract.retract_embed]

omit [IsManifold (closedModel n) ∞ Y] in
theorem contMDiff_of_smoothAt_prod (H : ChartSmooth n Y) (p : ℝ × Y → Y) (hp : Continuous p)
    (h : ∀ z, DifferentialTopology.SmoothAt p z) :
    ContMDiff (𝓘(ℝ, ℝ).prod (closedModel n)) (closedModel n) ∞ p := fun z => by
  have : Nonempty Y := ⟨z.2⟩
  refine contMDiffAt_iff.2 ⟨hp.continuousAt, ?_⟩
  have h₁ := h z
  unfold DifferentialTopology.SmoothAt SmoothNear at h₁
  rw [ambientMap_eq_comp] at h₁
  have h₂ := h₁.self_of_nhds
  have h₃ := (H.embed_chart z.2).self_of_nhds
  set c := extChartAt (closedModel n) z.2 with hc
  have hl : c.symm (c z.2) = z.2 := c.left_inv (mem_extChartAt_source z.2)
  have h₄ : ContDiffAt ℝ ∞ (fun w : ℝ × (Fin n → ℝ) => (w.1, embed (c.symm w.2)))
      (z.1, c z.2) :=
    contDiffAt_fst.prodMk (h₃.comp (f := Prod.snd) (z.1, c z.2) contDiffAt_snd)
  have hv : ((z.1, embed (c.symm (c z.2))) : ℝ × Ambient Y) = embed z := by
    rw [hl]
    rfl
  have h₂' : ContDiffAt ℝ ∞ (embed ∘ p ∘ retract (X := ℝ × Y))
      (z.1, embed (c.symm (c z.2))) := by
    change ContDiffAt ℝ ∞ (embed ∘ p ∘ retract (X := ℝ × Y))
      ((z.1, embed (c.symm (c z.2))) : ℝ × Ambient Y)
    rw [hv]
    exact h₂
  have h₅ := h₂'.comp (f := fun w : ℝ × (Fin n → ℝ) => (w.1, embed (c.symm w.2))) (z.1, c z.2) h₄
  have h₆ := (H.chart_retract (p z)).self_of_nhds
  have hr : ∀ w : ℝ × Y, retract (X := ℝ × Y) ((w.1, embed w.2) : ℝ × Ambient Y) = w :=
    fun w => SmoothRetract.retract_embed w
  have h₇ : ContDiffAt ℝ ∞ ((fun a => extChartAt (closedModel n) (p z) (retract (X := Y) a)) ∘
      ((embed ∘ p ∘ retract (X := ℝ × Y)) ∘
        fun w : ℝ × (Fin n → ℝ) => (w.1, embed (c.symm w.2)))) (z.1, c z.2) := by
    refine ContDiffAt.comp _ ?_ h₅
    have e : ((embed ∘ p ∘ retract (X := ℝ × Y)) ∘
        fun w : ℝ × (Fin n → ℝ) => (w.1, embed (c.symm w.2))) (z.1, c z.2) = embed (p z) := by
      change embed (p (retract (X := ℝ × Y) ((z.1, embed (c.symm (c z.2))) : ℝ × Ambient Y))) = _
      rw [hr (z.1, c.symm (c z.2)), hl]
    rw [e]
    exact h₆
  have e₁ : extChartAt (𝓘(ℝ, ℝ).prod (closedModel n)) z z = (z.1, c z.2) := by
    rw [extChartAt_prod]
    rfl
  rw [e₁]
  refine (h₇.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).contDiffWithinAt
  have e₂ : (extChartAt (𝓘(ℝ, ℝ).prod (closedModel n)) z).symm w = (w.1, c.symm w.2) := by
    rw [extChartAt_prod]
    rfl
  change extChartAt (closedModel n) (p z)
      (p ((extChartAt (𝓘(ℝ, ℝ).prod (closedModel n)) z).symm w)) =
    extChartAt (closedModel n) (p z)
      (retract (embed (p (retract (X := ℝ × Y) ((w.1, embed (c.symm w.2)) : ℝ × Ambient Y)))))
  rw [e₂, hr (w.1, c.symm w.2), SmoothRetract.retract_embed]

end ChartSmooth

def IsMotionEnd {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin n → ℝ) Y] (e : Y → Y) :
    Prop :=
  ∃ Φ Ψ : ℝ → Y → Y,
    ContMDiff (𝓘(ℝ, ℝ).prod (closedModel n)) (closedModel n) ∞ (uncurry Φ) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (closedModel n)) (closedModel n) ∞ (uncurry Ψ) ∧
    (∀ t x, Ψ t (Φ t x) = x) ∧ (∀ t x, Φ t (Ψ t x) = x) ∧ (∀ x, Φ 0 x = x) ∧ ∀ x, Φ 1 x = e x

theorem IsMotionEnd.comp {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin n → ℝ) Y]
    {e₁ e₂ : Y → Y} (h₂ : IsMotionEnd (n := n) e₂) (h₁ : IsMotionEnd (n := n) e₁) :
    IsMotionEnd (n := n) (e₂ ∘ e₁) := by
  obtain ⟨Φ₁, Ψ₁, s₁, t₁, l₁, r₁, z₁, o₁⟩ := h₁
  obtain ⟨Φ₂, Ψ₂, s₂, t₂, l₂, r₂, z₂, o₂⟩ := h₂
  refine ⟨fun t x => Φ₂ t (Φ₁ t x), fun t x => Ψ₁ t (Ψ₂ t x), s₂.comp (contMDiff_fst.prodMk s₁),
    t₁.comp (contMDiff_fst.prodMk t₂), fun t x => ?_, fun t x => ?_, fun x => ?_, fun x => ?_⟩
  · dsimp only
    rw [l₂, l₁]
  · dsimp only
    rw [r₁, r₂]
  · dsimp only
    rw [z₁, z₂]
  · dsimp only
    rw [o₁, o₂]
    rfl

theorem IsMotionEnd.conj {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace (Fin n → ℝ) Y]
    [TopologicalSpace Z] [ChartedSpace (Fin n → ℝ) Z] {e : Y → Y} (h : IsMotionEnd (n := n) e)
    (D : Y ≃ₘ⟮closedModel n, closedModel n⟯ Z) :
    IsMotionEnd (n := n) (D ∘ e ∘ D.symm) := by
  obtain ⟨Φ, Ψ, s, t, l, r, z, o⟩ := h
  have key : ∀ Θ : ℝ → Y → Y,
      ContMDiff (𝓘(ℝ, ℝ).prod (closedModel n)) (closedModel n) ∞ (uncurry Θ) →
      ContMDiff (𝓘(ℝ, ℝ).prod (closedModel n)) (closedModel n) ∞
        (uncurry fun t x => D (Θ t (D.symm x))) := fun Θ hΘ =>
    D.contMDiff.comp (hΘ.comp (contMDiff_fst.prodMk (D.symm.contMDiff.comp contMDiff_snd)))
  refine ⟨fun t x => D (Φ t (D.symm x)), fun t x => D (Ψ t (D.symm x)), key Φ s, key Ψ t,
    fun a x => ?_, fun a x => ?_, fun x => ?_, fun x => ?_⟩
  · dsimp only
    rw [D.symm_apply_apply, l, D.apply_symm_apply]
  · dsimp only
    rw [D.symm_apply_apply, r, D.apply_symm_apply]
  · dsimp only
    rw [z, D.apply_symm_apply]
  · dsimp only
    rw [o]
    rfl

theorem exists_diffeomorph_of_isAmbientIsotopyEnd {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℝ) Y] [IsManifold (closedModel n) ∞ Y] [SmoothRetract Y]
    (H : ChartSmooth n Y) {e : Y ≃ₜ Y} (he : IsAmbientIsotopyEnd e univ) :
    ∃ φ : Y ≃ₘ⟮closedModel n, closedModel n⟯ Y, (∀ y, φ y = e y) ∧
      (ContinuousMap.id Y).Homotopic ⟨φ, φ.continuous⟩ ∧ IsMotionEnd (n := n) φ := by
  refine ⟨{
    toEquiv := e.toEquiv
    contMDiff_toFun := H.contMDiff_of_smoothAt e e.continuous fun y => he.smoothAt y
    contMDiff_invFun := H.contMDiff_of_smoothAt e.symm e.symm.continuous
      fun y => he.symm.smoothAt y }, fun _ => rfl, ?_⟩
  obtain ⟨p, hp, h0, h1, -⟩ := he
  set T := hp.toHomeomorph with hT
  set q : ℝ × Y → Y := fun z => (T.symm z).2 with hq
  have hfst : ∀ z, (T.symm z).1 = z.1 := fun z => by
    have h := congrArg Prod.fst (T.apply_symm_apply z)
    exact h
  have htr : ⇑T.symm = DifferentialTopology.track q := funext fun z => Prod.ext (hfst z) rfl
  have hinv : DifferentialTopology.IsDiffeomorphism (DifferentialTopology.track q) :=
    htr ▸ DifferentialTopology.IsDiffeomorphism.symm (g := T) hp
  have qs : ∀ z, DifferentialTopology.SmoothAt q z := fun z =>
    ((hinv.localDiffeoAt z).smoothAt).thenComp (DifferentialTopology.SmoothAt.snd _)
  have ps : ∀ z, DifferentialTopology.SmoothAt p z := fun z =>
    ((hp.localDiffeoAt z).smoothAt).thenComp (DifferentialTopology.SmoothAt.snd _)
  have pc : Continuous p := continuous_iff_continuousAt.2 fun z => (ps z).continuousAt
  have qc : Continuous q := continuous_iff_continuousAt.2 fun z => (qs z).continuousAt
  have left : ∀ t x, q (t, p (t, x)) = x := fun t x =>
    congrArg Prod.snd (T.symm_apply_apply (t, x))
  have right : ∀ t x, p (t, q (t, x)) = x := fun t x => by
    have h := congrArg Prod.snd (T.apply_symm_apply (t, x))
    have e : T.symm (t, x) = (t, q (t, x)) := Prod.ext (hfst (t, x)) rfl
    rw [e] at h
    exact h
  refine ⟨?_, fun t x => p (t, x), fun t x => q (t, x), H.contMDiff_of_smoothAt_prod p pc ps,
    H.contMDiff_of_smoothAt_prod q qc qs, left, right, h0, h1⟩
  have hpc : Continuous p := by
    have : Continuous (DifferentialTopology.track p) :=
      continuous_iff_continuousAt.2 fun z => (hp.localDiffeoAt z).smoothAt.continuousAt
    exact continuous_snd.comp this
  exact ⟨{
    toFun := fun z => p (z.1, z.2)
    continuous_toFun := hpc.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := h0
    map_one_left := h1 }⟩

theorem integralHomologyMap_comp_apply {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ)
    (z : integralHomology X k) :
    integralHomologyMap (f ≫ g) k z = integralHomologyMap g k (integralHomologyMap f k z) := by
  unfold integralHomologyMap
  rw [Functor.map_comp]
  rfl

theorem integralHomologyMap_eq_of_homotopic {X Y : TopCat.{u}} {f g : C(X, Y)}
    (h : f.Homotopic g) (k : ℕ) (z : integralHomology X k) :
    integralHomologyMap (TopCat.ofHom f) k z = integralHomologyMap (TopCat.ofHom g) k z := by
  obtain ⟨H⟩ := h
  have H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  exact congrArg (fun q => q.hom z)
    (H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ (ULift.{u} ℤ)) k)

theorem exists_orientedDiffeomorph_of_model (M : OrientedHomotopySphere.{u} n)
    (ψ : Model M ≃ₘ⟮closedModel n, closedModel n⟯ Model M)
    (h : (ContinuousMap.id (Model M)).Homotopic ⟨ψ, ψ.continuous⟩) :
    ∃ φ : OrientedDiffeomorph M M,
      ∀ x, modelDiffeomorph M (φ.toDiffeomorph x) = ψ (modelDiffeomorph M x) := by
  refine ⟨⟨((modelDiffeomorph M).trans ψ).trans (modelDiffeomorph M).symm, ?_⟩,
    fun x => (modelDiffeomorph M).apply_symm_apply _⟩
  set e := modelHomeomorph M with he
  have hh : (ContinuousMap.id M.space).Homotopic
      ((⟨e.symm, e.symm.continuous⟩ : C(Model M, M.space)).comp
        ((⟨ψ, ψ.continuous⟩ : C(Model M, Model M)).comp ⟨e, e.continuous⟩)) := by
    have h₁ := (ContinuousMap.Homotopic.refl
      (⟨e.symm, e.symm.continuous⟩ : C(Model M, M.space))).comp
        (h.comp (ContinuousMap.Homotopic.refl (⟨e, e.continuous⟩ : C(M.space, Model M))))
    have h₂ : (⟨e.symm, e.symm.continuous⟩ : C(Model M, M.space)).comp
        ((ContinuousMap.id (Model M)).comp ⟨e, e.continuous⟩) = ContinuousMap.id M.space :=
      ContinuousMap.ext fun x => e.symm_apply_apply x
    rwa [h₂] at h₁
  have h₃ := integralHomologyMap_eq_of_homotopic (X := M.space) (Y := M.space) hh n
    M.fundamentalClass
  refine Eq.trans ?_ (h₃.symm.trans ?_)
  · rfl
  · unfold integralHomologyMap
    rw [show TopCat.ofHom (ContinuousMap.id M.space) = 𝟙 M.space from rfl, CategoryTheory.Functor.map_id]
    rfl

theorem injectiveLocalHomologyMap_toLocal {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : Injective f)
    (x : X) (k : ℕ) (a : integralHomology X k) :
    injectiveLocalHomologyMap f hf x k (localIntegralHomologyMap X x k a) =
      localIntegralHomologyMap Y (f x) k (integralHomologyMap f k a) := by
  have key : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) ≫
      cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x)))
        (integralSingularChainFunctor.map (puncturedMap f hf x))
        (integralSingularChainFunctor.map f)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) =
      integralSingularChainFunctor.map f ≫
        cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x))) :=
    cokernel.π_desc _ _ _
  have e := congrArg (fun q => HomologicalComplex.homologyMap q k) key
  simp only [HomologicalComplex.homologyMap_comp] at e
  exact ConcreteCategory.congr_hom e a

theorem isPositiveChart_of_orientedDiffeomorph {M M' : OrientedHomotopySphere.{u} n}
    (φ : OrientedDiffeomorph M M') (χ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hχ : IsPositiveChart M χ) :
    IsPositiveChart M'
      (φ.toDiffeomorph.toHomeomorph.toOpenPartialHomeomorph.symm.trans χ) := by
  set e := φ.toDiffeomorph.toHomeomorph with he
  set U : Opens M.space := ⊤ with hU
  set f : U → M'.space := fun z => e z.1 with hf
  have hfe : IsOpenEmbedding f := e.isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal
  refine isPositiveChart_of_preservesOrientation M M' e.toOpenPartialHomeomorph U
    (by simp [hU]) f (fun _ => rfl) hfe (fun z => ?_) χ (by simp) hχ
  set j : TopCat.of U ⟶ M.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hj
  have hji : Injective j := Subtype.val_injective
  set F : TopCat.of U ⟶ M'.space := TopCat.ofHom ⟨f, hfe.continuous⟩ with hF
  set k : M.space ⟶ TopCat.of U := TopCat.ofHom
    ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩ with hk
  have hkj : k ≫ j = 𝟙 M.space := rfl
  have hkF : k ≫ F = TopCat.ofHom ⟨e, e.continuous⟩ := rfl
  set a := integralHomologyMap k n M.fundamentalClass with ha
  refine ⟨localIntegralHomologyMap (TopCat.of U) z n a, ?_, ?_⟩
  · have hja : integralHomologyMap j n a = M.fundamentalClass := by
      rw [ha, ← integralHomologyMap_comp_apply, hkj]
      unfold integralHomologyMap
      rw [CategoryTheory.Functor.map_id]
      rfl
    refine (injectiveLocalHomologyMap_toLocal j hji z n a).trans ?_
    rw [hja]
    rfl
  · have hFa : integralHomologyMap F n a = M'.fundamentalClass := by
      rw [ha, ← integralHomologyMap_comp_apply, hkF]
      exact φ.map_fundamentalClass
    refine (injectiveLocalHomologyMap_toLocal F hfe.injective z n a).trans ?_
    rw [hFa]
    rfl

theorem exists_orientedDiffeomorph_eqOn (hn : 1 ≤ n) (M : OrientedHomotopySphere.{u} n)
    (d d' : OpenPartialHomeomorph (Fin n → ℝ) M.space)
    (hd : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ d d.source)
    (hdi : ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ d.symm d.target)
    (hd' : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ d' d'.source)
    (hdi' : ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ d'.symm d'.target)
    (hp : IsPositiveChart M d.symm) (hp' : IsPositiveChart M d'.symm)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hstar : StarConvex ℝ 0 K) (h0 : (0 : Fin n → ℝ) ∈ K)
    (hKd : K ⊆ d.source) (hKd' : K ⊆ d'.source) :
    ∃ φ : OrientedDiffeomorph M M, (∀ x ∈ K, φ.toDiffeomorph (d x) = d' x) ∧
      IsMotionEnd (n := n) φ.toDiffeomorph := by
  obtain ⟨R, H⟩ := exists_chartSmooth n (Model M)
  have : PathConnectedSpace M.space := M.pathConnectedSpace hn
  have : PathConnectedSpace (Model M) :=
    (modelHomeomorph M).surjective.pathConnectedSpace (modelHomeomorph M).continuous
  obtain ⟨e₁, he₁, hpt⟩ := isAmbientIsotopyEnd_point (X := Model M) (K := univ) (U := univ)
    isPreconnected_univ (by simp) (x := modelHomeomorph M (d 0))
    (y := modelHomeomorph M (d' 0)) (mem_univ _) (mem_univ _)
  obtain ⟨ψ₁, hψ₁, hh₁, hm₁⟩ := exists_diffeomorph_of_isAmbientIsotopyEnd H he₁
  obtain ⟨φ₁, hφ₁⟩ := exists_orientedDiffeomorph_of_model M ψ₁ hh₁
  set d₁ : OpenPartialHomeomorph (Fin n → ℝ) M.space :=
    d.trans φ₁.toDiffeomorph.toHomeomorph.toOpenPartialHomeomorph with hd₁
  have hs₁ : d₁.source = d.source := by simp [hd₁]
  have ht₁ : ∀ y, y ∈ d₁.target ↔ φ₁.toDiffeomorph.symm y ∈ d.target := fun y => by
    simp [hd₁]
  have hp₁ : IsPositiveChart M d₁.symm :=
    isPositiveChart_of_orientedDiffeomorph φ₁ d.symm hp
  have h₀ : d₁ 0 = d' 0 := by
    change φ₁.toDiffeomorph (d 0) = d' 0
    exact (modelDiffeomorph M).injective ((hφ₁ _).trans ((hψ₁ _).trans hpt))
  have hc₁ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ d₁ d₁.source := by
    rw [hs₁]
    exact φ₁.toDiffeomorph.contMDiff.comp_contMDiffOn hd
  have hci₁ : ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ d₁.symm d₁.target := by
    refine (hdi.comp φ₁.toDiffeomorph.symm.contMDiff.contMDiffOn fun y hy => ?_)
    exact (ht₁ y).1 hy
  set f : (Fin n → ℝ) → Model M := fun x => modelDiffeomorph M (d₁ x) with hf
  set g : (Fin n → ℝ) → Model M := fun x => modelDiffeomorph M (d' x) with hg
  have germ : ∀ (c : OpenPartialHomeomorph (Fin n → ℝ) M.space),
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ c c.source →
      ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ c.symm c.target →
      ∀ x ∈ c.source, InverseGerms (fun x => modelDiffeomorph M (c x))
        (fun y => c.symm ((modelDiffeomorph M).symm y)) x := by
    intro c hc hci x hx
    set c' := c.trans (modelDiffeomorph M).toHomeomorph.toOpenPartialHomeomorph with hc'
    have hs : c'.source = c.source := by simp [hc']
    refine H.inverseGerms c' ?_ ?_ (hs.symm ▸ hx)
    · rw [hs]
      exact (modelDiffeomorph M).contMDiff.comp_contMDiffOn hc
    · refine hci.comp (modelDiffeomorph M).symm.contMDiff.contMDiffOn fun y hy => ?_
      have : y ∈ c'.target := hy
      simp [hc'] at this
      exact this
  have hfK : ∀ x ∈ K, InverseGerms f (fun y => d₁.symm ((modelDiffeomorph M).symm y)) x :=
    fun x hx => germ d₁ hc₁ hci₁ x (hs₁.symm ▸ hKd hx)
  have hgK : ∀ x ∈ K, InverseGerms g (fun y => d'.symm ((modelDiffeomorph M).symm y)) x :=
    fun x hx => germ d' hd' hdi' x (hKd' hx)
  have hfg : f 0 = g 0 := congrArg (modelDiffeomorph M) h₀
  have hfi : InjOn f K := fun a ha b hb h =>
    d₁.injOn (hs₁.symm ▸ hKd ha) (hs₁.symm ▸ hKd hb) ((modelDiffeomorph M).injective h)
  have hgi : InjOn g K := fun a ha b hb h =>
    d'.injOn (hKd' ha) (hKd' hb) ((modelDiffeomorph M).injective h)
  have hfE : EmbeddingOn f K := ⟨fun x hx => (hfK x hx).localDiffeoAt.toImmersionAt, hfi⟩
  have hgE : EmbeddingOn g K := ⟨fun x hx => (hgK x hx).localDiffeoAt.toImmersionAt, hgi⟩
  have hsign : detSign (inverseDifferential f 0 ∘L differential g 0) = 1 := by
    have a := hfK 0 h0
    have b := hgK 0 h0
    rw [a.inverseDifferential_eq, hfg]
    rw [← differential_comp b.smoothAt (g := fun y => d₁.symm ((modelDiffeomorph M).symm y))
      (hfg ▸ a.inverseSmoothAt), differential_eq_fderiv]
    have hfun : ((fun y => d₁.symm ((modelDiffeomorph M).symm y)) ∘ g) = d'.trans d₁.symm :=
      funext fun x => congrArg d₁.symm ((modelDiffeomorph M).symm_apply_apply (d' x))
    rw [hfun]
    refine detSign_plus ?_
    have m₁ : d' 0 ∈ d'.symm.source := d'.map_source (hKd' h0)
    have m₂ : d' 0 ∈ d₁.symm.source := h₀ ▸ d₁.map_source (hs₁.symm ▸ hKd h0)
    have hz : d'.symm (d' 0) = 0 := d'.left_inv (hKd' h0)
    have hz₁ : d₁.symm (d' 0) = 0 := h₀ ▸ d₁.left_inv (hs₁.symm ▸ hKd h0)
    have inv : (fderiv ℝ (d'.trans d₁.symm) 0).det ≠ 0 := by
      have diff : ∀ (c c' : OpenPartialHomeomorph (Fin n → ℝ) M.space),
          ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ c c.source →
          ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ c'.symm c'.target →
          ContDiffOn ℝ ∞ (c.trans c'.symm) (c.trans c'.symm).source := fun c c' hc hc' =>
        (hc'.comp (hc.mono fun x hx => hx.1) fun x hx => hx.2).contDiffOn
      refine det_fderiv_ne_zero (d'.trans d₁.symm) (diff d' d₁ hd' hci₁) ?_ ⟨hKd' h0, m₂⟩
      exact (diff d₁ d' hc₁ hdi').mono fun x hx => hx
    have h := det_pos_of_isPositiveChart hp' hp₁ (d' 0) m₁ m₂
    change (fderiv ℝ (d'.trans d₁.symm) (d'.symm (d' 0))).det ≠ 0 →
      0 < (fderiv ℝ (d'.trans d₁.symm) (d'.symm (d' 0))).det at h
    rw [hz] at h
    exact h inv
  have hgerm := pointed (hfK 0 h0).localDiffeoAt (hgK 0 h0).localDiffeoAt hfg hsign
    (U := univ) univ_mem
  obtain ⟨e₂, he₂, -, hev⟩ := of_germ_starConvex hK hstar hfE hgE (U := univ) (by simp) (by simp)
    hgerm
  obtain ⟨ψ₂, hψ₂, hh₂, hm₂⟩ := exists_diffeomorph_of_isAmbientIsotopyEnd H he₂
  obtain ⟨φ₂, hφ₂⟩ := exists_orientedDiffeomorph_of_model M ψ₂ hh₂
  have motion : ∀ (φ : OrientedDiffeomorph M M)
      (ψ : Model M ≃ₘ⟮closedModel n, closedModel n⟯ Model M),
      (∀ x, modelDiffeomorph M (φ.toDiffeomorph x) = ψ (modelDiffeomorph M x)) →
      IsMotionEnd (n := n) ψ → IsMotionEnd (n := n) φ.toDiffeomorph := by
    intro φ ψ h hm
    have e : ⇑φ.toDiffeomorph = (modelDiffeomorph M).symm ∘ ψ ∘ (modelDiffeomorph M).symm.symm := by
      funext x
      apply (modelDiffeomorph M).injective
      change _ = modelDiffeomorph M ((modelDiffeomorph M).symm (ψ (modelDiffeomorph M x)))
      rw [(modelDiffeomorph M).apply_symm_apply]
      exact h x
    rw [e]
    exact hm.conj (modelDiffeomorph M).symm
  refine ⟨⟨φ₁.toDiffeomorph.trans φ₂.toDiffeomorph, ?_⟩, fun x hx => ?_,
    (motion φ₂ ψ₂ hφ₂ hm₂).comp (motion φ₁ ψ₁ hφ₁ hm₁)⟩
  · have e : TopCat.ofHom (⟨φ₁.toDiffeomorph.trans φ₂.toDiffeomorph,
        (φ₁.toDiffeomorph.trans φ₂.toDiffeomorph).continuous⟩ : C(M.space, M.space)) =
        (TopCat.ofHom ⟨φ₁.toDiffeomorph, φ₁.toDiffeomorph.continuous⟩ : M.space ⟶ M.space) ≫
          TopCat.ofHom ⟨φ₂.toDiffeomorph, φ₂.toDiffeomorph.continuous⟩ := rfl
    rw [e, integralHomologyMap_comp_apply, φ₁.map_fundamentalClass, φ₂.map_fundamentalClass]
  · change φ₂.toDiffeomorph (d₁ x) = d' x
    exact (modelDiffeomorph M).injective ((hφ₂ _).trans ((hψ₂ _).trans
      (hev.self_of_nhdsSet hx)))

end Novikov.HomotopySphere
