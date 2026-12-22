module

public import Novikov.WallSurgery.Tori.Basic
public import Novikov.SmoothStructure.Product.ModelChange
public import Novikov.WallSurgery.Normal.Glue
public import Novikov.WallSurgery.Normal.Pieces
public import Novikov.WallSurgery.Normal.Boundary
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere openUnitBall)
open _root_.Novikov.WallSurgery.Normal (appendStab liftTo contMDiffAt_liftTo)
open _root_.Novikov.Wall (EvenLGroup OddLGroup)
open StableSmoothing (TorusCover TorusCoverStructure standardTorusStructure latticeTranslation
  latticeScaling IsRelTorusStructure RelTorusEquivalent)

section Atlas

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

theorem mem_contDiffGroupoid_of_contMDiffOn (e : OpenPartialHomeomorph H H)
    (h₁ : ContMDiffOn I I ∞ e e.source) (h₂ : ContMDiffOn I I ∞ e.symm e.target) :
    e ∈ contDiffGroupoid ∞ I := by
  have key : ∀ (f : H → H) (s : Set H), ContMDiffOn I I ∞ f s →
      ContDiffOn ℝ ∞ (I ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I) := by
    intro f s hf
    rcases isEmpty_or_nonempty H with hH | ⟨⟨x⟩⟩
    · intro y _; exact (hH.false (I.symm y)).elim
    have h := (contMDiffOn_iff.1 hf).2 x x
    simp only [mfld_simps] at h
    exact h.mono fun y hy => by simpa only [mfld_simps] using And.symm hy
  exact ⟨key _ _ h₁, key _ _ h₂⟩

theorem exists_diffStructure_of_atlas {M : Type*} [TopologicalSpace M]
    (S : Set (OpenPartialHomeomorph M H)) (cov : ∀ x, ∃ e ∈ S, x ∈ e.source)
    (h : ∀ e ∈ S, ∀ e' ∈ S, ContMDiffOn I I ∞ (e.symm.trans e') (e.symm.trans e').source) :
    ∃ σ : DiffStructure I M, S ⊆ σ.atlas := by
  let _ : ChartedSpace H M :=
    { atlas := S
      chartAt := fun x => (cov x).choose
      mem_chart_source := fun x => (cov x).choose_spec.2
      chart_mem_atlas := fun x => (cov x).choose_spec.1 }
  have : HasGroupoid M (contDiffGroupoid ∞ I) := ⟨fun {e e'} he he' => by
    refine mem_contDiffGroupoid_of_contMDiffOn _ (h e he e' he') ?_
    have h' := h e' he' e he
    have h₁ : (e.symm.trans e').symm = e'.symm.trans e := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    have h₂ : (e.symm.trans e').target = (e'.symm.trans e).source := by
      rw [← h₁, OpenPartialHomeomorph.symm_source]
    rwa [h₁, h₂]⟩
  have := IsManifold.mk' I ∞ M
  exact ⟨DiffStructure.ofChartedSpace I M, fun e he => IsManifold.subset_maximalAtlas he⟩

variable {M N N' : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N']
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {J : ModelWithCorners ℝ E₁ H₁} [ChartedSpace H₁ N]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {J' : ModelWithCorners ℝ E₂ H₂} [ChartedSpace H₂ N']

theorem contMDiffOn_transition (φ : OpenPartialHomeomorph N M) (φ' : OpenPartialHomeomorph N' M)
    (χ : OpenPartialHomeomorph N H) (χ' : OpenPartialHomeomorph N' H)
    (hχ : ContMDiffOn I J ∞ χ.symm χ.target) (hχ' : ContMDiffOn J' I ∞ χ' χ'.source)
    (hT : ContMDiffOn J J' ∞ (φ.trans φ'.symm) (φ.trans φ'.symm).source) :
    ContMDiffOn I I ∞ ((φ.symm.trans χ).symm.trans (φ'.symm.trans χ'))
      ((φ.symm.trans χ).symm.trans (φ'.symm.trans χ')).source := by
  set U := ((φ.symm.trans χ).symm.trans (φ'.symm.trans χ')).source with hU
  have hs : ∀ y ∈ U, y ∈ χ.target ∧ χ.symm y ∈ (φ.trans φ'.symm).source ∧
      (φ.trans φ'.symm) (χ.symm y) ∈ χ'.source := by
    intro y hy
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
    exact ⟨h1, ⟨h2, h3⟩, h4⟩
  exact (hχ'.comp (hT.comp (hχ.mono fun y hy => (hs y hy).1) fun y hy => (hs y hy).2.1)
    fun y hy => (hs y hy).2.2)

theorem isLocalDiffeomorphAt_of_chart [ChartedSpace H M] (σ : DiffStructure I M)
    (φ : OpenPartialHomeomorph N M) (χ : OpenPartialHomeomorph N H) (he : φ.symm.trans χ ∈ σ.atlas)
    (hχ : ContMDiffOn J I ∞ χ χ.source) (hχ' : ContMDiffOn I J ∞ χ.symm χ.target) {a : N}
    (haφ : a ∈ φ.source) (haχ : a ∈ χ.source) :
    letI := σ.chartedSpace
    IsLocalDiffeomorphAt J I ∞ φ a := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  set e := φ.symm.trans χ with hedef
  have hmax : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas he
  have h1 : ContMDiffOn I I ∞ e e.source := contMDiffOn_of_mem_maximalAtlas hmax
  have h2 : ContMDiffOn I I ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas hmax
  set ψ := χ.trans e.symm with hψ
  have hsrc : a ∈ ψ.source := by
    refine ⟨haχ, χ.map_source haχ, ?_⟩
    change χ.symm (χ a) ∈ φ.source
    rwa [χ.left_inv haχ]
  have heq : EqOn φ ψ ψ.source := by
    intro y hy
    change φ y = φ (χ.symm (χ y))
    rw [χ.left_inv hy.1]
  let Φ : PartialDiffeomorph J I N M ∞ :=
    { toFun := φ
      invFun := ψ.symm
      source := ψ.source
      target := ψ.target
      map_source' := fun y hy => (heq hy).symm ▸ ψ.map_source hy
      map_target' := fun y hy => ψ.map_target hy
      left_inv' := fun y hy => by rw [heq hy]; exact ψ.left_inv hy
      right_inv' := fun y hy => (heq (ψ.map_target hy)).trans (ψ.right_inv hy)
      open_source := ψ.open_source
      open_target := ψ.open_target
      contMDiffOn_toFun := (h2.comp (hχ.mono fun y (hy : y ∈ ψ.source) => hy.1)
        fun y hy => hy.2).congr fun y hy => heq hy
      contMDiffOn_invFun := hχ'.comp (h1.mono fun y (hy : y ∈ ψ.target) => hy.1)
        fun y hy => hy.2 }
  exact Φ.isLocalDiffeomorphAt J I ∞ hsrc

end Atlas

section Val

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem isLocalDiffeomorphAt_opensVal (U : Opens M) (y : U) :
    IsLocalDiffeomorphAt I I ∞ (Subtype.val : U → M) y := by
  classical
  let Φ : PartialDiffeomorph I I U M ∞ := {
    toFun := Subtype.val
    invFun := liftTo U y (id : M → M)
    source := univ
    target := U
    map_source' := fun z _ => z.2
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun z _ => by
      change (if h : (z : M) ∈ U then (⟨z, h⟩ : U) else y) = z
      split_ifs with h
      · rfl
      · exact absurd z.2 h
    right_inv' := fun w (hw : w ∈ U) => by
      change ((if h : w ∈ U then (⟨w, h⟩ : U) else y : U) : M) = w
      split_ifs
      rfl
    open_source := isOpen_univ
    open_target := U.isOpen
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := fun w hw =>
      (contMDiffAt_liftTo U y contMDiffAt_id hw).contMDiffWithinAt }
  exact Φ.isLocalDiffeomorphAt I I ∞ (mem_univ y)

end Val

section Smooth

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

def SmoothAt (σ : DiffStructure I M) (τ : DiffStructure J N) (f : M → N) (x : M) : Prop :=
  letI := σ.chartedSpace
  letI := τ.chartedSpace
  ContMDiffAt I J ∞ f x

theorem SmoothAt.comp {σ : DiffStructure I M} {τ : DiffStructure J N} {ρ : DiffStructure K P}
    {g : N → P} {f : M → N} {x : M} (hg : SmoothAt τ ρ g (f x)) (hf : SmoothAt σ τ f x) :
    SmoothAt σ ρ (g ∘ f) x := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := ρ.chartedSpace
  exact ContMDiffAt.comp (I' := J) x hg hf

theorem SmoothAt.congr {σ : DiffStructure I M} {τ : DiffStructure J N} {f g : M → N} {x : M}
    (h : SmoothAt σ τ f x) (e : g =ᶠ[𝓝 x] f) : SmoothAt σ τ g x := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact ContMDiffAt.congr_of_eventuallyEq (I := I) (I' := J) h e

theorem smooth_iff_smoothAt {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N} :
    σ.Smooth τ f ↔ ∀ x, SmoothAt σ τ f x := Iff.rfl

end Smooth

section Ofc

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
  [TopologicalSpace N]

theorem smoothAt_iff_of_mem_atlas {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    {x : M} {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'} (he : e ∈ σ.atlas)
    (he' : e' ∈ τ.atlas) (hx : x ∈ e.source) (hy : f x ∈ e'.source) :
    SmoothAt σ τ f x ↔ ContinuousAt f x ∧
      ContDiffWithinAt ℝ ∞ (e'.extend J ∘ f ∘ (e.extend I).symm) (range I) (e.extend I x) := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  exact contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    (IsManifold.subset_maximalAtlas he') hx hy

variable [ChartedSpace H M] [IsManifold I ∞ M] [ChartedSpace H' N] [IsManifold J ∞ N]

theorem smoothAt_ofChartedSpace_iff (f : M → N) (x : M) :
    SmoothAt (DiffStructure.ofChartedSpace I M) (DiffStructure.ofChartedSpace J N) f x ↔
      ContMDiffAt I J ∞ f x := by
  have hm : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hm' : chartAt H' (f x) ∈ IsManifold.maximalAtlas J ∞ N :=
    IsManifold.chart_mem_maximalAtlas (f x)
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hy : f x ∈ (chartAt H' (f x)).source := mem_chart_source H' (f x)
  exact (smoothAt_iff_of_mem_atlas (σ := DiffStructure.ofChartedSpace I M)
    (τ := DiffStructure.ofChartedSpace J N) hm hm' hx hy).trans
      (contMDiffAt_iff_of_mem_maximalAtlas hm hm' hx hy).symm

end Ofc

section Mixed

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
  [TopologicalSpace N]

theorem smoothAt_ofChartedSpace_right [ChartedSpace H' N] [IsManifold J ∞ N]
    (σ : DiffStructure I M) (f : M → N) (x : M) :
    SmoothAt σ (DiffStructure.ofChartedSpace J N) f x ↔
      (letI := σ.chartedSpace; ContMDiffAt I J ∞ f x) := by
  obtain ⟨e, he, hx⟩ := σ.cover x
  have hm' : chartAt H' (f x) ∈ IsManifold.maximalAtlas J ∞ N :=
    IsManifold.chart_mem_maximalAtlas (f x)
  have hy : f x ∈ (chartAt H' (f x)).source := mem_chart_source H' (f x)
  refine (smoothAt_iff_of_mem_atlas (σ := σ) (τ := DiffStructure.ofChartedSpace J N) he hm' hx
    hy).trans ?_
  let _ := σ.chartedSpace
  have := σ.isManifold
  exact (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hm' hx hy).symm

theorem smoothAt_ofChartedSpace_left [ChartedSpace H M] [IsManifold I ∞ M]
    (τ : DiffStructure J N) (f : M → N) (x : M) :
    SmoothAt (DiffStructure.ofChartedSpace I M) τ f x ↔
      (letI := τ.chartedSpace; ContMDiffAt I J ∞ f x) := by
  obtain ⟨e', he', hy⟩ := τ.cover (f x)
  have hm : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  refine (smoothAt_iff_of_mem_atlas (σ := DiffStructure.ofChartedSpace I M) (τ := τ) hm he' hx
    hy).trans ?_
  let _ := τ.chartedSpace
  have := τ.isManifold
  exact (contMDiffAt_iff_of_mem_maximalAtlas hm (IsManifold.subset_maximalAtlas he') hx hy).symm

theorem mem_boundary_iff_atlas {M : ℕ} {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace M) V] [IsManifold (manifoldModel M) ∞ V] (hM : 0 < M)
    {e : OpenPartialHomeomorph V (ManifoldHalfSpace M)}
    (he : e ∈ atlas (ManifoldHalfSpace M) V) {y : V} (hy : y ∈ e.source) :
    y ∈ (manifoldModel M).boundary V ↔ (e y).1 ⟨0, hM⟩ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  change y ∈ (manifoldModel (m + 1)).boundary V ↔ (e y).1 0 = 0
  have h := (manifoldModel (m + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hy
  change (manifoldModel (m + 1)).IsBoundaryPoint y ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h]
  have hz : e.extend (manifoldModel (m + 1)) y ∈ range (manifoldModel (m + 1)) := mem_range_self _
  change e.extend (manifoldModel (m + 1)) y ∉ interior (e.extend (manifoldModel (m + 1))).target ↔
    e.extend (manifoldModel (m + 1)) y 0 = 0
  have hmem : e.extend (manifoldModel (m + 1)) y ∈ (e.extend (manifoldModel (m + 1))).target :=
    (e.extend (manifoldModel (m + 1))).map_source (by rwa [e.extend_source])
  have htar : e.extend (manifoldModel (m + 1)) y ∈
      interior (e.extend (manifoldModel (m + 1))).target ↔
        e.extend (manifoldModel (m + 1)) y ∈ interior (range (manifoldModel (m + 1))) := by
    refine ⟨fun h => interior_mono e.extend_target_subset_range h, fun h => ?_⟩
    rw [mem_interior_iff_mem_nhds] at h ⊢
    have hn := e.extend_target_mem_nhdsWithin (I := manifoldModel (m + 1)) hy
    rwa [nhdsWithin_eq_nhds.2 h] at hn
  rw [htar]
  have hf : e.extend (manifoldModel (m + 1)) y ∈ frontier (range (manifoldModel (m + 1))) ↔
      e.extend (manifoldModel (m + 1)) y ∉ interior (range (manifoldModel (m + 1))) :=
    ⟨fun h => h.2, fun h => ⟨subset_closure hz, h⟩⟩
  rw [← hf, _root_.Novikov.WallSurgery.Normal.frontier_range_manifoldModel_succ]
  rfl

end Mixed

section Charts

variable {k n : ℕ}

def modelRadius (k : ℕ) : ℝ := 2 * k + 2

theorem modelRadius_pos (k : ℕ) : 0 < modelRadius k := by
  unfold modelRadius
  positivity

def discPoint (v : EuclideanSpace ℝ (Fin k)) : Disc k :=
  ⟨(max 1 ‖v‖)⁻¹ • v, mem_closedBall_zero_iff.2 (by
    have h : (0 : ℝ) < max 1 ‖v‖ := lt_max_of_lt_left one_pos
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _)⟩

theorem discPoint_of_le {v : EuclideanSpace ℝ (Fin k)} (h : ‖v‖ ≤ 1) :
    (discPoint v : EuclideanSpace ℝ (Fin k)) = v := by
  simp [discPoint, max_eq_left h]

theorem continuous_discPoint : Continuous (discPoint (k := k)) :=
  Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀
    fun _ => (lt_max_of_lt_left one_pos).ne').smul continuous_id) _

theorem norm_coe_disc_le (v : Disc k) : ‖(v : EuclideanSpace ℝ (Fin k))‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 v.2

def modelMap (z : TorusCover k n) : Target k n :=
  (discPoint ((modelRadius k)⁻¹ • WithLp.toLp 2 z.1), torusMk z.2)

def modelDomain (k n : ℕ) : Set (TorusCover k n) := {z | ‖WithLp.toLp 2 z.1‖ < modelRadius k}

theorem norm_scaled_lt {z : Fin k → ℝ} (h : ‖WithLp.toLp 2 z‖ < modelRadius k) :
    ‖(modelRadius k)⁻¹ • WithLp.toLp 2 z‖ < 1 := by
  have hR := modelRadius_pos k
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR, mul_one]

def discChart (k : ℕ) : OpenPartialHomeomorph (Fin k → ℝ) (Disc k) where
  toFun w := discPoint ((modelRadius k)⁻¹ • WithLp.toLp 2 w)
  invFun v := WithLp.ofLp (modelRadius k • (v : EuclideanSpace ℝ (Fin k)))
  source := {w | ‖WithLp.toLp 2 w‖ < modelRadius k}
  target := {v | ‖(v : EuclideanSpace ℝ (Fin k))‖ < 1}
  map_source' := fun w (hw : ‖WithLp.toLp 2 w‖ < modelRadius k) =>
    show ‖(discPoint ((modelRadius k)⁻¹ • WithLp.toLp 2 w)).1‖ < 1 from
      (congrArg norm (discPoint_of_le (norm_scaled_lt (k := k) hw).le)).trans_lt
        (norm_scaled_lt (k := k) hw)
  map_target' v hv := by
    have hR := modelRadius_pos k
    change ‖modelRadius k • (v : EuclideanSpace ℝ (Fin k))‖ < modelRadius k
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hv
  left_inv' w hw := by
    have h := norm_scaled_lt hw
    change WithLp.ofLp (modelRadius k • (discPoint ((modelRadius k)⁻¹ • WithLp.toLp 2 w)).1) = w
    rw [discPoint_of_le h.le, smul_inv_smul₀ (modelRadius_pos k).ne']
  right_inv' v _ := by
    refine Subtype.ext ?_
    change (discPoint ((modelRadius k)⁻¹ • (modelRadius k • (v : EuclideanSpace ℝ (Fin k))))).1 = v
    rw [inv_smul_smul₀ (modelRadius_pos k).ne', discPoint_of_le (norm_coe_disc_le v)]
  open_source := isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))) continuous_const
  open_target := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  continuousOn_toFun := ((continuous_discPoint (k := k)).comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).const_smul (modelRadius k)⁻¹)).continuousOn
  continuousOn_invFun := ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).comp
    ((continuous_subtype_val (p := fun v => v ∈ closedBall
      (0 : EuclideanSpace ℝ (Fin k)) 1)).const_smul (modelRadius k))).continuousOn

def torusChart (a : Fin n → ℝ) : OpenPartialHomeomorph (Fin n → ℝ) (Torus n) :=
  OpenPartialHomeomorph.pi fun i => AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)

def intParam (a : Fin n → ℝ) : OpenPartialHomeomorph (TorusCover k n) (Target k n) :=
  (discChart k).prod (torusChart a)

theorem mem_intParam_source {a : Fin n → ℝ} {z : TorusCover k n} :
    z ∈ (intParam a).source ↔ z ∈ modelDomain k n ∧ ∀ i, z.2 i ∈ Ioo (a i) (a i + 1) := by
  simp [intParam, torusChart, discChart, modelDomain, Set.mem_pi]

theorem mem_intParam_target {a : Fin n → ℝ} {p : Target k n} :
    p ∈ (intParam a).target ↔ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ < 1 ∧
      ∀ i, p.2 i ≠ (a i : AddCircle (1 : ℝ)) := by
  simp [intParam, torusChart, discChart, Set.mem_pi]

def sphereOf (u₀ : HandleSphere k) (v : EuclideanSpace ℝ (Fin k)) : HandleSphere k :=
  if h : v = 0 then u₀ else ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem coe_sphereOf (u₀ : HandleSphere k) {v : EuclideanSpace ℝ (Fin k)} (h : v ≠ 0) :
    (sphereOf u₀ v : EuclideanSpace ℝ (Fin k)) = ‖v‖⁻¹ • v := by
  simp [sphereOf, h]

theorem norm_coe_sphere (u : HandleSphere k) : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 u.2

theorem norm_collarPoint (a : HandleSphere k × (Fin n → ℝ) × unitInterval) :
    ‖((collarPoint a : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ = 1 - (a.2.2 : ℝ) / 2 := by
  have h₁ : (a.2.2 : ℝ) ≤ 1 := a.2.2.2.2
  change ‖(1 - (a.2.2 : ℝ) / 2) • (a.1 : EuclideanSpace ℝ (Fin k))‖ = _
  rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg (by linarith)]

theorem continuous_collarPoint :
    Continuous (collarPoint : HandleSphere k × (Fin n → ℝ) × unitInterval → Target k n) := by
  refine (Continuous.subtype_mk ?_ _).prodMk ((continuous_torusMk n).comp
    (continuous_fst.comp continuous_snd))
  exact (continuous_const.sub ((continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd)).div_const 2)).smul
      (continuous_subtype_val.comp continuous_fst)

theorem collarPoint_eq_iff (a b : HandleSphere k × (Fin n → ℝ) × unitInterval) :
    (collarPoint a : Target k n) = collarPoint b ↔
      a.1 = b.1 ∧ torusMk a.2.1 = torusMk b.2.1 ∧ a.2.2 = b.2.2 := by
  constructor
  · intro h
    have hv : (1 - (a.2.2 : ℝ) / 2) • (a.1 : EuclideanSpace ℝ (Fin k)) =
        (1 - (b.2.2 : ℝ) / 2) • (b.1 : EuclideanSpace ℝ (Fin k)) :=
      congrArg (fun p : Target k n => (p.1 : EuclideanSpace ℝ (Fin k))) h
    have hn : (1 - (a.2.2 : ℝ) / 2) = 1 - (b.2.2 : ℝ) / 2 := by
      rw [← norm_collarPoint (n := n) a, ← norm_collarPoint (n := n) b, h]
    have hs : a.2.2 = b.2.2 := Subtype.ext (by linarith)
    have h₁ : (a.2.2 : ℝ) ≤ 1 := a.2.2.2.2
    rw [hn] at hv
    refine ⟨Subtype.ext (smul_right_injective _ ?_ hv),
      congrArg (fun p : Target k n => p.2) h, hs⟩
    have h₂ : (b.2.2 : ℝ) ≤ 1 := b.2.2.2.2
    exact (by linarith : (0 : ℝ) < 1 - (b.2.2 : ℝ) / 2).ne'
  · rintro ⟨h₁, h₂, h₃⟩
    refine Prod.ext (Subtype.ext ?_) h₂
    change (1 - (a.2.2 : ℝ) / 2) • (a.1 : EuclideanSpace ℝ (Fin k)) =
      (1 - (b.2.2 : ℝ) / 2) • (b.1 : EuclideanSpace ℝ (Fin k))
    rw [h₁, h₃]

def colParam (a : Fin n → ℝ) (u₀ : HandleSphere k) :
    OpenPartialHomeomorph (HandleSphere k × (Fin n → ℝ) × unitInterval) (Target k n) where
  toFun := collarPoint
  invFun p := (sphereOf u₀ p.1, (torusChart a).symm p.2,
    projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖)))
  source := {x | (x.2.2 : ℝ) < 1 ∧ x.2.1 ∈ (torusChart a).source}
  target := {p | 1 / 2 < ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ∧ p.2 ∈ (torusChart a).target}
  map_source' x hx := by
    refine ⟨?_, (torusChart a).map_source hx.2⟩
    rw [norm_collarPoint]
    have := hx.1
    linarith
  map_target' p hp := by
    have h₁ : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := norm_coe_disc_le p.1
    have h₂ := hp.1
    refine ⟨?_, (torusChart a).map_target hp.2⟩
    change (projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖)) : ℝ) < 1
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    change 2 * (1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖) < 1
    linarith
  left_inv' x hx := by
    have hs₀ : (0 : ℝ) ≤ x.2.2 := x.2.2.2.1
    have hs₁ : (x.2.2 : ℝ) ≤ 1 := x.2.2.2.2
    have hc : (0 : ℝ) < 1 - (x.2.2 : ℝ) / 2 := by linarith
    have hn := norm_collarPoint (n := n) x
    have hv : ((collarPoint x : Target k n).1 : EuclideanSpace ℝ (Fin k)) =
        (1 - (x.2.2 : ℝ) / 2) • (x.1 : EuclideanSpace ℝ (Fin k)) := rfl
    have hne : ((collarPoint x : Target k n).1 : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
      rw [← norm_pos_iff, hn]
      exact hc
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ((torusChart a).left_inv hx.2) (Subtype.ext ?_))
    · change (sphereOf u₀ _ : EuclideanSpace ℝ (Fin k)) = x.1
      rw [coe_sphereOf u₀ hne, hn, hv, inv_smul_smul₀ hc.ne']
    · change (projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖((collarPoint x : Target k n).1 :
        EuclideanSpace ℝ (Fin k))‖)) : ℝ) = x.2.2
      rw [hn, show 2 * (1 - (1 - (x.2.2 : ℝ) / 2)) = x.2.2 by ring,
        projIcc_of_mem zero_le_one x.2.2.2]
  right_inv' p hp := by
    have h₁ : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := norm_coe_disc_le p.1
    have h₂ := hp.1
    have hne : (p.1 : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
      rw [← norm_pos_iff]
      linarith
    refine Prod.ext (Subtype.ext ?_) ((torusChart a).right_inv hp.2)
    change (1 - (projIcc (0 : ℝ) 1 zero_le_one
      (2 * (1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖)) : ℝ) / 2) •
        (sphereOf u₀ p.1 : EuclideanSpace ℝ (Fin k)) = p.1
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩, coe_sphereOf u₀ hne]
    change (1 - 2 * (1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖) / 2) • _ = _
    rw [show 1 - 2 * (1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖) / 2 =
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ by ring, smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]
  open_source := (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    continuous_const).inter ((torusChart a).open_source.preimage
      (continuous_fst.comp continuous_snd))
  open_target := (isOpen_lt continuous_const (continuous_norm.comp
    (continuous_subtype_val.comp continuous_fst))).inter
      ((torusChart a).open_target.preimage continuous_snd)
  continuousOn_toFun := continuous_collarPoint.continuousOn
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hne : ∀ p : {p : Target k n | 1 / 2 < ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ∧
          p.2 ∈ (torusChart a).target}, (p.1.1 : EuclideanSpace ℝ (Fin k)) ≠ 0 := fun p => by
        rw [← norm_pos_iff]
        exact lt_trans (by norm_num) p.2.1
      have hc : Continuous fun p : {p : Target k n | 1 / 2 < ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ∧
          p.2 ∈ (torusChart a).target} => (p.1.1 : EuclideanSpace ℝ (Fin k)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      refine continuous_induced_rng.2 (((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul
        hc).congr fun p => ?_)
      exact (coe_sphereOf u₀ (hne p)).symm
    · exact (torusChart a).continuousOn_symm.comp continuousOn_snd fun p hp => hp.2
    · exact (continuous_projIcc.comp (continuous_const.mul (continuous_const.sub
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))))).continuousOn

def halfEmbed {m : ℕ} (h : 0 < m) : OpenPartialHomeomorph (Fin m → ℝ) (ManifoldHalfSpace m) where
  toFun w := ⟨Function.update w ⟨0, h⟩ (Real.exp (w ⟨0, h⟩)), fun i hi => by
    obtain rfl : i = ⟨0, h⟩ := Fin.ext hi
    rw [Function.update_self]
    exact (Real.exp_pos _).le⟩
  invFun y := Function.update y.1 ⟨0, h⟩ (Real.log (y.1 ⟨0, h⟩))
  source := univ
  target := {y | 0 < y.1 ⟨0, h⟩}
  map_source' w _ := by
    change 0 < Function.update w ⟨0, h⟩ (Real.exp (w ⟨0, h⟩)) ⟨0, h⟩
    rw [Function.update_self]
    exact Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' w _ := by
    change Function.update (Function.update w ⟨0, h⟩ (Real.exp (w ⟨0, h⟩))) ⟨0, h⟩
      (Real.log (Function.update w ⟨0, h⟩ (Real.exp (w ⟨0, h⟩)) ⟨0, h⟩)) = w
    rw [Function.update_self, Real.log_exp, Function.update_idem, Function.update_eq_self]
  right_inv' y hy := by
    refine Subtype.ext ?_
    change Function.update (Function.update y.1 ⟨0, h⟩ (Real.log (y.1 ⟨0, h⟩))) ⟨0, h⟩
      (Real.exp (Function.update y.1 ⟨0, h⟩ (Real.log (y.1 ⟨0, h⟩)) ⟨0, h⟩)) = y.1
    rw [Function.update_self, Real.exp_log hy, Function.update_idem, Function.update_eq_self]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)
  continuousOn_toFun := (Continuous.subtype_mk (continuous_id.update _
    (Real.continuous_exp.comp (continuous_apply _))) _).continuousOn
  continuousOn_invFun := by
    refine continuousOn_pi.2 fun i => ?_
    by_cases hi : i = ⟨0, h⟩
    · subst hi
      simp only [Function.update_self]
      exact ((continuous_apply _).comp continuous_subtype_val).continuousOn.log fun y hy => hy.ne'
    · simp only [Function.update_of_ne hi]
      exact ((continuous_apply _).comp continuous_subtype_val).continuousOn

theorem contMDiff_halfEmbed {m : ℕ} (h : 0 < m) :
    ContMDiff 𝓘(ℝ, Fin m → ℝ) (manifoldModel m) ∞ (halfEmbed h) := by
  intro w
  refine contMDiffAt_iff_target.2 ⟨((halfEmbed h).continuousAt (mem_univ w)), ?_⟩
  change ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞
    (fun v => Function.update v ⟨0, h⟩ (Real.exp (v ⟨0, h⟩))) w
  refine (contDiffAt_pi.2 fun i => ?_).contMDiffAt
  by_cases hi : i = ⟨0, h⟩
  · subst hi
    simp only [Function.update_self]
    exact Real.contDiff_exp.contDiffAt.comp w (contDiff_pi.1 contDiff_id _).contDiffAt
  · simp only [Function.update_of_ne hi]
    exact (contDiff_pi.1 contDiff_id _).contDiffAt

theorem contMDiffOn_halfEmbed_symm {m : ℕ} (h : 0 < m) :
    ContMDiffOn (manifoldModel m) 𝓘(ℝ, Fin m → ℝ) ∞ (halfEmbed h).symm (halfEmbed h).target := by
  have hg : ContDiffOn ℝ ∞ (fun v : Fin m → ℝ => Function.update v ⟨0, h⟩ (Real.log (v ⟨0, h⟩)))
      {v | 0 < v ⟨0, h⟩} := by
    refine contDiffOn_pi.2 fun i => ?_
    by_cases hi : i = ⟨0, h⟩
    · subst hi
      simp only [Function.update_self]
      exact (contDiff_pi.1 contDiff_id _).contDiffOn.log fun v hv => hv.ne'
    · simp only [Function.update_of_ne hi]
      exact (contDiff_pi.1 contDiff_id _).contDiffOn
  exact (ContDiffOn.contMDiffOn hg).comp (manifoldModel m).contMDiff.contMDiffOn fun y hy => hy

def collarLinear (hk : 0 < k) (n : ℕ) :
    (EuclideanSpace ℝ (Fin (k - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Fin (k + n) → ℝ) :=
  have hd : k + n = k - 1 + n + 1 := by omega
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => Fin.cons (α := fun _ => ℝ) (x.2.2 0)
        (Fin.append (WithLp.ofLp x.1) x.2.1) (Fin.cast hd i)
      map_add' := fun x y => by
        funext i
        change _ = Fin.cons (α := fun _ => ℝ) _ _ _ + Fin.cons (α := fun _ => ℝ) _ _ _
        induction Fin.cast hd i using Fin.cases with
        | zero => simp
        | succ j => induction j using Fin.addCases <;> simp
      map_smul' := fun c x => by
        funext i
        change _ = c * Fin.cons (α := fun _ => ℝ) _ _ _
        induction Fin.cast hd i using Fin.cases with
        | zero => simp
        | succ j => induction j using Fin.addCases <;> simp
      invFun := fun w =>
        (WithLp.toLp 2 fun j => w (Fin.cast hd.symm (Fin.castAdd n j).succ),
          fun j => w (Fin.cast hd.symm (Fin.natAdd (k - 1) j).succ),
          WithLp.toLp 2 fun _ => w (Fin.cast hd.symm 0))
      left_inv := fun x => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext j
          simp
        · funext j
          simp
        · ext j
          fin_cases j
          simp
      right_inv := fun w => by
        funext i
        obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast hd.symm j := ⟨Fin.cast hd i, by ext; rfl⟩
        change Fin.cons (α := fun _ => ℝ) _ _ (Fin.cast hd (Fin.cast hd.symm j)) = _
        rw [show Fin.cast hd (Fin.cast hd.symm j) = j by ext; rfl]
        induction j using Fin.cases with
        | zero => simp
        | succ j => induction j using Fin.addCases <;> simp }

theorem collarLinear_zero (hk : 0 < k) (x) (h : 0 < k + n) :
    collarLinear hk n x ⟨0, h⟩ = x.2.2 0 := by
  have hd : k + n = k - 1 + n + 1 := by omega
  change Fin.cons (α := fun _ => ℝ) (x.2.2 0) (Fin.append (WithLp.ofLp x.1) x.2.1)
    (Fin.cast hd ⟨0, h⟩) = x.2.2 0
  rw [show Fin.cast hd ⟨0, h⟩ = 0 by ext; rfl, Fin.cons_zero]

def collarBase (hk : 0 < k) (n : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) ≃ₜ
      ManifoldHalfSpace (k + n) where
  toFun x := ⟨collarLinear hk n (x.1, x.2.1, x.2.2.1), fun i hi => by
    have h : 0 < k + n := by omega
    obtain rfl : i = ⟨0, h⟩ := Fin.ext hi
    rw [collarLinear_zero hk _ h]
    exact x.2.2.2⟩
  invFun y := (((collarLinear hk n).symm y.1).1, ((collarLinear hk n).symm y.1).2.1,
    ⟨((collarLinear hk n).symm y.1).2.2, by
      have h : 0 < k + n := by omega
      have := collarLinear_zero (n := n) hk ((collarLinear hk n).symm y.1) h
      rw [(collarLinear hk n).apply_symm_apply] at this
      rw [← this]
      exact y.2 _ rfl⟩)
  left_inv x := by
    have h := (collarLinear hk n).symm_apply_apply (x.1, x.2.1, x.2.2.1)
    refine Prod.ext (congrArg (fun q => q.1) h) (Prod.ext (congrArg (fun q => q.2.1) h)
      (Subtype.ext (congrArg (fun q => q.2.2) h)))
  right_inv y := Subtype.ext ((collarLinear hk n).apply_symm_apply y.1)
  continuous_toFun := Continuous.subtype_mk ((collarLinear hk n).continuous.comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))) _
  continuous_invFun := by
    have h : Continuous fun y : ManifoldHalfSpace (k + n) => (collarLinear hk n).symm y.1 :=
      (collarLinear hk n).symm.continuous.comp continuous_subtype_val
    exact (continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp h)).prodMk
      (Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp h)) _))

def collarEquiv (hk : 0 < k) (n : ℕ) :
    DiffStructure.ModelEquiv (collarModel k n) (manifoldModel (k + n)) where
  base := collarBase hk n
  linear := collarLinear hk n
  comm _ := rfl

theorem pos_of_handleSphere (u : HandleSphere k) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact isEmptyElim u
  · exact h

theorem contMDiffAt_sphereOf (u₀ : HandleSphere k) {v : EuclideanSpace ℝ (Fin k)} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 (k - 1)) ∞ (sphereOf u₀) v := by
  cases k with
  | zero => exact isEmptyElim u₀
  | succ p =>
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let U : Opens (EuclideanSpace ℝ (Fin (p + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    let f : U → EuclideanSpace ℝ (Fin (p + 1)) := fun w => ‖(w : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ •
      (w : EuclideanSpace ℝ (Fin (p + 1)))
    have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1))) ∞ f := by
      intro w
      have h : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (p + 1)) => ‖x‖⁻¹ • x) w.1 :=
        ((contDiffAt_norm ℝ w.2).inv (norm_ne_zero_iff.2 w.2)).smul contDiffAt_id
      exact contMDiffAt_subtype_iff.2 h.contMDiffAt
    have hf' : ∀ w : U, f w ∈ sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 := fun w => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)]
    have h := (hf.codRestrict_sphere (n := p) hf') ⟨v, hv⟩
    refine contMDiffAt_subtype_iff (U := U) (x := ⟨v, hv⟩).1 (h.congr_of_eventuallyEq ?_)
    refine Eventually.of_forall fun w => Subtype.ext ?_
    exact coe_sphereOf u₀ w.2

end Charts

section Model

variable {k n : ℕ}

theorem torusMk_eq_iff (s t : Fin n → ℝ) :
    torusMk s = torusMk t ↔ ∀ i, ∃ m : ℤ, s i = t i + m := by
  refine funext_iff.trans (forall_congr' fun i => ?_)
  change (s i : AddCircle (1 : ℝ)) = (t i : AddCircle (1 : ℝ)) ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun m => ?_
  rw [zsmul_one]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem torusMk_add_intCast (t : Fin n → ℝ) (a : Fin n → ℤ) :
    torusMk (t + fun i => (a i : ℝ)) = torusMk t :=
  (torusMk_eq_iff _ _).2 fun i => ⟨a i, rfl⟩

theorem exists_eventually_eq_add_intCast {X : Type*} [TopologicalSpace X] {f g : X → Fin n → ℝ}
    {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, torusMk (f y) = torusMk (g y)) :
    ∃ a : Fin n → ℤ, ∀ᶠ y in 𝓝 x, f y = g y + fun i => (a i : ℝ) := by
  choose a ha using (torusMk_eq_iff _ _).1 h.self_of_nhds
  refine ⟨a, ?_⟩
  have hc : ∀ i, ∀ᶠ y in 𝓝 x, |f y i - g y i - a i| < 1 := fun i => by
    have hd : ContinuousAt (fun y => f y i - g y i - a i) x :=
      (((continuous_apply i).continuousAt.comp hf).sub
        ((continuous_apply i).continuousAt.comp hg)).sub continuousAt_const
    have h0 : |f x i - g x i - a i| < 1 := by
      rw [ha i]
      simp
    exact hd.abs.eventually_lt_const h0
  filter_upwards [h, eventually_all.2 hc] with y hy hy'
  funext i
  obtain ⟨m, hm⟩ := (torusMk_eq_iff _ _).1 hy i
  have h1 : |((m - a i : ℤ) : ℝ)| < 1 := by
    have := hy' i
    rw [hm] at this
    push_cast
    convert this using 2
    ring
  have h2 : m - a i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [Pi.add_apply, hm, show m = a i by omega]

theorem contMDiff_coe_handleSphere (k : ℕ) :
    ContMDiff (𝓡 (k - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun u : HandleSphere k => (u : EuclideanSpace ℝ (Fin k))) := by
  cases k with
  | zero => exact fun u => isEmptyElim u
  | succ p =>
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact contMDiff_coe_sphere (n := p)

theorem contMDiffOn_trans_of_mem_maximalAtlas {E F H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {c : OpenPartialHomeomorph X E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (g : OpenPartialHomeomorph E H)
    (hg : ContMDiff 𝓘(ℝ, E) J ∞ g) (hg' : ContMDiffOn J 𝓘(ℝ, E) ∞ g.symm g.target) :
    ContMDiffOn 𝓘(ℝ, E) J ∞ (c.trans g) (c.trans g).source ∧
      ContMDiffOn J 𝓘(ℝ, E) ∞ (c.trans g).symm (c.trans g).target := by
  have h₁ := contMDiffOn_of_mem_maximalAtlas hc
  have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hc
  exact ⟨hg.comp_contMDiffOn (h₁.mono fun y hy => hy.1),
    h₂.comp (hg'.mono fun y hy => hy.1) fun y hy => hy.2⟩

end Model

section Equivalences

variable {k n : ℕ}

theorem isLocalDiffeomorphAt_congr {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) (h : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J ∞ g x := by
  set Φ := hf.localInverse.symm with hΦ
  have hx : x ∈ Φ.source := hf.localInverse_mem_target
  have heq : ∀ y ∈ Φ.source, Φ y = f y := fun y hy => by
    have h₁ : hf.localInverse (Φ y) = y := hf.localInverse.toPartialEquiv.right_inv hy
    have h₂ := hf.localInverse_eqOn_right (hf.localInverse.toPartialEquiv.map_target hy)
    change f (hf.localInverse (Φ y)) = Φ y at h₂
    rw [h₁] at h₂
    exact h₂.symm
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 h
  have hgf : ∀ y ∈ Φ.source ∩ U, g y = Φ y := fun y hy =>
    (hU hy.2 : g y = f y).trans (heq y hy.1).symm
  set ψ := Φ.toOpenPartialHomeomorph.restrOpen U hUo with hψ
  let Ψ : PartialDiffeomorph I J M N ∞ :=
    { toFun := g
      invFun := ψ.symm
      source := ψ.source
      target := ψ.target
      map_source' := fun y hy => (hgf y hy).symm ▸ ψ.map_source hy
      map_target' := fun y hy => ψ.map_target hy
      left_inv' := fun y hy => by rw [hgf y hy]; exact ψ.left_inv hy
      right_inv' := fun y hy => (hgf _ (ψ.map_target hy)).trans (ψ.right_inv hy)
      open_source := ψ.open_source
      open_target := ψ.open_target
      contMDiffOn_toFun := (Φ.contMDiffOn_toFun.mono fun y (hy : y ∈ ψ.source) => hy.1).congr
        fun y hy => hgf y hy
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono fun y (hy : y ∈ ψ.target) => hy.1 }
  exact Ψ.isLocalDiffeomorphAt I J ∞ ⟨hx, hxU⟩

theorem isLocalDiffeomorphAt_homeomorph {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] (h : M ≃ₜ N)
    (h₁ : ContMDiff I J ∞ h) (h₂ : ContMDiff J I ∞ h.symm) (x : M) :
    IsLocalDiffeomorphAt I J ∞ h x :=
  Diffeomorph.isLocalDiffeomorph
    { toEquiv := h.toEquiv
      contMDiff_toFun := h₁
      contMDiff_invFun := h₂ } x

theorem norm_eq_of_collar {y : StructureRep k n} {a : collarDomain k n ⊤} :
    1 / 2 < ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖ := by
  have h₁ : (a.1.2.2 : ℝ) < 1 := a.2.2
  rw [y.collar.map_toFun, norm_collarPoint]
  linarith

theorem mem_collarImage_of_lt {z : Target k n}
    (h : 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖) : z ∈ collarImage k n ⊤ := by
  have h0 : (z.1 : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
    rw [← norm_pos_iff]
    linarith
  refine ⟨⟨‖(z.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (z.1 : EuclideanSpace ℝ (Fin k)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]⟩, trivial,
    ‖(z.1 : EuclideanSpace ℝ (Fin k))‖, ⟨h, norm_coe_disc_le z.1⟩, ?_⟩
  exact (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) _).symm

theorem exists_collar_eq (y : StructureRep k n) {q : y.manifold}
    (h : 1 / 2 < ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖) : ∃ a, y.collar.toFun a = q := by
  have : q ∈ range y.collar.toFun := by
    rw [y.collar.range_toFun]
    exact mem_collarImage_of_lt h
  exact this

theorem collar_eq_of_collarPoint_eq (y : StructureRep k n) {a b : collarDomain k n ⊤}
    (h : (collarPoint a.1 : Target k n) = collarPoint b.1) : y.collar.toFun a = y.collar.toFun b :=
  (y.collar.eq_iff a b).2 ((collarPoint_eq_iff a.1 b.1).1 h)

theorem collar_norm_of_mem_range {y : StructureRep k n} {p : y.manifold}
    (hp : p ∈ range y.collar.toFun) :
    1 / 2 < ‖((y.map p).1 : EuclideanSpace ℝ (Fin k))‖ := by
  obtain ⟨a, rfl⟩ := hp
  exact norm_eq_of_collar

theorem sEquiv_of_map_eq {y y' : StructureRep k n}
    (G : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold)
    (h : ∀ q, y'.map (G q) = y.map q) : SEquiv y y' := by
  refine ⟨G, fun a _ => ?_, ?_⟩
  · have h₁ : y'.map (G (y.collar.toFun a)) = collarPoint a.1 :=
      (h _).trans (y.collar.map_toFun a)
    have h₂ : 1 / 2 < ‖((y'.map (G (y.collar.toFun a))).1 : EuclideanSpace ℝ (Fin k))‖ := by
      rw [h₁, ← y.collar.map_toFun]
      exact norm_eq_of_collar
    obtain ⟨b, hb⟩ := exists_collar_eq y' h₂
    have h₃ : (collarPoint b.1 : Target k n) = collarPoint a.1 := by
      rw [← y'.collar.map_toFun, hb, h₁]
    rw [← hb]
    exact collar_eq_of_collarPoint_eq y' h₃
  · have e : y'.map.comp ⟨G, G.continuous⟩ = y.map := by
      ext1 q
      exact h q
    rw [e]
    exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩

theorem sEquiv_trans {y y' y'' : StructureRep k n} (h : SEquiv y y') (h' : SEquiv y' y'') :
    SEquiv y y'' := by
  obtain ⟨G, hG, ⟨H⟩⟩ := h
  obtain ⟨G', hG', ⟨H'⟩⟩ := h'
  refine ⟨G.trans G', fun a ha => ?_, ⟨?_⟩⟩
  · change G' (G (y.collar.toFun a)) = _
    rw [hG a ha, hG' a ha]
  have key : ∀ p ∈ y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2},
      G p ∈ y'.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2} := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, (hG a ha).symm⟩
  let K : ContinuousMap.HomotopyRel (y''.map.comp ⟨G.trans G', (G.trans G').continuous⟩)
      (y'.map.comp ⟨G, G.continuous⟩) (y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2}) :=
    { toFun := fun x => H' (x.1, G x.2)
      continuous_toFun := H'.continuous.comp (continuous_fst.prodMk
        (G.continuous.comp continuous_snd))
      map_zero_left := fun p => H'.apply_zero _
      map_one_left := fun p => H'.apply_one _
      prop' := fun t p hp => H'.prop' t (G p) (key p hp) }
  exact K.trans H

theorem eventually_eq_of_coverMap {X : Type*} [TopologicalSpace X] (l : Fin n → ℕ)
    (hl : ∀ i, l i ≠ 0) {f g : X → Target k n} {x : X} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝 x, coverMap l (f y) = coverMap l (g y))
    (h0 : f x = g x) : f =ᶠ[𝓝 x] g := by
  have hd : ∀ i, ∀ᶠ y in 𝓝 x, (f y).2 i = (g y).2 i := fun i => by
    set F : Set (AddCircle (1 : ℝ)) := {u | l i • u = 0} \ {0} with hF
    have hfin : F.Finite :=
      (AddCircle.finite_torsion (1 : ℝ) (Nat.pos_of_ne_zero (hl i))).sdiff
    have hc : ContinuousAt (fun y => (f y).2 i - (g y).2 i) x :=
      (((continuous_apply i).comp continuous_snd).continuousAt.comp hf).sub
        (((continuous_apply i).comp continuous_snd).continuousAt.comp hg)
    have h1 : ∀ᶠ y in 𝓝 x, (f y).2 i - (g y).2 i ∈ Fᶜ := by
      refine hc.preimage_mem_nhds (hfin.isClosed.isOpen_compl.mem_nhds ?_)
      rw [h0, sub_self]
      exact fun h => h.2 rfl
    filter_upwards [h, h1] with y hy hy'
    have h2 : l i • ((f y).2 i - (g y).2 i) = 0 := by
      rw [nsmul_sub, sub_eq_zero]
      exact congrFun (congrArg (fun p : Target k n => p.2) hy) i
    by_contra hne
    exact hy' ⟨h2, sub_ne_zero.2 hne⟩
  filter_upwards [h, eventually_all.2 hd] with y hy hy'
  exact Prod.ext (congrArg (fun p : Target k n => p.1) hy :) (funext hy')

theorem exists_diffeomorph_of_coverSquare {l : Fin n → ℕ} (hl : ∀ i, l i ≠ 0) {m : ℕ}
    {N A B : Type} [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace m) N]
    [TopologicalSpace A] [ChartedSpace (ManifoldHalfSpace m) A] [TopologicalSpace B]
    [ChartedSpace (ManifoldHalfSpace m) B] {f : N → Target k n} {pa : A → N} {pb : B → N}
    {fa : C(A, Target k n)} {fb : C(B, Target k n)} (ha : IsCoverSquare m l pa fa f)
    (hb : IsCoverSquare m l pb fb f) :
    ∃ D : A ≃ₘ⟮manifoldModel m, manifoldModel m⟯ B, ∀ q, pb (D q) = pa q ∧ fb (D q) = fa q := by
  have build : ∀ {A B : Type} [TopologicalSpace A] [ChartedSpace (ManifoldHalfSpace m) A]
      [TopologicalSpace B] [ChartedSpace (ManifoldHalfSpace m) B] (pa : A → N) (pb : B → N)
      (fa : C(A, Target k n)) (fb : C(B, Target k n)), IsCoverSquare m l pa fa f →
      IsCoverSquare m l pb fb f → ∃ G : A → B,
        (∀ q, pb (G q) = pa q ∧ fb (G q) = fa q) ∧
          IsLocalDiffeomorph (manifoldModel m) (manifoldModel m) ∞ G := by
    intro A B _ _ _ _ pa pb fa fb ha hb
    have hex : ∀ q, ∃ r, pb r = pa q ∧ fb r = fa q := fun q =>
      (hb.2.2 (pa q) (fa q) (ha.2.1 q)).exists
    choose G hG using hex
    refine ⟨G, hG, fun q => ?_⟩
    have hbG := hb.1 (G q)
    set σ := hbG.localInverse with hσ
    have hq : pa q = pb (G q) := (hG q).1.symm
    have hpa : ContinuousAt pa q := (ha.1 q).contMDiffAt.continuousAt
    have hσc : ContinuousAt σ (pa q) := by
      rw [hq]
      exact hbG.continuousAt_localInverse
    have hcomp : ContinuousAt (fun w => σ (pa w)) q := hσc.comp (f := pa) hpa
    have h0 : σ (pa q) = G q := by
      rw [hq]
      exact hbG.localInverse_left_inv hbG.localInverse_mem_target
    have hright : ∀ᶠ w in 𝓝 q, pb (σ (pa w)) = pa w := by
      have h1 : ∀ᶠ z in 𝓝 (pa q), pb (σ z) = z := by
        rw [hq]
        exact hbG.localInverse_eventuallyEq_right
      exact hpa.eventually h1
    have hev : ∀ᶠ w in 𝓝 q, fb (σ (pa w)) = fa w := by
      refine eventually_eq_of_coverMap l hl
        (f := fun w => fb (σ (pa w))) (g := fa) (fb.continuous.continuousAt.comp hcomp)
        fa.continuous.continuousAt ?_ ?_
      · filter_upwards [hright] with w hw
        rw [← hb.2.1, hw, ha.2.1]
      · rw [h0]
        exact (hG q).2
    have hGσ : G =ᶠ[𝓝 q] fun w => σ (pa w) := by
      filter_upwards [hright, hev] with w h1 h2
      exact (hb.2.2 (pa w) (fa w) (ha.2.1 w)).unique (hG w) ⟨h1, h2⟩
    refine isLocalDiffeomorphAt_congr ?_ hGσ
    have h2 : IsLocalDiffeomorphAt (manifoldModel m) (manifoldModel m) ∞ σ (pa q) := by
      rw [hq]
      exact hbG.localInverse_isLocalDiffeomorphAt
    exact IsLocalDiffeomorphAt.comp (K := manifoldModel m) (P := B) (ha.1 q) h2
  obtain ⟨G, hG, hGd⟩ := build pa pb fa fb ha hb
  obtain ⟨G', hG', hG'd⟩ := build pb pa fb fa hb ha
  have left : ∀ q, G' (G q) = q := fun q =>
    (ha.2.2 (pa q) (fa q) (ha.2.1 q)).unique
      ⟨(hG' _).1.trans (hG q).1, (hG' _).2.trans (hG q).2⟩ ⟨rfl, rfl⟩
  have right : ∀ q, G (G' q) = q := fun q =>
    (hb.2.2 (pb q) (fb q) (hb.2.1 q)).unique
      ⟨(hG _).1.trans (hG' q).1, (hG _).2.trans (hG' q).2⟩ ⟨rfl, rfl⟩
  exact ⟨{
    toFun := G
    invFun := G'
    left_inv := left
    right_inv := right
    contMDiff_toFun := hGd.contMDiff
    contMDiff_invFun := hG'd.contMDiff }, hG⟩

theorem sEquiv_of_isStructureCover {l : Fin n → ℕ} (hl : ∀ i, l i ≠ 0)
    {y y' y'' : StructureRep k n} (h' : IsStructureCover l y' y) (h'' : IsStructureCover l y'' y) :
    SEquiv y' y'' := by
  obtain ⟨p', hp'⟩ := h'
  obtain ⟨p'', hp''⟩ := h''
  obtain ⟨D, hD⟩ := exists_diffeomorph_of_coverSquare hl hp' hp''
  exact sEquiv_of_map_eq D fun q => (hD q).2

end Equivalences

section Classification

theorem eq_zero_of_forall_pow_nsmul {A : Type*} [AddCommGroup A] {m : ℕ} (hm : m ≠ 0) (x : A)
    (h : ∀ l : ℕ, l ≠ 0 → l ^ m • x = x) : x = 0 := by
  have h2 : (2 ^ m - 1) • x = 0 := by
    rw [sub_nsmul x Nat.one_le_two_pow, h 2 two_ne_zero, one_nsmul, add_neg_cancel]
  have hne : 2 ^ m - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow hm
    omega
  have hd : addOrderOf x ≠ 0 := fun h0 => by
    have := addOrderOf_dvd_of_nsmul_eq_zero h2
    rw [h0, zero_dvd_iff] at this
    exact hne this
  have h3 : addOrderOf x ^ m • x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.1 (dvd_pow_self _ hm)
  rw [← h _ hd, h3]

theorem isLocalDiffeomorphAt_comp₃ {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
    {W V X N : Type*} [TopologicalSpace W] [ChartedSpace H W] [TopologicalSpace V]
    [ChartedSpace H V] [TopologicalSpace X] [TopologicalSpace N] [ChartedSpace H'' N]
    (cX : ChartedSpace H' X) (f : W → V) (l : V → X) (g : X → N) {w : W}
    (hf : IsLocalDiffeomorphAt I I ∞ f w)
    (hl : letI := cX; IsLocalDiffeomorphAt I J ∞ l (f w))
    (hg : letI := cX; IsLocalDiffeomorphAt J K ∞ g (l (f w))) :
    IsLocalDiffeomorphAt I K ∞ (fun x => g (l (f x))) w := by
  let _ := cX
  exact IsLocalDiffeomorphAt.comp (K := K) (P := N)
    (IsLocalDiffeomorphAt.comp (K := J) (P := X) hf hl) hg

theorem sEquiv_refl {k n : ℕ} (y : StructureRep k n) : SEquiv y y :=
  sEquiv_of_map_eq (Diffeomorph.refl _ _ _) fun _ => rfl

end Classification

section Translation

variable {k n : ℕ}

theorem isLocalDiffeomorphAt_of_inverseOn {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [TopologicalSpace N] (σ : DiffStructure I M) (τ : DiffStructure J N)
    (f : M → N) (g : N → M) (U : Set M) (V : Set N) (hU : IsOpen U) (hV : IsOpen V)
    (hf : MapsTo f U V) (hg : MapsTo g V U) (hl : ∀ x ∈ U, g (f x) = x)
    (hr : ∀ y ∈ V, f (g y) = y) (h₁ : ∀ x ∈ U, SmoothAt σ τ f x)
    (h₂ : ∀ y ∈ V, SmoothAt τ σ g y) {x : M} (hx : x ∈ U) :
    letI := σ.chartedSpace
    letI := τ.chartedSpace
    IsLocalDiffeomorphAt I J ∞ f x := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let Φ : PartialDiffeomorph I J M N ∞ :=
    { toFun := f
      invFun := g
      source := U
      target := V
      map_source' := hf
      map_target' := hg
      left_inv' := hl
      right_inv' := hr
      open_source := hU
      open_target := hV
      contMDiffOn_toFun := fun x hx => (h₁ x hx : ContMDiffAt I J ∞ f x).contMDiffWithinAt
      contMDiffOn_invFun := fun y hy => (h₂ y hy : ContMDiffAt J I ∞ g y).contMDiffWithinAt }
  exact Φ.isLocalDiffeomorphAt I J ∞ hx

theorem contMDiff_of_isLocalDiffeomorph_inverse {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : IsLocalDiffeomorph I J ∞ f) (g : N → M) (hl : ∀ x, g (f x) = x)
    (hr : ∀ y, f (g y) = y) : ContMDiff J I ∞ g := by
  intro y
  have h := hf (g y)
  have h₁ := h.contMDiffAt_localInverse
  have h₂ := h.localInverse_eventuallyEq_right
  rw [hr] at h₁ h₂
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [h₂] with z hz
  change f (h.localInverse z) = z at hz
  exact (congrArg g hz).symm.trans (hl _)

theorem isLocalDiffeomorphAt_chain {E₁ H₁ E₂ H₂ E₃ H₃ E₄ H₄ W X Y N : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [TopologicalSpace H₄]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃} {I₄ : ModelWithCorners ℝ E₄ H₄} [TopologicalSpace W]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N] (cW : ChartedSpace H₁ W)
    (cX : ChartedSpace H₂ X) (cY : ChartedSpace H₃ Y) (cN : ChartedSpace H₄ N) (f : W → X)
    (l : X → Y) (g : Y → N) {h : W → N} {w : W}
    (hf : letI := cW; letI := cX; IsLocalDiffeomorphAt I₁ I₂ ∞ f w)
    (hl : letI := cX; letI := cY; IsLocalDiffeomorphAt I₂ I₃ ∞ l (f w))
    (hg : letI := cY; letI := cN; IsLocalDiffeomorphAt I₃ I₄ ∞ g (l (f w)))
    (he : h =ᶠ[𝓝 w] fun x => g (l (f x))) :
    letI := cW
    letI := cN
    IsLocalDiffeomorphAt I₁ I₄ ∞ h w := by
  let _ := cW
  let _ := cX
  let _ := cY
  let _ := cN
  exact isLocalDiffeomorphAt_congr (IsLocalDiffeomorphAt.comp (K := I₄) (P := N)
    (IsLocalDiffeomorphAt.comp (K := I₃) (P := Y) hf hl) hg) he

theorem smooth_of_smoothOn_univ {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [TopologicalSpace N] {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    (h : σ.SmoothOn τ f univ) : σ.Smooth τ f := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact contMDiffOn_univ.1 h

theorem smoothAt_of_restrict_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    (σ τ : DiffStructure I M) (U : Opens M) (h : σ.restrict U = τ.restrict U) {x : M}
    (hx : x ∈ U) : SmoothAt σ τ id x := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have hv : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  have h₁ : σ.SmoothOn (σ.restrict U) (invFun Subtype.val) (range Subtype.val) :=
    σ.smoothOn_invFun_comap hv
  have h₂ : (τ.restrict U).Smooth τ Subtype.val := τ.smooth_comap hv
  rw [h] at h₁
  have hr : range (Subtype.val : U → M) ∈ 𝓝 x := by
    rw [Subtype.range_coe]
    exact U.isOpen.mem_nhds hx
  have a₁ : SmoothAt σ (τ.restrict U) (invFun Subtype.val) x := by
    let _ := σ.chartedSpace
    let _ := (τ.restrict U).chartedSpace
    exact ContMDiffOn.contMDiffAt h₁ hr
  have a₂ : SmoothAt (τ.restrict U) τ Subtype.val (invFun (Subtype.val : U → M) x) :=
    smooth_iff_smoothAt.1 h₂ _
  refine (a₂.comp a₁).congr ?_
  filter_upwards [hr] with z hz
  exact (invFun_eq hz).symm

end Translation

end Novikov.WallSurgery.Tori
