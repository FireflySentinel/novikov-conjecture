module

public import Novikov.SmoothStructure.Handle.LocalPullback
public import Novikov.SmoothStructure.Product.Calculus
public import Novikov.SmoothStructure.Product.ModelChange
public import Novikov.StableHomeomorphism.Cap.Diffeomorphism
public import Novikov.StableHomeomorphism.Cap.Ends
public import Novikov.StableSmoothing.HomotopyTori
public import Novikov.StableSmoothing.GermStructure

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.StableSmoothing

open DiffStructure Novikov.Cap
open SmoothCobordism (closedModel)

abbrev TorusBase (k n : ℕ) := (Fin k → ℝ) × UnitAddTorus (Fin n)

def baseProjection (k n : ℕ) (z : TorusCover k n) : TorusBase k n := (z.1,torusProjection n z.2)

theorem isLocalHomeomorph_baseProjection (k n : ℕ) : IsLocalHomeomorph (baseProjection k n) := by
  intro x
  obtain ⟨e,hx,he⟩ := isLocalHomeomorph_torusProjection n x.2
  refine ⟨(OpenPartialHomeomorph.refl (Fin k → ℝ)).prod e,⟨mem_univ _,hx⟩,?_⟩
  funext y
  exact Prod.ext rfl (congrFun he y.2)

section Charts

variable {k n m : ℕ}

def baseChart (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) (a : Fin n → ℝ) :
    OpenPartialHomeomorph (TorusBase k n) (Fin (m+1) → ℝ) :=
  ((OpenPartialHomeomorph.refl (Fin k → ℝ)).prod (torusChart a)).transHomeomorph e.toHomeomorph

def halfChart (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) (a : Fin n → ℝ) :
    OpenPartialHomeomorph (TorusBase k n) (ManifoldHalfSpace (m+1)) :=
  (baseChart e a).trans (interiorHalf m)

theorem contDiffOn_baseChart_transition (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ))
    (a b : Fin n → ℝ) :
    ContDiffOn ℝ ∞ ((baseChart e a).symm.trans (baseChart e b))
      ((baseChart e a).symm.trans (baseChart e b)).source := by
  have h := (contDiffGroupoid ∞ 𝓘(ℝ, Fin n → ℝ)).compatible
    (show torusChart a ∈ atlas (Fin n → ℝ) (UnitAddTorus (Fin n)) from mem_range_self a)
    (show torusChart b ∈ atlas (Fin n → ℝ) (UnitAddTorus (Fin n)) from mem_range_self b)
  have hT : ContDiffOn ℝ ∞ ((torusChart a).symm.trans (torusChart b))
      ((torusChart a).symm.trans (torusChart b)).source := by
    have h1 := h.1
    simpa [contDiffPregroupoid] using h1
  have hs : ∀ y ∈ ((baseChart e a).symm.trans (baseChart e b)).source,
      (e.symm y).2 ∈ ((torusChart a).symm.trans (torusChart b)).source := fun y hy =>
    ⟨hy.1.2,hy.2.2⟩
  have h1 : ContDiffOn ℝ ∞ (fun y => (e.symm y).1)
      ((baseChart e a).symm.trans (baseChart e b)).source :=
    (contDiff_fst.comp e.symm.contDiff).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun y => ((torusChart a).symm.trans (torusChart b)) (e.symm y).2)
      ((baseChart e a).symm.trans (baseChart e b)).source :=
    hT.comp (contDiff_snd.comp e.symm.contDiff).contDiffOn hs
  exact e.contDiff.comp_contDiffOn (h1.prodMk h2)

@[implicit_reducible]
def closedBaseCharts (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) :
    ChartedSpace (Fin (m+1) → ℝ) (TorusBase k n) where
  atlas := range (baseChart e)
  chartAt x := baseChart e (torusChartCenter x.2)
  mem_chart_source x := ⟨mem_univ _,mem_torusChart_source x.2⟩
  chart_mem_atlas _ := mem_range_self _

theorem isManifold_closedBaseCharts (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) :
    letI := closedBaseCharts e
    IsManifold (closedModel (m+1)) ∞ (TorusBase k n) := by
  let := closedBaseCharts e
  refine isManifold_of_contDiffOn _ _ _ fun c c' hc hc' => ?_
  obtain ⟨a,rfl⟩ := hc
  obtain ⟨b,rfl⟩ := hc'
  simpa using contDiffOn_baseChart_transition e a b

@[implicit_reducible]
def baseCharts (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) :
    ChartedSpace (ManifoldHalfSpace (m+1)) (TorusBase k n) where
  atlas := range (halfChart e)
  chartAt x := halfChart e (torusChartCenter x.2)
  mem_chart_source x := ⟨⟨mem_univ _,mem_torusChart_source x.2⟩,mem_univ _⟩
  chart_mem_atlas _ := mem_range_self _

theorem isManifold_baseCharts (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) :
    letI := baseCharts e
    IsManifold (manifoldModel (m+1)) ∞ (TorusBase k n) := by
  let := baseCharts e
  have : HasGroupoid (TorusBase k n) (contDiffGroupoid ∞ (manifoldModel (m+1))) := by
    refine ⟨?_⟩
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    have ht : (baseChart e a).symm.trans (baseChart e b) ∈
        contDiffGroupoid ∞ (closedModel (m+1)) := by
      let _ := closedBaseCharts e
      have := isManifold_closedBaseCharts e
      exact (contDiffGroupoid ∞ (closedModel (m+1))).compatible (mem_range_self a)
        (mem_range_self b)
    have h := (isLift_interiorHalf m).mem_groupoid (isLift_interiorHalf m) ht
    change (halfChart e a).symm.trans (halfChart e b) ∈ _
    unfold halfChart
    rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc (baseChart e a).symm]
  exact IsManifold.mk' _ _ _

def baseStructure (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) :
    DiffStructure (manifoldModel (m+1)) (TorusBase k n) :=
  letI := baseCharts e
  haveI := isManifold_baseCharts e
  ofChartedSpace _ _

theorem halfPos_not_mem_frontier (y : ManifoldHalfSpace (m+1)) (hy : 0 < y.1 0) :
    manifoldModel (m+1) y ∉ frontier (range (manifoldModel (m+1))) := by
  have ho : IsOpen {v : Fin (m+1) → ℝ | 0 < v 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hs : {v : Fin (m+1) → ℝ | 0 < v 0} ⊆ range (manifoldModel (m+1)) := fun v hv =>
    ⟨⟨v,fun i hi => by
      have h : i = 0 := Fin.ext hi
      rw [h]
      exact le_of_lt hv⟩,rfl⟩
  exact fun h => h.2 (interior_maximal hs ho hy)

theorem boundary_baseStructure (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) :
    (baseStructure e).boundary = ∅ := by
  let := baseCharts e
  have := isManifold_baseCharts e
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rw [(baseStructure e).boundary_eq] at hx
  have hs : x ∈ (halfChart e (torusChartCenter x.2)).source := mem_chart_source _ x
  rw [mem_boundary_iff_of_chart (I := manifoldModel (m+1)) (e := halfChart e (torusChartCenter x.2))
    hs] at hx
  exact halfPos_not_mem_frontier _ ((halfChart e (torusChartCenter x.2)).map_source hs).1 hx

theorem contMDiff_halfPoint (m : ℕ) :
    ContMDiff (closedModel (m+1)) (manifoldModel (m+1)) ∞ (halfPoint m) := by
  have h : halfPoint m = (manifoldModel (m+1)).symm ∘ unroll m := funext fun v =>
    ((manifoldModel (m+1)).left_inv (halfPoint m v)).symm
  rw [h]
  have h1 : ContMDiff (closedModel (m+1)) (closedModel (m+1)) ∞ (unroll m) :=
    (contDiff_unroll m).contMDiff
  exact (manifoldModel (m+1)).contMDiffOn_symm.comp_contMDiff h1
    fun v => ⟨halfPoint m v,rfl⟩

theorem contMDiffOn_roll_val (m : ℕ) :
    ContMDiffOn (manifoldModel (m+1)) (closedModel (m+1)) ∞
      (fun y : ManifoldHalfSpace (m+1) => roll m y.1) {y | 0 < y.1 0} :=
  (contDiffOn_roll m).contMDiffOn.comp
    (manifoldModel (m+1)).contMDiff.contMDiffOn fun _ h => h

theorem exists_torus_sheet (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) (x : TorusCover k n) :
    ∃ (a : Fin n → ℝ) (j : Fin n → ℝ) (s : Set (TorusCover k n)), IsOpen s ∧ x ∈ s ∧
      (∀ y ∈ s, baseProjection k n y ∈ (baseChart e a).source ∧
        baseChart e a (baseProjection k n y) = e (y.1,y.2 - j)) ∧
      ∀ q ∈ (baseChart e a).source,
        baseProjection k n (e.symm (baseChart e a q) + (0,j)) = q := by
  let a := torusChartCenter (torusProjection n x.2)
  have hx : torusProjection n x.2 ∈ (torusChart a).source := mem_torusChart_source _
  have hint (i : Fin n) : ∃ z : ℤ, x.2 i - torusChart a (torusProjection n x.2) i = z := by
    have h : ((torusChart a (torusProjection n x.2) i : ℝ) : UnitAddCircle) = (x.2 i : UnitAddCircle) :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).right_inv (hx i (mem_univ i))
    obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      (show ((x.2 i - torusChart a (torusProjection n x.2) i : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub,h,sub_self])
    exact ⟨z,by rw [← hz,zsmul_eq_mul,mul_one]⟩
  choose z hz using hint
  let j : Fin n → ℝ := fun i => (z i : ℝ)
  have hj (i : Fin n) (u : ℝ) : ((u - j i : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
    have h : ((j i : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z i,by rw [zsmul_eq_mul,mul_one]⟩
    rw [AddCircle.coe_sub,h,sub_zero]
  have hchart (y : TorusCover k n) (hy : ∀ i, y.2 i - j i ∈ Ioo (a i) (a i + 1)) :
      torusProjection n y.2 ∈ (torusChart a).source ∧
        torusChart a (torusProjection n y.2) = y.2 - j := by
    have h (i : Fin n) : torusProjection n y.2 i =
        AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i) (y.2 i - j i) := (hj i (y.2 i)).symm
    refine ⟨fun i _ => ?_,funext fun i => ?_⟩
    · rw [h i]
      exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).map_source (hy i)
    · change (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).symm (torusProjection n y.2 i) = _
      rw [h i]
      exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).left_inv (hy i)
  refine ⟨a,j,{y | ∀ i, y.2 i - j i ∈ Ioo (a i) (a i + 1)},?_,fun i => ?_,fun y hy => ?_,
    fun q hq => ?_⟩
  · have h : {y : TorusCover k n | ∀ i, y.2 i - j i ∈ Ioo (a i) (a i + 1)} =
        ⋂ i, (fun y : TorusCover k n => y.2 i - j i) ⁻¹' Ioo (a i) (a i + 1) := by
      ext y
      simp only [mem_iInter,mem_preimage,mem_ofPred_eq]
    rw [h]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
      (((continuous_apply i).comp continuous_snd).sub continuous_const)
  · have h : x.2 i - j i = torusChart a (torusProjection n x.2) i := by
      change x.2 i - (z i : ℝ) = _
      rw [← hz i]
      ring
    rw [h]
    exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).map_target (hx i (mem_univ i))
  · obtain ⟨h1,h2⟩ := hchart y hy
    refine ⟨⟨mem_univ _,h1⟩,?_⟩
    change e (y.1,torusChart a (torusProjection n y.2)) = _
    rw [h2]
  · have h : e.symm (baseChart e a q) = (q.1,torusChart a q.2) := e.symm_apply_apply _
    rw [h]
    refine Prod.ext (add_zero _) (funext fun i => ?_)
    change ((torusChart a q.2 i + j i : ℝ) : UnitAddCircle) = q.2 i
    have h1 := hj i (torusChart a q.2 i + j i)
    rw [add_sub_cancel_right] at h1
    rw [← h1]
    exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).right_inv (hq.2 i (mem_univ i))

theorem smooth_baseProjection (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ)) :
    (standardTorusStructure k n).Smooth (baseStructure e) (baseProjection k n) := by
  let := baseCharts e
  have := isManifold_baseCharts e
  refine smooth_ofChartedSpace fun x => ?_
  obtain ⟨a,j,s,hs,hx,h,-⟩ := exists_torus_sheet e x
  have hm : halfChart e a ∈ IsManifold.maximalAtlas (manifoldModel (m+1)) ∞ (TorusBase k n) :=
    IsManifold.subset_maximalAtlas (mem_range_self a)
  let g (y : TorusCover k n) : Fin (m+1) → ℝ := e (y.1,y.2 - j)
  have hg : ContDiff ℝ ∞ g :=
    e.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have ht : ∀ y ∈ s, halfPoint m (g y) ∈ (halfChart e a).target ∧
      (halfChart e a).symm (halfPoint m (g y)) = baseProjection k n y := by
    intro y hy
    obtain ⟨h1,h2⟩ := h y hy
    have hy' : baseProjection k n y ∈ (halfChart e a).source := ⟨h1,mem_univ _⟩
    have h3 : halfChart e a (baseProjection k n y) = halfPoint m (g y) :=
      congrArg (halfPoint m) h2
    rw [← h3]
    exact ⟨(halfChart e a).map_source hy',(halfChart e a).left_inv hy'⟩
  have hc : ContMDiffOn 𝓘(ℝ, TorusCover k n) (manifoldModel (m+1)) ∞
      (fun y => (halfChart e a).symm (halfPoint m (g y))) s :=
    (contMDiffOn_symm_of_mem_maximalAtlas hm).comp
      ((contMDiff_halfPoint m).comp hg.contMDiff).contMDiffOn fun y hy => (ht y hy).1
  exact (hc.congr fun y hy => (ht y hy).2.symm).contMDiffAt (hs.mem_nhds hx)

theorem exists_smooth_local_inverse (e : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ))
    (x : TorusCover k n) :
    ∃ (s : Set (TorusBase k n)) (g : TorusBase k n → TorusCover k n), IsOpen s ∧
      baseProjection k n x ∈ s ∧ (baseStructure e).SmoothOn (standardTorusStructure k n) g s ∧
      (∀ q ∈ s, baseProjection k n (g q) = q) ∧ ∀ᶠ y in 𝓝 x, g (baseProjection k n y) = y := by
  let := baseCharts e
  have := isManifold_baseCharts e
  obtain ⟨a,j,s,hs,hx,h,hr⟩ := exists_torus_sheet e x
  have hm : halfChart e a ∈ IsManifold.maximalAtlas (manifoldModel (m+1)) ∞ (TorusBase k n) :=
    IsManifold.subset_maximalAtlas (mem_range_self a)
  let g (q : TorusBase k n) : TorusCover k n := e.symm (roll m (halfChart e a q).1) + (0,j)
  have hg (q : TorusBase k n) : g q = e.symm (baseChart e a q) + (0,j) := by
    change e.symm (roll m (unroll m (baseChart e a q))) + (0,j) = _
    rw [roll_unroll]
  have hsrc : ∀ q ∈ (halfChart e a).source, q ∈ (baseChart e a).source := fun _ hq => hq.1
  refine ⟨(halfChart e a).source,g,(halfChart e a).open_source,⟨(h x hx).1,mem_univ _⟩,?_,
    fun q hq => by rw [hg]; exact hr q (hsrc q hq),?_⟩
  · have h1 : ContMDiffOn (manifoldModel (m+1)) (closedModel (m+1)) ∞
        (fun q => roll m (halfChart e a q).1) (halfChart e a).source :=
      (contMDiffOn_roll_val m).comp (contMDiffOn_of_mem_maximalAtlas hm)
        fun q hq => ((halfChart e a).map_source hq).1
    have h2 : ContDiff ℝ ∞ fun v : Fin (m+1) → ℝ => e.symm v + ((0 : Fin k → ℝ),j) :=
      e.symm.contDiff.add contDiff_const
    have h3 : ContMDiffOn (manifoldModel (m+1)) 𝓘(ℝ, TorusCover k n) ∞ g (halfChart e a).source :=
      h2.contMDiff.comp_contMDiffOn h1
    refine (smoothOn_iff _ _ _ _ (halfChart e a).open_source).mpr ⟨h3.continuousOn,
      fun c hc c' hc' => ?_⟩
    have m1 : c ∈ IsManifold.maximalAtlas (manifoldModel (m+1)) ∞ (TorusBase k n) := hc
    have m2 : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, TorusCover k n) ∞ (TorusCover k n) := hc'
    have h4 := (contMDiffOn_iff_of_mem_maximalAtlas' m1 m2
      (s := c.source ∩ ((halfChart e a).source ∩ g ⁻¹' c'.source)) inter_subset_left
      (fun x hx => hx.2.2)).1 (h3.mono (inter_subset_right.trans inter_subset_left))
    refine h4.mono ?_
    rintro y ⟨⟨hy,hys⟩,⟨z,rfl⟩⟩
    have hy' : z ∈ c.target := by simpa only [mem_preimage,(manifoldModel (m+1)).left_inv] using hy
    have hys' : c.symm z ∈ (halfChart e a).source ∩ g ⁻¹' c'.source := by
      simpa only [mem_preimage,(manifoldModel (m+1)).left_inv] using hys
    refine ⟨c.symm z,⟨c.map_target hy',hys'⟩,?_⟩
    change manifoldModel (m+1) (c (c.symm z)) = manifoldModel (m+1) z
    rw [c.right_inv hy']
  · filter_upwards [hs.mem_nhds hx] with y hy
    rw [hg,(h y hy).2,e.symm_apply_apply]
    exact Prod.ext (add_zero _) (sub_add_cancel _ _)

end Charts

section Full

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  {m : ℕ}

theorem eq_ofChartedSpace {E₁ H₁ M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] [TopologicalSpace M] {J : ModelWithCorners ℝ E₁ H₁}
    (τ : DiffStructure J M) :
    τ = (letI := τ.chartedSpace
      haveI := τ.isManifold
      ofChartedSpace J M) := by
  let _ := τ.chartedSpace
  have := τ.isManifold
  exact eq_of_subset_atlas fun _ he => IsManifold.subset_maximalAtlas he

def fullChart (e : E ≃L[ℝ] (Fin (m+1) → ℝ))
    (c : OpenPartialHomeomorph X (ManifoldHalfSpace (m+1))) : OpenPartialHomeomorph X E :=
  (c.trans (interiorHalf m).symm).transHomeomorph e.symm.toHomeomorph

theorem halfPos_of_boundary_eq_empty {τ : DiffStructure (manifoldModel (m+1)) X}
    (hb : τ.boundary = ∅) {c : OpenPartialHomeomorph X (ManifoldHalfSpace (m+1))}
    {x : X} (hx : x ∈ c.source) : 0 < (c x).1 0 := by
  refine lt_of_le_of_ne ((c x).2 0 rfl) fun h => ?_
  let _ := τ.chartedSpace
  have h1 : x ∈ τ.boundary := by
    rw [τ.boundary_eq,mem_boundary_iff_of_chart (I := manifoldModel (m+1)) hx]
    refine ⟨subset_closure (mem_range_self _),fun hi => ?_⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
    have h2 : (c x).1 - Pi.single 0 (ε/2) ∈ ball (manifoldModel (m+1) (c x)) ε := by
      change (c x).1 - Pi.single 0 (ε/2) ∈ ball (c x).1 ε
      rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,Pi.norm_single,Real.norm_of_nonneg
        (half_pos hε).le]
      exact half_lt_self hε
    obtain ⟨y,hy⟩ := interior_subset (hball h2)
    have h3 := y.2 0 rfl
    have h4 : y.1 = (c x).1 - Pi.single 0 (ε/2) := hy
    rw [h4,Pi.sub_apply,Pi.single_eq_same,← h] at h3
    linarith
  rw [hb] at h1
  exact h1

theorem exists_fullStructure (e : E ≃L[ℝ] (Fin (m+1) → ℝ))
    (τ : DiffStructure (manifoldModel (m+1)) X) (hb : τ.boundary = ∅) :
    ∃ ρ : DiffStructure 𝓘(ℝ, E) X, τ.Smooth ρ id ∧ ρ.Smooth τ id := by
  have hcov : ∀ x : X, ∃ c ∈ τ.atlas, x ∈ (fullChart e c).source := by
    intro x
    obtain ⟨c,hc,hx⟩ := τ.cover x
    exact ⟨c,hc,hx,halfPos_of_boundary_eq_empty hb hx⟩
  choose c hc hcx using hcov
  let cs : ChartedSpace E X :=
    { atlas := {d | ∃ c ∈ τ.atlas, d = fullChart e c}
      chartAt := fun x => fullChart e (c x)
      mem_chart_source := hcx
      chart_mem_atlas := fun x => ⟨c x,hc x,rfl⟩ }
  let _ := τ.chartedSpace
  have := τ.isManifold
  have hfwd : ∀ c ∈ τ.atlas, ContMDiffOn (manifoldModel (m+1)) 𝓘(ℝ, E) ∞
      (fullChart e c) (fullChart e c).source := by
    intro c hc
    have h1 : ContMDiffOn (manifoldModel (m+1)) (closedModel (m+1)) ∞ (fun x => roll m (c x).1)
        (fullChart e c).source :=
      (contMDiffOn_roll_val m).comp ((contMDiffOn_of_mem_maximalAtlas (I := manifoldModel (m+1))
        (n := ∞) (IsManifold.subset_maximalAtlas hc)).mono fun x hx => hx.1) fun x hx => hx.2
    exact e.symm.contDiff.contMDiff.comp_contMDiffOn h1
  have hbwd : ∀ c ∈ τ.atlas, ContMDiffOn 𝓘(ℝ, E) (manifoldModel (m+1)) ∞
      (fullChart e c).symm (fullChart e c).target := by
    intro c hc
    have h1 : ContMDiff 𝓘(ℝ, E) (manifoldModel (m+1)) ∞ fun v => halfPoint m (e v) :=
      (contMDiff_halfPoint m).comp e.contDiff.contMDiff
    exact (contMDiffOn_symm_of_mem_maximalAtlas (I := manifoldModel (m+1)) (n := ∞)
      (IsManifold.subset_maximalAtlas hc)).comp h1.contMDiffOn fun v hv => hv.2
  have : IsManifold 𝓘(ℝ, E) ∞ X := by
    refine isManifold_of_contDiffOn _ _ _ fun d d' hd hd' => ?_
    obtain ⟨c,hc,rfl⟩ := hd
    obtain ⟨c',hc',rfl⟩ := hd'
    have h : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((fullChart e c).symm.trans (fullChart e c'))
        ((fullChart e c).symm.trans (fullChart e c')).source :=
      (hfwd c' hc').comp ((hbwd c hc).mono fun v hv => hv.1) fun v hv => hv.2
    simpa using h.contDiffOn
  refine ⟨ofChartedSpace _ _,?_,?_⟩
  · refine smooth_of_locally fun x => ⟨(fullChart e (c x)).source,(fullChart e (c x)).open_source,
      hcx x,?_⟩
    have hm : fullChart e (c x) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
      IsManifold.subset_maximalAtlas ⟨c x,hc x,rfl⟩
    have h : ContMDiffOn (manifoldModel (m+1)) 𝓘(ℝ, E) ∞ id (fullChart e (c x)).source :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hm).comp (hfwd (c x) (hc x))
        fun y hy => (fullChart e (c x)).map_source hy).congr
          fun y hy => ((fullChart e (c x)).left_inv hy).symm
    rw [eq_ofChartedSpace τ]
    exact smoothOn_ofChartedSpace _ _ (fullChart e (c x)).open_source h
  · refine smooth_of_locally fun x => ⟨(fullChart e (c x)).source,(fullChart e (c x)).open_source,
      hcx x,?_⟩
    have hm : fullChart e (c x) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
      IsManifold.subset_maximalAtlas ⟨c x,hc x,rfl⟩
    have h : ContMDiffOn 𝓘(ℝ, E) (manifoldModel (m+1)) ∞ id (fullChart e (c x)).source :=
      ((hbwd (c x) (hc x)).comp (contMDiffOn_of_mem_maximalAtlas hm)
        fun y hy => (fullChart e (c x)).map_source hy).congr
          fun y hy => ((fullChart e (c x)).left_inv hy).symm
    rw [eq_ofChartedSpace τ]
    exact smoothOn_ofChartedSpace _ _ (fullChart e (c x)).open_source h

end Full

end Novikov.StableSmoothing
