module

public import Novikov.Fibering.ChapterVI.Cut

@[expose] public section

noncomputable section

open Set Function Topology Filter
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 2))}
  {B : CompactManifold.{u} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)} (hg : RegularAtOne β g)

theorem angle_ne_pi {X : Type*} (g : X → Circle) {z : Circle} {m : X}
    (h : m ∈ angleDomain g z) : angle g z m < Real.pi :=
  lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi h)

theorem neg_pi_lt_angle {X : Type*} (g : X → Circle) (z : Circle) (m : X) :
    -Real.pi < angle g z m :=
  Complex.neg_pi_lt_arg _

theorem angle_self_value {X : Type*} (g : X → Circle) (m : X) : angle g (g m) m = 0 := by
  rw [angle, inv_mul_cancel, Circle.coe_one, Complex.arg_one]

include hg in
theorem continuousOn_angle (z : Circle) : ContinuousOn (angle g z) (angleDomain g z) :=
  (contMDiffOn_angle hg.smooth z).continuousOn

def lowerPoint (m : {m : M // g m = 1}) : Cut g :=
  ⟨(m.1, 0), by rw [Circle.exp_zero, m.2], left_mem_Icc.2 (by positivity)⟩

def upperPoint (m : {m : M // g m = 1}) : Cut g :=
  ⟨(m.1, 2 * Real.pi), by rw [Circle.exp_two_pi, m.2], right_mem_Icc.2 (by positivity)⟩

def lowerData (m : {m : M // g m = 1}) : CutData (k := k) g where
  e := adaptedChart hg m
  mem := adaptedChart_mem hg m
  dom := angleDomain g 1
  isOpen_dom := isOpen_angleDomain g.continuous 1
  time := angle g 1
  continuousOn_time := continuousOn_angle hg 1
  sign := 1
  sign_mul_sign := one_mul 1
  shift := 0
  exp_time y _ _ := by
    conv_rhs => rw [eq_mul_exp_angle g 1 y, one_mul]
  time_mem_iff y hy hd := by
    rw [one_mul, add_zero, adaptedChart_last hg m hy]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := angle_ne_pi g hd
    have := Real.pi_pos
    linarith
  base := lowerPoint m

def upperData (m : {m : M // g m = 1}) : CutData (k := k) g where
  e := adaptedChart hg m
  mem := adaptedChart_mem hg m
  dom := angleDomain g 1
  isOpen_dom := isOpen_angleDomain g.continuous 1
  time y := angle g 1 y + 2 * Real.pi
  continuousOn_time := (continuousOn_angle hg 1).add continuousOn_const
  sign := -1
  sign_mul_sign := by norm_num
  shift := 0
  exp_time y _ _ := by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    conv_rhs => rw [eq_mul_exp_angle g 1 y, one_mul]
  time_mem_iff y hy _ := by
    rw [adaptedChart_last hg m hy, neg_one_mul, add_zero, neg_nonneg]
    have := neg_pi_lt_angle g 1 y
    have := Real.pi_pos
    exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩
  base := upperPoint m

def interiorData (w₀ : Cut g) : CutData (k := k) g where
  e := chartAt (ManifoldHalfSpace (k + 2)) w₀.1.1
  mem := IsManifold.chart_mem_maximalAtlas w₀.1.1
  dom := (angleDomain g (g w₀.1.1) ∩
      angle g (g w₀.1.1) ⁻¹' Metric.ball 0 (min w₀.1.2 (2 * Real.pi - w₀.1.2))) ∩
    ((chartAt (ManifoldHalfSpace (k + 2)) w₀.1.1).source ∩
      (fun y => (chartAt (ManifoldHalfSpace (k + 2)) w₀.1.1 y).1 (Fin.last (k + 1))) ⁻¹'
        Ioi ((chartAt (ManifoldHalfSpace (k + 2)) w₀.1.1 w₀.1.1).1 (Fin.last (k + 1)) - 1))
  isOpen_dom := by
    refine IsOpen.inter ((continuousOn_angle hg _).isOpen_inter_preimage
      (isOpen_angleDomain g.continuous _) Metric.isOpen_ball) ?_
    refine ContinuousOn.isOpen_inter_preimage ?_ (chartAt _ _).open_source isOpen_Ioi
    exact ((continuous_apply _).comp continuous_subtype_val).comp_continuousOn
      (chartAt _ _).continuousOn
  time y := w₀.1.2 + angle g (g w₀.1.1) y
  continuousOn_time := continuousOn_const.add
    ((continuousOn_angle hg _).mono fun _ h => h.1.1)
  sign := 1
  sign_mul_sign := one_mul 1
  shift := 1 - (chartAt (ManifoldHalfSpace (k + 2)) w₀.1.1 w₀.1.1).1 (Fin.last (k + 1))
  exp_time y _ _ := by
    rw [Circle.exp_add, w₀.2.1]
    exact (eq_mul_exp_angle g _ y).symm
  time_mem_iff y _ hd := by
    have h2 : |angle g (g w₀.1.1) y| < min w₀.1.2 (2 * Real.pi - w₀.1.2) := by
      have := hd.1.2
      rwa [mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs] at this
    have h3 := (abs_lt.1 (h2.trans_le (min_le_left _ _))).1
    have h4 := (abs_lt.1 (h2.trans_le (min_le_right _ _))).2
    refine iff_of_true ⟨by linarith, by linarith⟩ ?_
    have h5 : (chartAt (ManifoldHalfSpace (k + 2)) w₀.1.1 w₀.1.1).1 (Fin.last (k + 1)) - 1 <
        (chartAt (ManifoldHalfSpace (k + 2)) w₀.1.1 y).1 (Fin.last (k + 1)) := hd.2.2
    rw [one_mul]
    linarith
  base := w₀

theorem mem_lowerData_source (m : {m : M // g m = 1}) :
    lowerPoint m ∈ (lowerData hg m).source := by
  refine ⟨mem_adaptedChart_source hg m, adaptedChart_source_subset hg m
    (mem_adaptedChart_source hg m), ?_⟩
  change |0 - angle g 1 m.1| < Real.pi
  rw [(eq_one_iff_angle_eq_zero g m.1).1 m.2, sub_self, abs_zero]
  exact Real.pi_pos

theorem mem_upperData_source (m : {m : M // g m = 1}) :
    upperPoint m ∈ (upperData hg m).source := by
  refine ⟨mem_adaptedChart_source hg m, adaptedChart_source_subset hg m
    (mem_adaptedChart_source hg m), ?_⟩
  change |2 * Real.pi - (angle g 1 m.1 + 2 * Real.pi)| < Real.pi
  rw [(eq_one_iff_angle_eq_zero g m.1).1 m.2, zero_add, sub_self, abs_zero]
  exact Real.pi_pos

theorem mem_interiorData_source (w₀ : Cut g) (h₀ : 0 < w₀.1.2) (h₁ : w₀.1.2 < 2 * Real.pi) :
    w₀ ∈ (interiorData hg w₀).source := by
  refine ⟨mem_chart_source _ _, ⟨⟨?_, ?_⟩, mem_chart_source _ _, ?_⟩, ?_⟩
  · exact mem_angleDomain g _
  · rw [mem_preimage, angle_self_value]
    exact Metric.mem_ball_self (lt_min h₀ (by linarith))
  · change _ - 1 < _
    linarith
  · change |w₀.1.2 - (w₀.1.2 + angle g (g w₀.1.1) w₀.1.1)| < Real.pi
    rw [angle_self_value, add_zero, sub_self, abs_zero]
    exact Real.pi_pos

def chartData (w : Cut g) : CutData (k := k) g :=
  if h₀ : w.1.2 = 0 then
    lowerData hg ⟨w.1.1, by rw [← w.2.1, h₀, Circle.exp_zero]⟩
  else if h₁ : w.1.2 = 2 * Real.pi then
    upperData hg ⟨w.1.1, by rw [← w.2.1, h₁, Circle.exp_two_pi]⟩
  else interiorData hg w

theorem chartData_of_eq_zero (w : Cut g) (h₀ : w.1.2 = 0) (hm : g w.1.1 = 1) :
    chartData hg w = lowerData hg ⟨w.1.1, hm⟩ := by
  rw [chartData, dite_eq_left h₀]

theorem chartData_of_eq_two_pi (w : Cut g) (h₁ : w.1.2 = 2 * Real.pi) (hm : g w.1.1 = 1) :
    chartData hg w = upperData hg ⟨w.1.1, hm⟩ := by
  have h₀ : w.1.2 ≠ 0 := by
    rw [h₁]
    positivity
  rw [chartData, dite_eq_right h₀, dite_eq_left h₁]

theorem chartData_of_interior (w : Cut g) (h₀ : w.1.2 ≠ 0) (h₁ : w.1.2 ≠ 2 * Real.pi) :
    chartData hg w = interiorData hg w := by
  rw [chartData, dite_eq_right h₀, dite_eq_right h₁]

theorem mem_chartData_source (w : Cut g) : w ∈ (chartData hg w).source := by
  by_cases h₀ : w.1.2 = 0
  · have hm : g w.1.1 = 1 := by rw [← w.2.1, h₀, Circle.exp_zero]
    rw [chartData_of_eq_zero hg w h₀ hm]
    have e : w = lowerPoint ⟨w.1.1, hm⟩ := Subtype.ext (Prod.ext rfl h₀)
    have := mem_lowerData_source hg ⟨w.1.1, hm⟩
    rwa [← e] at this
  by_cases h₁ : w.1.2 = 2 * Real.pi
  · have hm : g w.1.1 = 1 := by rw [← w.2.1, h₁, Circle.exp_two_pi]
    rw [chartData_of_eq_two_pi hg w h₁ hm]
    have e : w = upperPoint ⟨w.1.1, hm⟩ := Subtype.ext (Prod.ext rfl h₁)
    have := mem_upperData_source hg ⟨w.1.1, hm⟩
    rwa [← e] at this
  · rw [chartData_of_interior hg w h₀ h₁]
    exact mem_interiorData_source hg w (w.2.2.1.lt_of_ne' h₀) (w.2.2.2.lt_of_ne h₁)

include hg in
theorem exists_cutData (w : Cut g) : ∃ d : CutData (k := k) g, w ∈ d.source :=
  ⟨_, mem_chartData_source hg w⟩

@[implicit_reducible]
def cutChartedSpace :
    ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) (Cut g) where
  atlas := range fun d : CutData (k := k) g => d.chart
  chartAt w := (chartData hg w).chart
  mem_chart_source w := mem_chartData_source hg w
  chart_mem_atlas w := mem_range_self (chartData hg w)

theorem isManifold_cut :
    let := cutChartedSpace hg
    IsManifold (cobordismModel (k + 1)) ∞ (Cut g) := by
  let := cutChartedSpace hg
  refine isManifold_of_contDiffOn (cobordismModel (k + 1)) ∞ _ ?_
  rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
  exact CutData.transition d₁ d₂

def total : CompactManifold.{u} (cobordismModel (k + 1)) :=
  letI := cutChartedSpace hg
  haveI := isManifold_cut hg
  haveI : SecondCountableTopology (Cut g) := TopologicalSpace.Subtype.secondCountableTopology _
  { carrier := Cut g }

def lower (m : fibre hg) : total hg := lowerPoint (g := g) m

def upper (m : fibre hg) : total hg := upperPoint (g := g) m

theorem chart_mem_maximalAtlas_total (d : CutData (k := k) g) :
    (d.chart : OpenPartialHomeomorph (total hg)
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))) ∈
      IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ (total hg) :=
  IsManifold.subset_maximalAtlas (I := cobordismModel (k + 1)) (n := ∞) (M := total hg)
    (show d.chart ∈ atlas (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
      (total hg) from mem_range_self d)

theorem fibreChart_mem_maximalAtlas (m : {m : M // g m = 1}) :
    (fibreChart hg m : OpenPartialHomeomorph (fibre hg) (ManifoldHalfSpace (k + 1))) ∈
      IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ (fibre hg) :=
  IsManifold.subset_maximalAtlas (I := manifoldModel (k + 1)) (n := ∞) (M := fibre hg)
    (show fibreChart hg m ∈ atlas (ManifoldHalfSpace (k + 1)) (fibre hg) from mem_range_self m)

theorem model_chart_end {s c : ℝ} (m : {m : M // g m = 1}) (d : CutData (k := k) g)
    (hde : d.e = adaptedChart hg m) (hs : d.sign = s) (hc : d.shift = c) {w : Cut g}
    (hw : w ∈ d.source) {u : Fin (k + 1) → ℝ}
    (hu : u ∈ ((fibreChart hg m).extend (manifoldModel (k + 1))).target)
    (hw1 : w.1.1 = (adaptedChart hg m).symm
      (snocZero ((manifoldModel (k + 1)).symm u))) :
    cobordismModel (k + 1) (d.chart w) = (u, EuclideanSpace.single 0 c) := by
  rw [OpenPartialHomeomorph.extend_target] at hu
  have ht : snocZero ((manifoldModel (k + 1)).symm u) ∈ (adaptedChart hg m).target := hu.1
  change cobordismModel (k + 1) (d.toY w) = _
  rw [d.model_toY hw, hde, hw1, (adaptedChart hg m).right_inv ht, hs, hc]
  have h1 : manifoldModel (k + 2) (snocZero ((manifoldModel (k + 1)).symm u)) =
      Fin.snoc u 0 := by
    change Fin.snoc (α := fun _ => ℝ)
      ((manifoldModel (k + 1)) ((manifoldModel (k + 1)).symm u)) 0 = _
    rw [(manifoldModel (k + 1)).right_inv hu.2]
  rw [h1, collar, Fin.init_snoc, Fin.snoc_last, mul_zero, zero_add]

theorem lower_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      (lower hg) := by
  have hc : Continuous (lower hg) :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
  have : CompactSpace {m : M // g m = 1} := compactSpace_fibre g
  refine ⟨?_, (hc.isClosedEmbedding (fun a b h => Subtype.ext
    (congrArg (fun w : Cut g => w.1.1) h))).isEmbedding⟩
  refine Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun m => ?_
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
    (ContinuousLinearEquiv.refl ℝ _) (fibreChart hg m) (lowerData hg m).chart
    (mem_adaptedChart_source hg m) (mem_lowerData_source hg m)
    (fibreChart_mem_maximalAtlas hg m) (chart_mem_maximalAtlas_total hg _) fun u hu => ?_
  have hu' : u ∈ (manifoldModel (k + 1)).symm ⁻¹' (fibreChart hg m).target ∩
      range (manifoldModel (k + 1)) :=
    (OpenPartialHomeomorph.extend_target (I := manifoldModel (k + 1)) (fibreChart hg m)).subset hu
  have ht : (manifoldModel (k + 1)).symm u ∈ (fibreChart hg m).target := hu'.1
  have hv := fibreChart_symm_val hg m ht
  set y : {m : M // g m = 1} := (fibreChart hg m).symm ((manifoldModel (k + 1)).symm u) with hy
  have hys : y.1 ∈ (adaptedChart hg m).source := (fibreChart hg m).map_target ht
  have hw : lowerPoint y ∈ (lowerData hg m).source := by
    refine ⟨hys, adaptedChart_source_subset hg m hys, ?_⟩
    change |0 - angle g 1 y.1| < Real.pi
    rw [(eq_one_iff_angle_eq_zero g y.1).1 y.2, sub_self, abs_zero]
    exact Real.pi_pos
  have h := model_chart_end hg (s := 1) (c := 0) m (lowerData hg m) rfl rfl rfl hw hu hv
  refine h.trans (Prod.ext rfl ?_)
  exact PiLp.ext fun i => by simp

theorem upper_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      (upper hg) := by
  have hc : Continuous (upper hg) :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
  have : CompactSpace {m : M // g m = 1} := compactSpace_fibre g
  refine ⟨?_, (hc.isClosedEmbedding (fun a b h => Subtype.ext
    (congrArg (fun w : Cut g => w.1.1) h))).isEmbedding⟩
  refine Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun m => ?_
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
    (ContinuousLinearEquiv.refl ℝ _) (fibreChart hg m) (upperData hg m).chart
    (mem_adaptedChart_source hg m) (mem_upperData_source hg m)
    (fibreChart_mem_maximalAtlas hg m) (chart_mem_maximalAtlas_total hg _) fun u hu => ?_
  have hu' : u ∈ (manifoldModel (k + 1)).symm ⁻¹' (fibreChart hg m).target ∩
      range (manifoldModel (k + 1)) :=
    (OpenPartialHomeomorph.extend_target (I := manifoldModel (k + 1)) (fibreChart hg m)).subset hu
  have ht : (manifoldModel (k + 1)).symm u ∈ (fibreChart hg m).target := hu'.1
  have hv := fibreChart_symm_val hg m ht
  set y : {m : M // g m = 1} := (fibreChart hg m).symm ((manifoldModel (k + 1)).symm u) with hy
  have hys : y.1 ∈ (adaptedChart hg m).source := (fibreChart hg m).map_target ht
  have hw : upperPoint y ∈ (upperData hg m).source := by
    refine ⟨hys, adaptedChart_source_subset hg m hys, ?_⟩
    change |2 * Real.pi - (angle g 1 y.1 + 2 * Real.pi)| < Real.pi
    rw [(eq_one_iff_angle_eq_zero g y.1).1 y.2, zero_add, sub_self, abs_zero]
    exact Real.pi_pos
  have h := model_chart_end hg (s := -1) (c := 0) m (upperData hg m) rfl rfl rfl hw hu hv
  refine h.trans (Prod.ext rfl ?_)
  exact PiLp.ext fun i => by simp

theorem disjoint_lower_upper : Disjoint (range (lower hg)) (range (upper hg)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, h⟩
  have := congrArg (fun w : Cut g => w.1.2) h
  change 2 * Real.pi = 0 at this
  have := Real.pi_pos
  linarith

end Novikov.Fibering.ChapterVI
