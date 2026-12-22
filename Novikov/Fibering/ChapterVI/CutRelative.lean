module

public import Novikov.Fibering.ChapterVI.CutCobordism
public import Novikov.SmoothCobordism.Flow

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

theorem interior_range_cobordismModel :
    interior (range (cobordismModel (k + 1))) = {v | 0 < v.1 0 ∧ 0 < v.2 0} := by
  have h : range (cobordismModel (k + 1)) =
      {x : Fin (k + 1) → ℝ | 0 ≤ x 0} ×ˢ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
    Set.ext fun v => cobordismModel_range_iff v
  have h₁ : IsOpenMap fun x : Fin (k + 1) → ℝ => x 0 := isOpenMap_eval 0
  have h₂ : interior {x : Fin (k + 1) → ℝ | 0 ≤ x 0} = {x | 0 < x 0} := by
    change interior ((fun x : Fin (k + 1) → ℝ => x 0) ⁻¹' Ici 0) = _
    rw [← h₁.preimage_interior_eq_interior_preimage (continuous_apply 0), interior_Ici]
    rfl
  have h₃ : interior {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} = {y | 0 < y 0} :=
    interior_halfSpace 2 (0 : ℝ) (0 : Fin 1)
  rw [h, interior_prod_eq, h₂, h₃]
  rfl

theorem isInteriorPoint_total_iff (d : CutData (k := k) g) (w : total hg)
    (hw : (w : Cut g) ∈ d.source) :
    (cobordismModel (k + 1)).IsInteriorPoint w ↔
      0 < (d.e (w : Cut g).1.1).1 0 ∧
        0 < d.sign * (d.e (w : Cut g).1.1).1 (Fin.last (k + 1)) + d.shift := by
  let ψ : OpenPartialHomeomorph (total hg)
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) := d.chart
  let I := cobordismModel (k + 1)
  have hat : ψ ∈ atlas (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
      (total hg) := mem_range_self d
  have h1 := ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := I) (M := (total hg).carrier)
    (n := ∞) (by simp) hat (x := w) hw
  have h2 : I (ψ w) = collar d.sign d.shift (manifoldModel (k + 2) (d.e (w : Cut g).1.1)) :=
    d.model_toY hw
  have h3 : ψ.extend I w = I (ψ w) := rfl
  have h4 : interior (ψ.extend I).target = I.symm ⁻¹' ψ.target ∩ interior (range I) := by
    rw [OpenPartialHomeomorph.extend_target, interior_inter,
      (ψ.open_target.preimage I.continuous_symm).interior_eq]
  rw [h1, h4, h3]
  have h5 : I.symm (I (ψ w)) ∈ ψ.target := by
    rw [I.left_inv]
    exact ψ.map_source hw
  rw [mem_inter_iff, mem_preimage, and_iff_right h5, interior_range_cobordismModel, h2]
  change 0 < (d.e (w : Cut g).1.1).1 0 ∧
    0 < (EuclideanSpace.single (0 : Fin 1)
      (d.sign * (d.e (w : Cut g).1.1).1 (Fin.last (k + 1)) + d.shift)) 0 ↔ _
  rw [PiLp.single_eq_same]

theorem model_lower_chart (m : {m : M // g m = 1}) :
    cobordismModel (k + 1) ((lowerData hg m).chart (lowerPoint m)) =
      (Fin.init (adaptedChart hg m m.1).1, 0) := by
  have h := (lowerData hg m).model_toY (mem_lowerData_source hg m)
  refine h.trans (Prod.ext rfl (PiLp.ext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change (EuclideanSpace.single (0 : Fin 1)
    (1 * (adaptedChart hg m m.1).1 (Fin.last (k + 1)) + 0)) 0 = 0
  rw [PiLp.single_eq_same, one_mul, add_zero,
    adaptedChart_last hg m (mem_adaptedChart_source hg m),
    (eq_one_iff_angle_eq_zero g m.1).1 m.2]

theorem model_upper_chart (m : {m : M // g m = 1}) :
    cobordismModel (k + 1) ((upperData hg m).chart (upperPoint m)) =
      (Fin.init (adaptedChart hg m m.1).1, 0) := by
  have h := (upperData hg m).model_toY (mem_upperData_source hg m)
  refine h.trans (Prod.ext rfl (PiLp.ext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change (EuclideanSpace.single (0 : Fin 1)
    (-1 * (adaptedChart hg m m.1).1 (Fin.last (k + 1)) + 0)) 0 = 0
  rw [PiLp.single_eq_same, adaptedChart_last hg m (mem_adaptedChart_source hg m),
    (eq_one_iff_angle_eq_zero g m.1).1 m.2, mul_zero, add_zero]

theorem isCorner_of_chart (w : total hg) (x : Fin (k + 1) → ℝ)
    (hw : cobordismModel (k + 1) ((chartData hg (w : Cut g)).chart w) = (x, 0))
    (hx : x 0 = 0) : IsCorner (n := k + 1) (W := (total hg).carrier) w := by
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  change manifoldModel (k + 1) ((chartData hg (w : Cut g)).chart w).1 = x at h1
  change (𝓡∂ 1) ((chartData hg (w : Cut g)).chart w).2 = 0 at h2
  change manifoldModel (k + 1) ((chartData hg (w : Cut g)).chart w).1 ∈
      frontier (range (manifoldModel (k + 1))) ∧
    (𝓡∂ 1) ((chartData hg (w : Cut g)).chart w).2 ∈ frontier (range (𝓡∂ 1))
  rw [h1, h2, Novikov.WallSurgery.Normal.frontier_range_manifoldModel_succ,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact ⟨hx, rfl⟩

section Side

variable (Φ : BoundaryFlow g) {B' : CompactManifold.{u} (closedModel k)}
  (γ : BoundaryParametrization B' (fibre hg))

def point (b : B') : M := (γ b : {m : M // g m = 1}).1

theorem point_mem_boundary (b : B') :
    point hg γ b ∈ (manifoldModel (k + 2)).boundary M := by
  refine (mem_boundary_fibre_iff hg (γ b)).1 ?_
  rw [← γ.range_eq]
  exact mem_range_self b

theorem angle_point (b : B') (t : ℝ) : g (Φ.map (point hg γ b) t) = Circle.exp t :=
  Φ.angle_boundary (γ b : {m : M // g m = 1}) (point_mem_boundary hg γ b) t

theorem exists_eq_point {y : M} (hy : y ∈ (manifoldModel (k + 2)).boundary M) (h : g y = 1) :
    ∃ b, point hg γ b = y := by
  have h1 : (show fibre hg from (⟨y, h⟩ : {m : M // g m = 1})) ∈
      (manifoldModel (k + 1)).boundary (fibre hg).carrier :=
    (mem_boundary_fibre_iff hg _).2 hy
  rw [← γ.range_eq] at h1
  obtain ⟨b, hb⟩ := h1
  exact ⟨b, congrArg (fun z : {m : M // g m = 1} => z.1) hb⟩

theorem injective_point : Injective (point hg γ) := fun _ _ h =>
  γ.isSmoothEmbedding.isEmbedding.injective (Subtype.ext h)

theorem contMDiff_point :
    ContMDiff (closedModel k) (manifoldModel (k + 2)) ∞ (point hg γ) :=
  (contMDiff_fibre_val hg).comp γ.isSmoothEmbedding.contMDiff

theorem exists_monodromy (t : ℝ) (ht : Circle.exp t = 1) (ht' : Circle.exp (-t) = 1) :
    ∃ ψ : B' ≃ₘ⟮closedModel k, closedModel k⟯ B',
      ∀ b, point hg γ (ψ b) = Φ.map (point hg γ b) t := by
  have h (s : ℝ) (hs : Circle.exp s = 1) (b : B') :
      ∃ b', point hg γ b' = Φ.map (point hg γ b) s :=
    exists_eq_point hg γ ((Φ.mem_boundary _ _).2 (point_mem_boundary hg γ b))
      (by rw [angle_point, hs])
  choose f hf using h t ht
  choose f' hf' using h (-t) ht'
  have hsm (s : ℝ) (q : B' → B') (hq : ∀ b, point hg γ (q b) = Φ.map (point hg γ b) s) :
      ContMDiff (closedModel k) (closedModel k) ∞ q := by
    refine Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding
      γ.isSmoothEmbedding ?_
    refine fun b => contMDiffAt_into_fibre hg (h := fun b => γ (q b)) ?_ ?_
    · refine (IsInducing.subtypeVal.continuousAt_iff
        (f := fun b => (γ (q b) : {m : M // g m = 1}))).2 ?_
      exact (((Φ.contMDiff_slice s).comp (contMDiff_point hg γ)).continuous.continuousAt
        ).congr (Eventually.of_forall fun x => (hq x).symm)
    · have : (fun b => (γ (q b) : {m : M // g m = 1}).1) =
          fun b => Φ.map (point hg γ b) s := funext hq
      rw [this]
      exact ((Φ.contMDiff_slice s).comp (contMDiff_point hg γ)).contMDiffAt
  refine ⟨⟨⟨f, f', fun b => ?_, fun b => ?_⟩, hsm t f hf, hsm (-t) f' hf'⟩, hf⟩
  · refine injective_point hg γ ?_
    rw [hf', hf, Φ.map_neg_map]
  · refine injective_point hg γ ?_
    rw [hf, hf', Φ.map_map_neg]

theorem mem_side (b : B') (t : unitInterval) :
    (Φ.map (point hg γ b) (2 * Real.pi * t), 2 * Real.pi * (t : ℝ)) ∈ cutSet g := by
  have hpi := Real.pi_pos
  refine ⟨(angle_point hg Φ γ b _).symm, mul_nonneg (by positivity) t.2.1, ?_⟩
  exact mul_le_of_le_one_right (by positivity) t.2.2

def side (p : B' × unitInterval) : total hg :=
  (show Cut g from ⟨_, mem_side hg Φ γ p.1 p.2⟩)

theorem side_val (p : B' × unitInterval) :
    (side hg Φ γ p : Cut g).1 =
      (Φ.map (point hg γ p.1) (2 * Real.pi * p.2), 2 * Real.pi * (p.2 : ℝ)) := rfl

theorem side_fst_mem_boundary (p : B' × unitInterval) :
    (side hg Φ γ p : Cut g).1.1 ∈ (manifoldModel (k + 2)).boundary M :=
  (Φ.mem_boundary _ _).2 (point_mem_boundary hg γ p.1)

theorem continuous_side : Continuous (side hg Φ γ) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun p : B' × unitInterval => 2 * Real.pi * (p.2 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_snd)
  exact (Φ.continuous.comp (((contMDiff_point hg γ).continuous.comp continuous_fst).prodMk
    h)).prodMk h

theorem injective_side : Injective (side hg Φ γ) := by
  intro p q h
  have h1 := congrArg (fun w : Cut g => w.1) h
  change (side hg Φ γ p : Cut g).1 = (side hg Φ γ q : Cut g).1 at h1
  rw [side_val, side_val, Prod.mk.injEq] at h1
  obtain ⟨h1, h2⟩ := h1
  have hpi := Real.pi_pos
  have h3 : p.2 = q.2 := Subtype.ext (mul_left_cancel₀ (by positivity) h2)
  have h4 := congrArg (fun x => Φ.map x (-(2 * Real.pi * (p.2 : ℝ)))) h1
  change Φ.map (Φ.map (point hg γ p.1) (2 * Real.pi * p.2)) (-(2 * Real.pi * p.2)) =
    Φ.map (Φ.map (point hg γ q.1) (2 * Real.pi * q.2)) (-(2 * Real.pi * p.2)) at h4
  rw [Φ.map_neg_map, h3, Φ.map_neg_map] at h4
  exact Prod.ext (injective_point hg γ h4) h3

theorem side_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞
      (side hg Φ γ) := by
  have hc := continuous_side hg Φ γ
  have : T2Space (total hg) := inferInstance
  refine ⟨?_, (hc.isClosedEmbedding (injective_side hg Φ γ)).isEmbedding⟩
  have hi := γ.isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement
  refine Manifold.IsImmersionOfComplement.isImmersion
    (F := γ.isSmoothEmbedding.isImmersion.complement) fun x₀ => ?_
  set F := γ.isSmoothEmbedding.isImmersion.complement
  set h := hi x₀.1 with hh
  obtain ⟨ε, hε, hεc, hεs⟩ : ∃ ε : Endpoint, (ε = lowerEnd ∨ ε = upperEnd) ∧
      ε.coord (2 * Real.pi * x₀.2) < 2 * Real.pi ∧
      ∀ (t : unitInterval) (v : EuclideanSpace ℝ (Fin 1)),
        (chartAt (EuclideanHalfSpace 1) x₀.2).extend (𝓡∂ 1) t = v →
          ε.coord (2 * Real.pi * t) = 2 * Real.pi * v 0 := by
    have hpi := Real.pi_pos
    by_cases ht : (x₀.2 : ℝ) < 1
    · refine ⟨lowerEnd, Or.inl rfl, ?_, fun t v hv => ?_⟩
      · change 1 * (2 * Real.pi * x₀.2 - 0) < 2 * Real.pi
        rw [one_mul, sub_zero]
        exact mul_lt_of_lt_one_right (by positivity) ht
      · have hc : chartAt (EuclideanHalfSpace 1) x₀.2 = IccLeftChart (0 : ℝ) 1 := by
          rw [Icc_chartedSpaceChartAt, ite_eq_left ht]
        rw [hc] at hv
        have h0 : v 0 = (t : ℝ) - 0 := by
          rw [← hv]
          rfl
        change 1 * (2 * Real.pi * t - 0) = 2 * Real.pi * v 0
        rw [h0, one_mul, sub_zero, sub_zero]
    · have h1 : (x₀.2 : ℝ) = 1 := le_antisymm x₀.2.2.2 (not_lt.1 ht)
      refine ⟨upperEnd, Or.inr rfl, ?_, fun t v hv => ?_⟩
      · change -1 * (2 * Real.pi * x₀.2 - 2 * Real.pi) < 2 * Real.pi
        rw [h1, mul_one, sub_self, mul_zero]
        positivity
      · have hc : chartAt (EuclideanHalfSpace 1) x₀.2 = IccRightChart (0 : ℝ) 1 := by
          rw [Icc_chartedSpaceChartAt, ite_eq_right ht]
        rw [hc] at hv
        have h0 : v 0 = 1 - (t : ℝ) := by
          rw [← hv]
          rfl
        change -1 * (2 * Real.pi * t - 2 * Real.pi) = 2 * Real.pi * v 0
        rw [h0]
        ring
  set y₀ : {m : M // g m = 1} := γ x₀.1 with hy₀
  set ψ := flowChart hg Φ h.codChart ε hε y₀ with hψ
  set c := chartAt (EuclideanHalfSpace 1) x₀.2 with hc'
  have hpi := Real.pi_pos
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let e₁ : (((Fin k → ℝ) × E₁) × F) ≃L[ℝ] (((Fin k → ℝ) × F) × E₁) :=
    (ContinuousLinearEquiv.prodAssoc ℝ (Fin k → ℝ) E₁ F).trans
      (((ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)).prodCongr
        (ContinuousLinearEquiv.prodComm ℝ E₁ F)).trans
          (ContinuousLinearEquiv.prodAssoc ℝ (Fin k → ℝ) F E₁).symm)
  let e₂ : E₁ ≃L[ℝ] E₁ :=
    (LinearEquiv.smulOfNeZero ℝ E₁ (2 * Real.pi) (by positivity)).toContinuousLinearEquiv
  have hb : point hg γ x₀.1 ∈ (manifoldModel (k + 2)).boundary M :=
    point_mem_boundary hg γ x₀.1
  have hret (b : B') (t : unitInterval) :
      retract hg Φ y₀ (side hg Φ γ (b, t)) = (γ b : {m : M // g m = 1}) := by
    have hV : (side hg Φ γ (b, t) : Cut g).1.1 ∈ Φ.V :=
      Φ.boundary_subset_V (side_fst_mem_boundary hg Φ γ (b, t))
    refine Subtype.ext ?_
    rw [retract_val hg Φ y₀ hV]
    exact Φ.map_neg_map (point hg γ b) _
  have hsrc : side hg Φ γ x₀ ∈ ψ.source := by
    refine ⟨Φ.boundary_subset_V (side_fst_mem_boundary hg Φ γ x₀), ?_, hεc⟩
    rw [hret x₀.1 x₀.2]
    exact h.mem_codChart_source
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
    (e₁.trans (h.equiv.prodCongr e₂)) (h.domChart.prod c) ψ
    ⟨h.mem_domChart_source, mem_chart_source _ x₀.2⟩ hsrc
    (IsManifold.mem_maximalAtlas_prod h.domChart_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x₀.2))
    (flowChart_mem_maximalAtlas hg Φ h.codChart ε hε y₀ h.codChart_mem_maximalAtlas)
    fun v hv => ?_
  rw [OpenPartialHomeomorph.extend_prod, PartialEquiv.prod_target] at hv
  set b := (h.domChart.extend (closedModel k)).symm v.1 with hbdef
  set t := (c.extend (𝓡∂ 1)).symm v.2 with htdef
  have hsymm : ((h.domChart.prod c).extend ((closedModel k).prod (𝓡∂ 1))).symm v = (b, t) := by
    rw [OpenPartialHomeomorph.extend_prod, PartialEquiv.prod_symm]
    rfl
  have h1 : manifoldModel (k + 1) (h.codChart (γ b)) = h.equiv (v.1, 0) := h.writtenInCharts hv.1
  have h2 : c.extend (𝓡∂ 1) t = v.2 := (c.extend (𝓡∂ 1)).right_inv hv.2
  have h3 := model_flowToY hg Φ h.codChart ε hε y₀ (side hg Φ γ (b, t))
  rw [hret b t] at h3
  change cobordismModel (k + 1) (flowToY hg Φ h.codChart ε y₀ (side hg Φ γ
    (((h.domChart.prod c).extend ((closedModel k).prod (𝓡∂ 1))).symm v))) = _
  rw [hsymm, h3, h1]
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change (EuclideanSpace.single (0 : Fin 1) (ε.coord (2 * Real.pi * t))) 0 =
    2 * Real.pi * v.2 0
  rw [PiLp.single_eq_same, hεs t v.2 h2]

theorem boundary_total :
    (cobordismModel (k + 1)).boundary (total hg) =
      range (lower hg) ∪ range (side hg Φ γ) ∪ range (upper hg) := by
  ext w
  change (cobordismModel (k + 1)).IsBoundaryPoint w ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_total_iff hg _ w (mem_chartData_source hg (w : Cut g))]
  have hlow : w ∈ range (lower hg) ↔ (w : Cut g).1.2 = 0 := by
    constructor
    · rintro ⟨m, rfl⟩
      rfl
    · intro h₀
      have hm : g (w : Cut g).1.1 = 1 := by rw [← (w : Cut g).2.1, h₀, Circle.exp_zero]
      exact ⟨(⟨_, hm⟩ : {m : M // g m = 1}), Subtype.ext (Prod.ext rfl h₀.symm)⟩
  have hup : w ∈ range (upper hg) ↔ (w : Cut g).1.2 = 2 * Real.pi := by
    constructor
    · rintro ⟨m, rfl⟩
      rfl
    · intro h₁
      have hm : g (w : Cut g).1.1 = 1 := by rw [← (w : Cut g).2.1, h₁, Circle.exp_two_pi]
      exact ⟨(⟨_, hm⟩ : {m : M // g m = 1}), Subtype.ext (Prod.ext rfl h₁.symm)⟩
  rw [mem_union, mem_union, hlow, hup]
  by_cases h₀ : (w : Cut g).1.2 = 0
  · have hm : g (w : Cut g).1.1 = 1 := by rw [← (w : Cut g).2.1, h₀, Circle.exp_zero]
    refine iff_of_true (fun h => ?_) (Or.inl (Or.inl h₀))
    rw [chartData_of_eq_zero hg _ h₀ hm] at h
    have h2 := h.2
    change 0 < 1 * (adaptedChart hg ⟨_, hm⟩ (w : Cut g).1.1).1 (Fin.last (k + 1)) + 0 at h2
    rw [one_mul, add_zero, adaptedChart_last hg _ (mem_adaptedChart_source hg _),
      (eq_one_iff_angle_eq_zero g _).1 hm] at h2
    exact lt_irrefl _ h2
  by_cases h₁ : (w : Cut g).1.2 = 2 * Real.pi
  · have hm : g (w : Cut g).1.1 = 1 := by rw [← (w : Cut g).2.1, h₁, Circle.exp_two_pi]
    refine iff_of_true (fun h => ?_) (Or.inr h₁)
    rw [chartData_of_eq_two_pi hg _ h₁ hm] at h
    have h2 := h.2
    change 0 < -1 * (adaptedChart hg ⟨_, hm⟩ (w : Cut g).1.1).1 (Fin.last (k + 1)) + 0 at h2
    rw [adaptedChart_last hg _ (mem_adaptedChart_source hg _),
      (eq_one_iff_angle_eq_zero g _).1 hm, mul_zero, add_zero] at h2
    exact lt_irrefl _ h2
  rw [chartData_of_interior hg _ h₀ h₁]
  have h2 : 0 < (interiorData hg (w : Cut g)).sign *
      ((interiorData hg (w : Cut g)).e (w : Cut g).1.1).1 (Fin.last (k + 1)) +
      (interiorData hg (w : Cut g)).shift := by
    change 0 < 1 * (chartAt (ManifoldHalfSpace (k + 2)) (w : Cut g).1.1 (w : Cut g).1.1).1
        (Fin.last (k + 1)) +
      (1 - (chartAt (ManifoldHalfSpace (k + 2)) (w : Cut g).1.1 (w : Cut g).1.1).1
        (Fin.last (k + 1)))
    rw [one_mul, add_sub_cancel]
    exact one_pos
  rw [and_iff_left h2]
  have h3 := mem_boundary_iff_coordinate (W := M.carrier)
    (chart_mem_atlas (ManifoldHalfSpace (k + 2)) (w : Cut g).1.1)
    (mem_chart_source (ManifoldHalfSpace (k + 2)) (w : Cut g).1.1)
  have h4 : ¬0 < (chartAt (ManifoldHalfSpace (k + 2)) (w : Cut g).1.1 (w : Cut g).1.1).1 0 ↔
      (w : Cut g).1.1 ∈ (manifoldModel (k + 2)).boundary M := by
    rw [h3, not_lt]
    exact ⟨fun h => le_antisymm h
      ((chartAt (ManifoldHalfSpace (k + 2)) (w : Cut g).1.1 (w : Cut g).1.1).2 0 rfl),
      fun h => h.le⟩
  refine h4.trans ⟨fun hb => Or.inl (Or.inr ?_), fun h => ?_⟩
  · have hpi := Real.pi_pos
    set t : ℝ := (w : Cut g).1.2 with ht
    have htm := (w : Cut g).2.2
    have hy : Φ.map (w : Cut g).1.1 (-t) ∈ (manifoldModel (k + 2)).boundary M :=
      (Φ.mem_boundary _ _).2 hb
    have hgy : g (Φ.map (w : Cut g).1.1 (-t)) = 1 := by
      rw [Φ.angle_back (Φ.boundary_subset_V hb) htm, ← (w : Cut g).2.1, ← ht, mul_inv_cancel]
    obtain ⟨b, hb'⟩ := exists_eq_point hg γ hy hgy
    have hs : t / (2 * Real.pi) ∈ unitInterval :=
      ⟨div_nonneg htm.1 (by positivity), (div_le_one (by positivity)).2 htm.2⟩
    refine ⟨(b, ⟨_, hs⟩), Subtype.ext ?_⟩
    have e : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ _ (by positivity)
    change (Φ.map (point hg γ b) (2 * Real.pi * (t / (2 * Real.pi))),
      2 * Real.pi * (t / (2 * Real.pi))) = (w : Cut g).1
    rw [e, hb', Φ.map_map_neg]
  · rcases h with (h | ⟨p, rfl⟩) | h
    · exact (h₀ h).elim
    · exact side_fst_mem_boundary hg Φ γ p
    · exact (h₁ h).elim

theorem side_zero (b : B') : side hg Φ γ (b, 0) = lower hg (γ b) := by
  refine Subtype.ext ?_
  change (Φ.map (point hg γ b) (2 * Real.pi * 0), 2 * Real.pi * (0 : ℝ)) = (point hg γ b, 0)
  rw [mul_zero, Φ.zero]

theorem eq_zero_of_side_mem_lower (p : B' × unitInterval)
    (h : side hg Φ γ p ∈ range (lower hg)) : p.2 = 0 := by
  obtain ⟨m, hm⟩ := h
  have h1 := congrArg (fun w : Cut g => w.1.2) hm
  change 0 = 2 * Real.pi * (p.2 : ℝ) at h1
  have hpi := Real.pi_pos
  exact Subtype.ext ((mul_eq_zero.1 h1.symm).resolve_left (by positivity))

theorem eq_one_of_side_mem_upper (p : B' × unitInterval)
    (h : side hg Φ γ p ∈ range (upper hg)) : p.2 = 1 := by
  obtain ⟨m, hm⟩ := h
  have h1 := congrArg (fun w : Cut g => w.1.2) hm
  change 2 * Real.pi = 2 * Real.pi * (p.2 : ℝ) at h1
  have hpi := Real.pi_pos
  refine Subtype.ext (mul_left_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity) ?_)
  change 2 * Real.pi * (p.2 : ℝ) = 2 * Real.pi * 1
  rw [mul_one, ← h1]

variable (ψ : B' ≃ₘ⟮closedModel k, closedModel k⟯ B')
  (hψ : ∀ b, point hg γ (ψ b) = Φ.map (point hg γ b) (2 * Real.pi))

def upperParametrization : BoundaryParametrization B' (fibre hg) :=
  ⟨γ.toFun ∘ ψ, isSmoothEmbedding_comp_diffeo γ.isSmoothEmbedding ψ,
    (ψ.toEquiv.surjective.range_comp γ.toFun).trans γ.range_eq⟩

include hψ in
theorem side_one (b : B') : side hg Φ γ (b, 1) = upper hg (upperParametrization hg γ ψ b) := by
  refine Subtype.ext ?_
  change (Φ.map (point hg γ b) (2 * Real.pi * 1), 2 * Real.pi * (1 : ℝ)) =
    (point hg γ (ψ b), 2 * Real.pi)
  rw [mul_one, hψ]

theorem isCorner_side_zero (b : B') :
    IsCorner (n := k + 1) (W := (total hg).carrier) (side hg Φ γ (b, 0)) := by
  rw [side_zero]
  have hm : (γ b : {m : M // g m = 1}).1 ∈ (manifoldModel (k + 2)).boundary M :=
    point_mem_boundary hg γ b
  refine isCorner_of_chart hg _
    (Fin.init (adaptedChart hg (γ b) (γ b : {m : M // g m = 1}).1).1) ?_ ?_
  · have e := chartData_of_eq_zero hg (lowerPoint (g := g) (γ b)) rfl
      (γ b : {m : M // g m = 1}).2
    change cobordismModel (k + 1)
      ((chartData hg (lowerPoint (g := g) (γ b))).chart (lowerPoint (g := g) (γ b))) = _
    rw [e]
    exact model_lower_chart hg (γ b)
  · exact (mem_boundary_iff_adaptedChart hg (γ b) (mem_adaptedChart_source hg (γ b))).1 hm

include hψ in
theorem isCorner_side_one (b : B') :
    IsCorner (n := k + 1) (W := (total hg).carrier) (side hg Φ γ (b, 1)) := by
  rw [side_one hg Φ γ ψ hψ]
  have hm : (γ (ψ b) : {m : M // g m = 1}).1 ∈ (manifoldModel (k + 2)).boundary M :=
    point_mem_boundary hg γ (ψ b)
  refine isCorner_of_chart hg _
    (Fin.init (adaptedChart hg (γ (ψ b)) (γ (ψ b) : {m : M // g m = 1}).1).1) ?_ ?_
  · have e := chartData_of_eq_two_pi hg (upperPoint (g := g) (γ (ψ b))) rfl
      (γ (ψ b) : {m : M // g m = 1}).2
    change cobordismModel (k + 1)
      ((chartData hg (upperPoint (g := g) (γ (ψ b)))).chart
        (upperPoint (g := g) (γ (ψ b)))) = _
    rw [e]
    exact model_upper_chart hg (γ (ψ b))
  · exact (mem_boundary_iff_adaptedChart hg (γ (ψ b))
      (mem_adaptedChart_source hg (γ (ψ b)))).1 hm

def cutCobordism : RelativeCobordism (fibre hg) (fibre hg) B' where
  boundary₀ := γ
  boundary₁ := upperParametrization hg γ ψ
  total := total hg
  lower := lower hg
  upper := upper hg
  side := side hg Φ γ
  lower_isSmoothEmbedding := lower_isSmoothEmbedding hg
  upper_isSmoothEmbedding := upper_isSmoothEmbedding hg
  side_isSmoothEmbedding := side_isSmoothEmbedding hg Φ γ
  disjoint_lower_upper := disjoint_lower_upper hg
  side_zero := side_zero hg Φ γ
  side_one := side_one hg Φ γ ψ hψ
  eq_zero_of_side_mem_lower := eq_zero_of_side_mem_lower hg Φ γ
  eq_one_of_side_mem_upper := eq_one_of_side_mem_upper hg Φ γ
  boundary_total := boundary_total hg Φ γ
  isCorner_side_zero := isCorner_side_zero hg Φ γ
  isCorner_side_one := isCorner_side_one hg Φ γ ψ hψ

end Side

end Novikov.Fibering.ChapterVI
