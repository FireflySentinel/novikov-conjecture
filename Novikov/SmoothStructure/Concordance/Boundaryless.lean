module

public import Novikov.SmoothStructure.Product.Majorize
public import Novikov.SmoothStructure.Collar.Sliding
public import Novikov.SmoothStructure.Concordance.Model
public import Novikov.SmoothStructure.Concordance.Turn

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure

theorem pos_of_euclidean_chart {k : ℕ} {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ManifoldHalfSpace (k + 1)))
    (φ : OpenPartialHomeomorph X (Fin (k + 1) → ℝ)) {z : X} (he : z ∈ e.source)
    (hφ : z ∈ φ.source) : 0 < (e z).1 0 := by
  set W := φ.target ∩ φ.symm ⁻¹' e.source with hW
  have Wo : IsOpen W := φ.isOpen_inter_preimage_symm e.open_source
  set f : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun v => (e (φ.symm v)).1 with hf
  have fc : ContinuousOn f W :=
    continuous_subtype_val.comp_continuousOn (e.continuousOn.comp
      (φ.continuousOn_symm.mono inter_subset_left) fun v hv => hv.2)
  have fi : InjOn f W := fun a ha b hb h => by
    have h' : e (φ.symm a) = e (φ.symm b) := Subtype.ext h
    have := e.injOn ha.2 hb.2 h'
    exact φ.symm.injOn ha.1 hb.1 this
  have o := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl fc fi Wo
  have m : f (φ z) ∈ f '' W := by
    refine mem_image_of_mem _ ⟨φ.map_source hφ, ?_⟩
    rw [mem_preimage, φ.left_inv hφ]
    exact he
  have e' : f (φ z) = (e z).1 := by
    change (e (φ.symm (φ z))).1 = _
    rw [φ.left_inv hφ]
  obtain ⟨r, r0, sub⟩ := Metric.isOpen_iff.1 o _ m
  have p : f (φ z) - Pi.single 0 (r / 2) ∈ ball (f (φ z)) r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Pi.norm_single,
      Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨v, -, hv⟩ := sub p
  have nn : 0 ≤ f v 0 := (e (φ.symm v)).2 0 rfl
  rw [hv, Pi.sub_apply, Pi.single_eq_same, e'] at nn
  linarith

theorem pos_of_euclidean_corner_chart {k : ℕ} {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)))
    (φ : OpenPartialHomeomorph X ((Fin (k + 1) → ℝ) × ℝ)) {z : X} (he : z ∈ e.source)
    (hφ : z ∈ φ.source) : 0 < Collaring.time (e z).2 := by
  set W := φ.target ∩ φ.symm ⁻¹' e.source with hW
  have Wo : IsOpen W := φ.isOpen_inter_preimage_symm e.open_source
  set f : (Fin (k + 1) → ℝ) × ℝ → (Fin (k + 1) → ℝ) × ℝ :=
    fun v => ((e (φ.symm v)).1.1, Collaring.time (e (φ.symm v)).2) with hf
  have ec : ContinuousOn (fun v => e (φ.symm v)) W :=
    e.continuousOn.comp (φ.continuousOn_symm.mono inter_subset_left) fun v hv => hv.2
  have c1 : Continuous fun p : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
      (p.1.1, Collaring.time p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (Collaring.continuous_time.comp continuous_snd)
  have fc : ContinuousOn f W := c1.comp_continuousOn ec
  have fi : InjOn f W := fun a ha b hb h => by
    have h1 : (e (φ.symm a)).1 = (e (φ.symm b)).1 := Subtype.ext (congrArg Prod.fst h)
    have h2 : (e (φ.symm a)).2 = (e (φ.symm b)).2 := by
      have := congrArg (fun q => Collaring.atTime q.2) h
      simpa only [hf, Collaring.atTime_time] using this
    have := e.injOn ha.2 hb.2 (Prod.ext h1 h2)
    exact φ.symm.injOn ha.1 hb.1 this
  have o := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl fc fi Wo
  have m : f (φ z) ∈ f '' W := by
    refine mem_image_of_mem _ ⟨φ.map_source hφ, ?_⟩
    rw [mem_preimage, φ.left_inv hφ]
    exact he
  have e' : (f (φ z)).2 = Collaring.time (e z).2 := by
    change Collaring.time (e (φ.symm (φ z))).2 = _
    rw [φ.left_inv hφ]
  obtain ⟨r, r0, sub⟩ := Metric.isOpen_iff.1 o _ m
  have p : ((f (φ z)).1, (f (φ z)).2 - r / 2) ∈ ball (f (φ z)) r := by
    rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < r / 2)]
    linarith
  obtain ⟨v, -, hv⟩ := sub p
  have nn : 0 ≤ (f v).2 := Collaring.time_nonneg _
  rw [hv] at nn
  change 0 ≤ (f (φ z)).2 - r / 2 at nn
  rw [e'] at nn
  linarith

theorem exists_euclidean_chart {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
    (hb : (manifoldModel (n + 1)).boundary M = ∅) (x : M) :
    ∃ c : OpenPartialHomeomorph M (Fin (n + 1) → ℝ), x ∈ c.source := by
  set e := chartAt (ManifoldHalfSpace (n + 1)) x with he
  have xs : x ∈ e.source := mem_chart_source _ x
  set O := e.source ∩ e ⁻¹' {v : ManifoldHalfSpace (n + 1) | 0 < v.1 0} with hO
  have Oo : IsOpen O := e.isOpen_inter_preimage
    (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val))
  have pos : 0 < (e x).1 0 := by
    have nb : x ∉ (manifoldModel (n + 1)).boundary M := by
      rw [hb]
      exact fun h => h
    refine ((e x).2 0 rfl).lt_of_ne fun h => nb ?_
    rw [mem_boundary_iff_of_chart xs, (manifoldModel (n + 1)).isClosed_range.frontier_eq]
    refine ⟨mem_range_self _, fun hi => ?_⟩
    obtain ⟨r, r0, sub⟩ := Metric.isOpen_iff.1 isOpen_interior _ hi
    have q : manifoldModel (n + 1) (e x) - Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (r / 2)
        ∈ ball (manifoldModel (n + 1) (e x)) r := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Pi.norm_single,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have m := interior_subset (sub q)
    rw [SmoothCobordism.MorseExistence.range_manifoldModel] at m
    change 0 ≤ (e x).1 0 - (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (r / 2)) 0 at m
    rw [Pi.single_eq_same, ← h] at m
    linarith
  have inv : ∀ v : Fin (n + 1) → ℝ, 0 < v 0 →
      ((manifoldModel (n + 1)).symm v).1 = v := fun v hv => by
    refine (manifoldModel (n + 1)).right_inv ?_
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    exact hv.le
  refine ⟨
    { toFun := fun y => (e y).1
      invFun := fun v => e.symm ((manifoldModel (n + 1)).symm v)
      source := O
      target := {v | 0 < v 0} ∩ (manifoldModel (n + 1)).symm ⁻¹' e.target
      map_source' := fun y hy => ⟨hy.2, by
        change (manifoldModel (n + 1)).symm (manifoldModel (n + 1) (e y)) ∈ e.target
        rw [(manifoldModel (n + 1)).left_inv]
        exact e.map_source hy.1⟩
      map_target' := fun v hv => ⟨e.map_target hv.2, by
        change 0 < (e (e.symm ((manifoldModel (n + 1)).symm v))).1 0
        rw [e.right_inv hv.2, inv v hv.1]
        exact hv.1⟩
      left_inv' := fun y hy => by
        change e.symm ((manifoldModel (n + 1)).symm (manifoldModel (n + 1) (e y))) = y
        rw [(manifoldModel (n + 1)).left_inv]
        exact e.left_inv hy.1
      right_inv' := fun v hv => by
        rw [e.right_inv hv.2, inv v hv.1]
      open_source := Oo
      open_target := (isOpen_lt continuous_const (continuous_apply 0)).inter
        (e.open_target.preimage (manifoldModel (n + 1)).continuous_symm)
      continuousOn_toFun := continuous_subtype_val.comp_continuousOn
        (e.continuousOn.mono inter_subset_left)
      continuousOn_invFun := e.continuousOn_symm.comp
        (manifoldModel (n + 1)).continuous_symm.continuousOn fun v hv => hv.2 }, xs, pos⟩

namespace DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem smooth_transport (σ : DiffStructure I M) (φ : ModelTransfer I J)
    (cov : ∀ x : M, ∃ e ∈ σ.atlas, x ∈ e.source ∧ e x ∈ φ.source) :
    σ.Smooth (σ.transport φ cov) id ∧ (σ.transport φ cov).Smooth σ id := by
  constructor
  · refine smooth_of_charts fun x => ?_
    obtain ⟨e, he, hx, hx'⟩ := cov x
    refine ⟨e, he, _, σ.mem_transport φ cov he, φ.toOpenPartialHomeomorph, hx,
      φ.smooth.contMDiffAt (φ.open_source.mem_nhds hx'), ?_, ?_⟩
    · exact (e.trans φ.toOpenPartialHomeomorph).map_source ⟨hx, hx'⟩
    · filter_upwards [(e.trans φ.toOpenPartialHomeomorph).open_source.mem_nhds
        (show x ∈ (e.trans φ.toOpenPartialHomeomorph).source from ⟨hx, hx'⟩)] with y hy
      exact ((e.trans φ.toOpenPartialHomeomorph).left_inv hy).symm
  · refine smooth_of_charts fun x => ?_
    obtain ⟨e, he, hx, hx'⟩ := cov x
    have m : x ∈ (e.trans φ.toOpenPartialHomeomorph).source := ⟨hx, hx'⟩
    have v : (e.trans φ.toOpenPartialHomeomorph) x = φ.toOpenPartialHomeomorph (e x) := rfl
    have back : φ.toOpenPartialHomeomorph.symm ((e.trans φ.toOpenPartialHomeomorph) x) = e x := by
      rw [v]
      exact φ.left_inv hx'
    refine ⟨_, σ.mem_transport φ cov he, e, he, φ.toOpenPartialHomeomorph.symm, m,
      φ.smooth_symm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hx')), ?_, ?_⟩
    · rw [back]
      exact e.map_source hx
    · filter_upwards [(e.trans φ.toOpenPartialHomeomorph).open_source.mem_nhds m] with y hy
      change y = e.symm (φ.toOpenPartialHomeomorph.symm (φ.toOpenPartialHomeomorph (e y)))
      have k : e y ∈ φ.toOpenPartialHomeomorph.source := hy.2
      rw [φ.toOpenPartialHomeomorph.left_inv k, e.left_inv hy.1]

theorem transport_congr {σ τ : DiffStructure I M} (h : σ = τ) (φ : ModelTransfer I J)
    (c : ∀ x : M, ∃ e ∈ σ.atlas, x ∈ e.source ∧ e x ∈ φ.source)
    (d : ∀ x : M, ∃ e ∈ τ.atlas, x ∈ e.source ∧ e x ∈ φ.source) :
    σ.transport φ c = τ.transport φ d := by
  subst h
  rfl

theorem smoothOn_of_local {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    {s : Set M} (h : ∀ x ∈ s, ∃ u : Set M, IsOpen u ∧ x ∈ u ∧ σ.SmoothOn τ f u) :
    σ.SmoothOn τ f s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  intro x hx
  obtain ⟨u, uo, xu, k⟩ := h x hx
  have k' : ContMDiffOn I J ∞ f u := k
  exact (k'.contMDiffAt (uo.mem_nhds xu)).contMDiffWithinAt

theorem smooth_into_restrict {σ : DiffStructure I M} {τ : DiffStructure J N} {V : Opens N}
    {f : M → V} (h : σ.Smooth τ fun x => (f x : N)) : σ.Smooth (τ.restrict V) f := by
  cases isEmpty_or_nonempty V
  · have : IsEmpty M := ⟨fun x => (IsEmpty.false (f x))⟩
    let _ := σ.chartedSpace
    let _ := (τ.restrict V).chartedSpace
    exact fun x => (IsEmpty.false x).elim
  have v : IsOpenEmbedding (Subtype.val : V → N) := V.isOpen.isOpenEmbedding_subtypeVal
  have inv := τ.smoothOn_invFun_comap v
  have q := Smooth.compOn inv v.isOpen_range h fun x => mem_range_self (f x)
  have e : invFun (Subtype.val : V → N) ∘ (fun x => (f x : N)) = f :=
    funext fun x => leftInverse_invFun v.injective (f x)
  rw [e] at q
  exact q

theorem smooth_into_charted {σ : DiffStructure I M} [ChartedSpace H' N] [IsManifold J ∞ N]
    {f : M → N} (h : letI := σ.chartedSpace; ContMDiff I J ∞ f) :
    σ.Smooth (ofChartedSpace J N) f := by
  refine smooth_of_charts fun x => ?_
  obtain ⟨c, hc, hx⟩ := σ.cover x
  let _ := σ.chartedSpace
  have := σ.isManifold
  have mc : c ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas hc
  have mc' : chartAt H' (f x) ∈ IsManifold.maximalAtlas J ∞ N :=
    IsManifold.chart_mem_maximalAtlas _
  have hf := mem_chart_source H' (f x)
  have l := c.left_inv hx
  refine ⟨c, hc, _, mc', chartAt H' (f x) ∘ f ∘ c.symm, hx, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp (I' := J) (c x) ?_ (ContMDiffAt.comp (I' := I) (c x) ?_
      (contMDiffAt_symm_of_mem_maximalAtlas mc (c.map_source hx)))
    · change ContMDiffAt J J ∞ (chartAt H' (f x)) (f (c.symm (c x)))
      rw [l]
      exact contMDiffAt_of_mem_maximalAtlas mc' hf
    · exact h _
  · change chartAt H' (f x) (f (c.symm (c x))) ∈ (chartAt H' (f x)).target
    rw [l]
    exact (chartAt H' (f x)).map_source hf
  · have e2 : ∀ᶠ y in 𝓝 x, f y ∈ (chartAt H' (f x)).source :=
      h.continuous.continuousAt.preimage_mem_nhds ((chartAt H' (f x)).open_source.mem_nhds hf)
    filter_upwards [c.open_source.mem_nhds hx, e2] with y h1 h2
    rw [comp_apply, comp_apply, c.left_inv h1, (chartAt H' (f x)).left_inv h2]

theorem smooth_into_interval {σ : DiffStructure I M} {f : M → unitInterval}
    (h : σ.Smooth Windowblind.lineStructure fun x => (f x : ℝ)) : σ.Smooth interval f := by
  refine smooth_into_charted ?_
  have h' := (smooth_vector_iff σ _).1 h
  let _ := σ.chartedSpace
  have e : f = projIcc 0 1 zero_le_one ∘ fun x => (f x : ℝ) :=
    funext fun x => (projIcc_val zero_le_one (f x)).symm
  have k : ContMDiff I (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one ∘ fun x => (f x : ℝ)) :=
    contMDiffOn_projIcc.comp_contMDiff h' fun x => (f x).2
  rw [← e] at k
  exact k

theorem smooth_interval_val : interval.Smooth Windowblind.lineStructure
    (fun t : unitInterval => (t : ℝ)) :=
  smooth_ofChartedSpace contMDiff_subtypeVal_Icc

theorem exists_glue_of_local {I : ModelWithCorners ℝ E H} {ι : Type*} (W : ι → Opens M)
    (cov : ∀ x, ∃ i, x ∈ W i) (ρ : ∀ i, DiffStructure I (W i))
    (compat : ∀ i j x, x ∈ W i → x ∈ W j → ∃ (O : Opens M) (hi : O ≤ W i) (hj : O ≤ W j),
      x ∈ O ∧ (ρ i).comap (Opens.inclusion hi) (Opens.isOpenEmbedding_of_le hi)
        = (ρ j).comap (Opens.inclusion hj) (Opens.isOpenEmbedding_of_le hj)) :
    ∃ σ : DiffStructure I M, ∀ i, σ.restrict (W i) = ρ i := by
  refine exists_glue W cov ρ fun i j => ?_
  set Z : Opens M := W i ⊓ W j with hZ
  choose O hi hj xO eq using fun z : Z => compat i j z.1 z.2.1 z.2.2
  let Q : Z → Opens Z := fun z =>
    ⟨Subtype.val ⁻¹' (O z : Set M), (O z).isOpen.preimage continuous_subtype_val⟩
  refine eq_of_restrict_cover Q (fun z => ⟨z, xO z⟩) fun z => ?_
  let k : Q z → O z := fun w => ⟨w.1.1, w.2⟩
  have ko : IsOpenEmbedding k := by
    refine IsOpenEmbedding.of_comp k (O z).isOpen.isOpenEmbedding_subtypeVal ?_
    exact Z.isOpen.isOpenEmbedding_subtypeVal.comp (Q z).isOpen.isOpenEmbedding_subtypeVal
  have := congrArg (fun τ : DiffStructure I (O z) => τ.comap k ko) (eq z)
  simp only [comap_comp] at this
  simp only [DiffStructure.restrict, comap_comp]
  exact this

end DiffStructure

namespace Concordance

open Turning Windowblind

def slide (R q : ℝ) : ℝ := q + (R - 1) * min q (max 0 (3 / 2 - 2 * q))

def unslide (R r : ℝ) : ℝ :=
  if r ≤ R / 2 then r / R else if r ≤ 3 / 4 then (r - 3 * (R - 1) / 2) / (3 - 2 * R) else r

theorem slide_of_le {R q : ℝ} (h : q ≤ 1 / 2) : slide R q = q * R := by
  have e : min q (max 0 (3 / 2 - 2 * q)) = q := by
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  rw [slide, e]
  ring

theorem slide_of_mid {R q : ℝ} (h : 1 / 2 ≤ q) (h' : q ≤ 3 / 4) :
    slide R q = q + (R - 1) * (3 / 2 - 2 * q) := by
  rw [slide, max_eq_right (by linarith), min_eq_right (by linarith)]

theorem slide_of_ge {R q : ℝ} (h : 3 / 4 ≤ q) : slide R q = q := by
  rw [slide, max_eq_left (by linarith), min_eq_right (by linarith), mul_zero, add_zero]

theorem slide_one (q : ℝ) : slide 1 q = q := by rw [slide, sub_self, zero_mul, add_zero]

theorem slide_unslide {R : ℝ} (h : 3 / 4 < R) (h' : R < 5 / 4) (r : ℝ) :
    slide R (unslide R r) = r := by
  have R0 : (0 : ℝ) < R := by linarith
  have d : (0 : ℝ) < 3 - 2 * R := by linarith
  unfold unslide
  split_ifs with a b
  · rw [slide_of_le, div_mul_cancel₀ _ R0.ne']
    rw [div_le_iff₀ R0]
    linarith
  · have lo : 1 / 2 ≤ (r - 3 * (R - 1) / 2) / (3 - 2 * R) := by
      rw [le_div_iff₀ d]
      linarith [not_le.1 a]
    have hi : (r - 3 * (R - 1) / 2) / (3 - 2 * R) ≤ 3 / 4 := by
      rw [div_le_iff₀ d]
      linarith
    have e : ∀ q : ℝ, q + (R - 1) * (3 / 2 - 2 * q) = q * (3 - 2 * R) + 3 * (R - 1) / 2 :=
      fun q => by ring
    rw [slide_of_mid lo hi, e, div_mul_cancel₀ _ d.ne', sub_add_cancel]
  · exact slide_of_ge (not_le.1 b).le

theorem unslide_slide {R : ℝ} (h : 3 / 4 < R) (h' : R < 5 / 4) (q : ℝ) :
    unslide R (slide R q) = q := by
  have R0 : (0 : ℝ) < R := by linarith
  have d : (0 : ℝ) < 3 - 2 * R := by linarith
  unfold unslide
  rcases le_or_gt q (1 / 2) with a | a
  · rw [slide_of_le a]
    have : q * R ≤ R / 2 := by
      have := mul_le_mul_of_nonneg_right a R0.le
      linarith
    rw [ite_eq_left this, mul_div_cancel_right₀ _ R0.ne']
  rcases le_or_gt q (3 / 4) with b | b
  · rw [slide_of_mid a.le b]
    have e : q + (R - 1) * (3 / 2 - 2 * q) = q * (3 - 2 * R) + 3 * (R - 1) / 2 := by ring
    have m1 := mul_lt_mul_of_pos_right a d
    have m2 := mul_le_mul_of_nonneg_right b d.le
    rw [e, ite_eq_right (by linarith), ite_eq_left (by linarith), add_sub_cancel_right,
      mul_div_cancel_right₀ _ d.ne']
  · rw [slide_of_ge b.le, ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem continuous_slide {X : Type*} [TopologicalSpace X] {R q : X → ℝ} (hR : Continuous R)
    (hq : Continuous q) : Continuous fun x => slide (R x) (q x) :=
  hq.add ((hR.sub continuous_const).mul (hq.min (continuous_const.max
    (continuous_const.sub (continuous_const.mul hq)))))

theorem continuous_unslide {X : Type*} [TopologicalSpace X] {R r : X → ℝ} (hR : Continuous R)
    (hr : Continuous r) (h : ∀ x, 3 / 4 < R x) (h' : ∀ x, R x < 5 / 4) :
    Continuous fun x => unslide (R x) (r x) := by
  have R0 : ∀ x, R x ≠ 0 := fun x => by linarith [h x]
  have d : ∀ x, 3 - 2 * R x ≠ 0 := fun x => by linarith [h' x]
  have mid : Continuous fun x => (r x - 3 * (R x - 1) / 2) / (3 - 2 * R x) :=
    (hr.sub ((continuous_const.mul (hR.sub continuous_const)).div_const 2)).div
      (continuous_const.sub (continuous_const.mul hR)) d
  have top : Continuous fun x =>
      if r x ≤ 3 / 4 then (r x - 3 * (R x - 1) / 2) / (3 - 2 * R x) else r x := by
    refine continuous_if_le hr continuous_const mid.continuousOn hr.continuousOn fun x hx => ?_
    have := d x
    rw [hx, div_eq_iff this]
    ring
  refine continuous_if_le hr (hR.div_const 2) (hr.div hR R0).continuousOn top.continuousOn
    fun x hx => ?_
  have h1 := h x
  have h2 := h' x
  rw [ite_eq_left (show r x ≤ 3 / 4 by linarith), hx, div_div_cancel_left' (R0 x)]
  rw [eq_div_iff (d x)]
  field_simp
  ring

def damp (q : ℝ) : unitInterval := projIcc 0 1 zero_le_one (3 - 4 * q)

theorem damp_of_le {q : ℝ} (h : q ≤ 1 / 2) : damp q = 1 := by
  rw [damp, projIcc_of_right_le _ (by linarith)]
  rfl

theorem damp_of_ge {q : ℝ} (h : 3 / 4 ≤ q) : damp q = 0 := by
  rw [damp, projIcc_of_le_left _ (by linarith)]
  rfl

theorem continuous_damp : Continuous damp :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_id))

variable {M : Type*} [TopologicalSpace M]

def line : DiffStructure 𝓘(ℝ, ℝ) ℝ := lineStructure

def strip : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

instance : Nonempty strip := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩

def stripTime (s : strip) : unitInterval := ⟨s.1, s.2.1.le, s.2.2.le⟩

theorem isOpenEmbedding_stripTime : IsOpenEmbedding stripTime := by
  have c : Continuous stripTime := continuous_subtype_val.subtype_mk _
  have e : IsEmbedding stripTime :=
    IsEmbedding.of_comp c continuous_subtype_val IsEmbedding.subtypeVal
  refine ⟨e, ?_⟩
  have r : range stripTime = {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
    refine Subset.antisymm ?_ fun t ht => ⟨⟨t.1, ht⟩, rfl⟩
    rintro _ ⟨s, rfl⟩
    exact s.2
  rw [r]
  exact (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

def inStrip (z : M × strip) : M × unitInterval := (z.1, stripTime z.2)

theorem isOpenEmbedding_inStrip : IsOpenEmbedding (inStrip (M := M)) :=
  IsOpenEmbedding.id.prodMap isOpenEmbedding_stripTime

variable {n : ℕ} [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

theorem cov_strip (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (Θ : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) (M × strip)) (z : M × strip) :
    ∃ e ∈ Θ.atlas, z ∈ e.source ∧ e z ∈ (interiorSecond (manifoldModel (n + 1))).source := by
  obtain ⟨e, he, hz⟩ := Θ.cover z
  obtain ⟨c, hc⟩ := exists_euclidean_chart hb z.1
  have v : IsOpenEmbedding (Subtype.val : strip → ℝ) := strip.isOpen.isOpenEmbedding_subtypeVal
  refine ⟨e, he, hz, mem_univ _, ?_⟩
  exact pos_of_euclidean_corner_chart (k := n) e (c.prod (v.toOpenPartialHomeomorph _)) hz
    ⟨hc, mem_univ _⟩

def stripStructure (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (Θ : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) (M × unitInterval)) :
    DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × strip) :=
  (Θ.comap inStrip isOpenEmbedding_inStrip).transport (interiorSecond (manifoldModel (n + 1)))
    (cov_strip hb _)

theorem stripStructure_prod (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (ρ : DiffStructure (manifoldModel (n + 1)) M) :
    stripStructure hb (ρ.prod interval) = ρ.prod (line.restrict strip) := by
  have v : IsOpenEmbedding stripTime := isOpenEmbedding_stripTime
  have e : (ρ.prod interval).comap inStrip isOpenEmbedding_inStrip
      = ρ.prod (interval.comap stripTime v) := by
    have := comap_prod ρ interval (f := id) (g := stripTime) IsOpenEmbedding.id v
    rw [DiffStructure.comap_id] at this
    exact this
  have c2 : ∀ x : M × strip, ∃ a ∈ (ρ.prod (interval.comap stripTime v)).atlas,
      x ∈ a.source ∧ a x ∈ (interiorSecond (manifoldModel (n + 1))).source :=
    fun x => e ▸ cov_strip hb _ x
  unfold stripStructure
  rw [transport_congr e _ _ c2]
  let _ : ChartedSpace (EuclideanHalfSpace 1) unitInterval := inferInstance
  set d := (v.toOpenPartialHomeomorph stripTime).trans (IccLeftChart 0 1) with hd
  have left : IccLeftChart 0 1 ∈ interval.atlas := by
    change _ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ unitInterval
    refine IsManifold.subset_maximalAtlas ?_
    have h := chart_mem_atlas (EuclideanHalfSpace 1) (0 : unitInterval)
    have k : chartAt (EuclideanHalfSpace 1) (0 : unitInterval) = IccLeftChart 0 1 := by
      rw [Icc_chartedSpaceChartAt]
      exact ite_eq_left (show ((0 : unitInterval) : ℝ) < 1 by norm_num)
    rwa [k] at h
  have dm : d ∈ (interval.comap stripTime v).atlas := interval.mem_atlas_comap v left
  have dt : ∀ s : strip, Collaring.time (d s) = s.1 := fun s => by
    change (IccLeftChart 0 1 (stripTime s)).1 0 = s.1
    change s.1 - 0 = s.1
    rw [sub_zero]
  have ds : ∀ s : strip, s ∈ d.source := fun s => ⟨mem_univ _, s.2.2⟩
  refine eq_transport _ _ _ {a | ∃ c ∈ ρ.atlas, a = c.prod d} ?_ ?_ fun x => ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact prod_mem_atlas _ _ hc dm
  · rintro _ ⟨c, hc, rfl⟩
    have q : d.trans interiorTime.toOpenPartialHomeomorph ∈ (line.restrict strip).atlas := by
      have w : IsOpenEmbedding (Subtype.val : strip → ℝ) := strip.isOpen.isOpenEmbedding_subtypeVal
      have r : OpenPartialHomeomorph.refl ℝ ∈ line.atlas := by
        change _ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ
        refine IsManifold.subset_maximalAtlas ?_
        simp
      have m := line.mem_atlas_comap w r
      rw [OpenPartialHomeomorph.trans_refl] at m
      refine mem_atlas_of_eqOnSource _ m ⟨?_, fun s _ => ?_⟩
      · refine eq_univ_of_forall fun s => ?_
        refine ⟨ds s, ?_⟩
        change 0 < Collaring.time (d s)
        rw [dt]
        exact s.2.1
      · change Collaring.time (d s) = s.1
        exact dt s
    have e' : (c.prod d).trans (interiorSecond (manifoldModel (n + 1))).toOpenPartialHomeomorph
        = c.prod (d.trans interiorTime.toOpenPartialHomeomorph) := by
      change (c.prod d).trans ((OpenPartialHomeomorph.refl _).prod
        interiorTime.toOpenPartialHomeomorph) = _
      rw [OpenPartialHomeomorph.prod_trans, OpenPartialHomeomorph.trans_refl]
    rw [e']
    exact prod_mem_atlas _ _ hc q
  · obtain ⟨c, hc, hx⟩ := ρ.cover x.1
    refine ⟨_, ⟨c, hc, rfl⟩, ⟨hx, ds x.2⟩, mem_univ _, ?_⟩
    change 0 < Collaring.time (d x.2)
    rw [dt]
    exact x.2.2.1

theorem stripStructure_restrict (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (Θ : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) (M × unitInterval))
    (ρ : DiffStructure (manifoldModel (n + 1)) M) {P : Opens (M × unitInterval)}
    (h : Θ.restrict P = (ρ.prod interval).restrict P) {Q : Opens (M × strip)}
    (hQ : ∀ z ∈ Q, inStrip z ∈ P) :
    (stripStructure hb Θ).restrict Q = (ρ.prod (line.restrict strip)).restrict Q := by
  have v : IsOpenEmbedding (Subtype.val : Q → M × strip) := Q.isOpen.isOpenEmbedding_subtypeVal
  have e : (Θ.comap inStrip isOpenEmbedding_inStrip).comap Subtype.val v
      = ((ρ.prod interval).comap inStrip isOpenEmbedding_inStrip).comap Subtype.val v := by
    rw [comap_comp, comap_comp]
    exact comap_eq_of_eq_restrict h _ fun w => hQ _ w.2
  rw [← stripStructure_prod hb ρ]
  unfold stripStructure DiffStructure.restrict
  rw [← transport_comap, ← transport_comap]
  exact transport_congr e _ _ _

theorem smooth_stripStructure (hb : (manifoldModel (n + 1)).boundary M = ∅)
    (Θ : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) (M × unitInterval)) :
    (Θ.comap inStrip isOpenEmbedding_inStrip).Smooth (stripStructure hb Θ) id ∧
      (stripStructure hb Θ).Smooth (Θ.comap inStrip isOpenEmbedding_inStrip) id :=
  smooth_transport _ _ _

abbrev Square (M : Type*) := (M × strip) × unitInterval

def middle : Opens (Square M) :=
  ⟨{z | 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1},
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)⟩

def parameter (d : M → ℝ) (z : Square M) : ℝ × ℝ × ℝ := (d z.1.1, z.1.2.1, z.2.1)

theorem continuous_parameter {d : M → ℝ} (hd : Continuous d) : Continuous (parameter d) :=
  (hd.comp (continuous_fst.comp continuous_fst)).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))

theorem parameter_mem {d : M → ℝ} (d0 : ∀ x, d x ∈ Ioo (0 : ℝ) 1) (z : middle (M := M)) :
    parameter d z.1 ∈ turnDomain := ⟨d0 _, z.1.1.2.2.1, z.2.1⟩

theorem turn_mem_square {d : M → ℝ} (d0 : ∀ x, d x ∈ Ioo (0 : ℝ) 1) (z : middle (M := M)) :
    (turn (parameter d z.1)).2.1 ∈ Ioo (0 : ℝ) 1 ∧
      (turn (parameter d z.1)).2.2 ∈ Ioo (0 : ℝ) 1 := by
  have h0 := (d0 z.1.1.1).1
  have h1 := (d0 z.1.1.1).2
  have s0 := z.1.1.2.2.1
  have s1 := z.1.1.2.2.2
  have t0 := z.2.1
  have t1 := z.2.2
  refine ⟨⟨turnU_pos h0 h1 s0 t0, ?_⟩, ?_⟩
  · exact (turnU_le_right h0 h1 t0).trans_lt t1
  have b := turnV_bounds h0 h1 (s := z.1.1.2.1) s0 t0
  change (turnV (d z.1.1.1) z.1.1.2.1 z.1.2.1 + 2) / 4 ∈ Ioo (0 : ℝ) 1
  exact ⟨by linarith [b.1], by linarith [b.2]⟩

def corner {d : M → ℝ} (d0 : ∀ x, d x ∈ Ioo (0 : ℝ) 1) (z : middle (M := M)) : Square M :=
  ((z.1.1.1, ⟨(turn (parameter d z.1)).2.1, (turn_mem_square d0 z).1⟩),
    ⟨(turn (parameter d z.1)).2.2, (turn_mem_square d0 z).2.1.le,
      (turn_mem_square d0 z).2.2.le⟩)

theorem corner_congr {d d' : M → ℝ} (d0 : ∀ x, d x ∈ Ioo (0 : ℝ) 1)
    (d0' : ∀ x, d' x ∈ Ioo (0 : ℝ) 1) (z : middle (M := M))
    (h : (turn (parameter d z.1)).2 = (turn (parameter d' z.1)).2) :
    corner d0 z = corner d0' z := by
  have key : ∀ (u v : ℝ × ℝ), u = v → ∀ (a : u.1 ∈ strip) (b : u.2 ∈ unitInterval)
      (a' : v.1 ∈ strip) (b' : v.2 ∈ unitInterval),
      (((z.1.1.1, ⟨u.1, a⟩), ⟨u.2, b⟩) : Square M) = ((z.1.1.1, ⟨v.1, a'⟩), ⟨v.2, b'⟩) := by
    rintro u _ rfl a b a' b'
    rfl
  unfold corner
  exact key _ _ h _ _ _ _

theorem isOpenEmbedding_corner {d : M → ℝ} (hd : Continuous d)
    (d0 : ∀ x, d x ∈ Ioo (0 : ℝ) 1) : IsOpenEmbedding (corner d0) := by
  have tc : Continuous fun z : middle (M := M) => turn (parameter d z.1) :=
    contDiffOn_turn.continuousOn.comp_continuous
      ((continuous_parameter hd).comp continuous_subtype_val) (parameter_mem d0)
  have c : Continuous (corner d0) := by
    refine ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_fst.comp (continuous_snd.comp tc)).subtype_mk _)).prodMk
      ((continuous_snd.comp (continuous_snd.comp tc)).subtype_mk _)
  have key : ∀ z w : middle (M := M), z.1.1.1 = w.1.1.1 →
      (turn (parameter d z.1)).2 = (turn (parameter d w.1)).2 → z = w := by
    intro z w x e
    have e1 : turn (parameter d z.1) = turn (parameter d w.1) :=
      Prod.ext (show d z.1.1.1 = d w.1.1.1 by rw [x]) e
    have := injOn_turn (parameter_mem d0 z) (parameter_mem d0 w) e1
    refine Subtype.ext (Prod.ext (Prod.ext x (Subtype.ext ?_)) (Subtype.ext ?_))
    · exact congrArg (fun p => p.2.1) this
    · exact congrArg (fun p => p.2.2) this
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap c (fun z w h => ?_) fun O hO => ?_
  · refine key z w (congrArg (fun q => q.1.1) h) (Prod.ext ?_ ?_)
    · exact congrArg (fun q => (q.1.2 : ℝ)) h
    · exact congrArg (fun q => (q.2 : ℝ)) h
  set D : Set (ℝ × ℝ × ℝ) := turnDomain ∩ {p | p.2.1 < 1 ∧ p.2.2 < 1} with hD
  have Do : IsOpen D := isOpen_turnDomain.inter
    ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const))
  have image : IsOpen (turn '' D) := isOpen_image_turn Do inter_subset_left
  let q : Square M → ℝ × ℝ × ℝ := fun w => (d w.1.1, w.1.2.1, w.2.1)
  have qc : Continuous q := continuous_parameter hd
  set T : Set (Square M) := q ⁻¹' (turn '' D) with hT
  have To : IsOpen T := image.preimage qc
  have data : ∀ w ∈ T, unturn (q w) ∈ D ∧ turn (unturn (q w)) = q w := by
    intro w hw
    obtain ⟨p, hp, e⟩ := hw
    rw [← e, unturn_turn hp.1]
    exact ⟨hp, rfl⟩
  have first : ∀ w ∈ T, (unturn (q w)).1 = d w.1.1 := fun w hw =>
    congrArg Prod.fst (data w hw).2
  have rs : ∀ w ∈ T, (unturn (q w)).2.1 ∈ Ioo (0 : ℝ) 1 := fun w hw =>
    ⟨(data w hw).1.1.2.1, (data w hw).1.2.1⟩
  have rt : ∀ w ∈ T, (unturn (q w)).2.2 ∈ Ioo (0 : ℝ) 1 := fun w hw =>
    ⟨(data w hw).1.1.2.2, (data w hw).1.2.2⟩
  let back : T → middle (M := M) := fun w =>
    ⟨((w.1.1.1, ⟨(unturn (q w.1)).2.1, rs w.1 w.2⟩),
      ⟨(unturn (q w.1)).2.2, (rt w.1 w.2).1.le, (rt w.1 w.2).2.le⟩), rt w.1 w.2⟩
  have uc : Continuous fun w : T => unturn (q w.1) :=
    continuousOn_unturn.comp_continuous (qc.comp continuous_subtype_val) fun w =>
      image_mono inter_subset_left w.2
  have bc : Continuous back := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_) _
    · exact continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
    · exact (continuous_fst.comp (continuous_snd.comp uc)).subtype_mk _
    · exact (continuous_snd.comp (continuous_snd.comp uc)).subtype_mk _
  have pb : ∀ w : T, parameter d (back w).1 = unturn (q w.1) := fun w =>
    Prod.ext (first w.1 w.2).symm rfl
  have cb : ∀ w : T, corner d0 (back w) = w.1 := by
    intro w
    have e : turn (parameter d (back w).1) = q w.1 := by
      rw [pb]
      exact (data w.1 w.2).2
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_)
    · exact congrArg (fun p => p.2.1) e
    · exact congrArg (fun p => p.2.2) e
  have mem : ∀ z : middle (M := M), corner d0 z ∈ T := fun z =>
    ⟨parameter d z.1, ⟨parameter_mem d0 z, z.1.1.2.2.2, z.2.2⟩, rfl⟩
  have bk : ∀ z : middle (M := M), back ⟨corner d0 z, mem z⟩ = z := by
    intro z
    refine key _ _ rfl ?_
    have := congrArg (fun q : Square M => ((q.1.2 : ℝ), (q.2 : ℝ))) (cb ⟨corner d0 z, mem z⟩)
    exact this
  have e : corner d0 '' O = Subtype.val '' (back ⁻¹' O) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨_, mem z⟩, ?_, rfl⟩
      rw [mem_preimage, bk]
      exact hz
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨back w, hw, cb w⟩
  rw [e]
  exact To.isOpenMap_subtype_val _ (hO.preimage bc)

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) M] in
theorem comap_corner (ρ : DiffStructure (manifoldModel (n + 1)) M) {d : M → ℝ}
    (ds : ρ.Smooth lineStructure d) (d0 : ∀ x, d x ∈ Ioo (0 : ℝ) 1)
    {O : Opens (Square M)} (f : O → Square M) (hf : IsOpenEmbedding f)
    (hm : ∀ z : O, z.1 ∈ middle) (e : ∀ z : O, f z = corner d0 ⟨z.1, hm z⟩) :
    ((ρ.prod (line.restrict strip)).prod interval).comap f hf
      = ((ρ.prod (line.restrict strip)).prod interval).restrict O := by
  set τ := (ρ.prod (line.restrict strip)).prod interval with hτ
  set θ := τ.restrict O with hθ
  cases isEmpty_or_nonempty O
  · exact Subsingleton.elim _ _
  have v : θ.Smooth τ Subtype.val := τ.smooth_comap O.isOpen.isOpenEmbedding_subtypeVal
  have w : IsOpenEmbedding (Subtype.val : strip → ℝ) := strip.isOpen.isOpenEmbedding_subtypeVal
  have sv : (line.restrict strip).Smooth lineStructure Subtype.val := line.smooth_comap w
  have p1 : τ.Smooth (ρ.prod (line.restrict strip)) Prod.fst := smooth_fst _ _
  have px : τ.Smooth ρ fun z => z.1.1 := (smooth_fst ρ (line.restrict strip)).comp p1
  have ps : τ.Smooth lineStructure fun z => (z.1.2 : ℝ) :=
    sv.comp ((smooth_snd ρ (line.restrict strip)).comp p1)
  have pt : τ.Smooth lineStructure fun z => (z.2 : ℝ) :=
    smooth_interval_val.comp (smooth_snd _ interval)
  have coords : ∀ {Y : Type _} [TopologicalSpace Y] (β : DiffStructure
      (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) Y) (g : Y → Square M),
      β.Smooth τ g → β.Smooth ρ (fun y => (g y).1.1) ∧
        β.Smooth lineStructure (fun y => d (g y).1.1) ∧
        β.Smooth lineStructure (fun y => ((g y).1.2 : ℝ)) ∧
        β.Smooth lineStructure (fun y => ((g y).2 : ℝ)) := fun β g hg =>
    ⟨px.comp hg, ds.comp (px.comp hg), ps.comp hg, pt.comp hg⟩
  have build : ∀ {Y : Type _} [TopologicalSpace Y] (β : DiffStructure
      (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) Y) (g : Y → Square M),
      β.Smooth ρ (fun y => (g y).1.1) → β.Smooth lineStructure (fun y => ((g y).1.2 : ℝ)) →
      β.Smooth lineStructure (fun y => ((g y).2 : ℝ)) → β.Smooth τ g := by
    intro Y _ β g h1 h2 h3
    exact (h1.prodMk (smooth_into_restrict h2)).prodMk (smooth_into_interval h3)
  have vec : ∀ {Y : Type _} [TopologicalSpace Y] (β : DiffStructure
      (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) Y) (a b c : Y → ℝ),
      β.Smooth lineStructure a → β.Smooth lineStructure b → β.Smooth lineStructure c →
      letI := β.chartedSpace
      ContMDiff (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun y => (a y, b y, c y) := by
    intro Y _ β a b c ha hb hc
    have ha' := (smooth_vector_iff β _).1 ha
    have hb' := (smooth_vector_iff β _).1 hb
    have hc' := (smooth_vector_iff β _).1 hc
    let _ := β.chartedSpace
    exact ha'.prodMk_space (hb'.prodMk_space hc')
  have pick : ∀ {Y : Type _} [TopologicalSpace Y] (β : DiffStructure
      (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) Y) (F : Y → ℝ × ℝ × ℝ),
      (letI := β.chartedSpace
       ContMDiff (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F) →
      β.Smooth lineStructure (fun y => (F y).1) ∧ β.Smooth lineStructure (fun y => (F y).2.1) ∧
        β.Smooth lineStructure (fun y => (F y).2.2) := by
    intro Y _ β F hF
    refine ⟨(smooth_vector_iff β _).2 ?_, (smooth_vector_iff β _).2 ?_,
      (smooth_vector_iff β _).2 ?_⟩
    · let _ := β.chartedSpace
      exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff.contMDiff.comp hF
    · let _ := β.chartedSpace
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff.comp hF
    · let _ := β.chartedSpace
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff.comp hF
  have cv := coords θ Subtype.val v
  have into : ∀ z : O, parameter d z.1 ∈ turnDomain := fun z => parameter_mem d0 ⟨z.1, hm z⟩
  have fwd : θ.Smooth τ f := by
    have a := vec θ _ _ _ cv.2.1 cv.2.2.1 cv.2.2.2
    have b : letI := θ.chartedSpace
        ContMDiff (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          fun z : O => turn (parameter d z.1) := by
      let _ := θ.chartedSpace
      exact contDiffOn_turn.contMDiffOn.comp_contMDiff a into
    have p := pick θ _ b
    refine build θ f ?_ ?_ ?_
    · have k : (fun y => (f y).1.1) = fun y : O => y.1.1.1 :=
        funext fun y => by
          rw [e y]
          rfl
      rw [k]
      exact cv.1
    · have k : (fun y => ((f y).1.2 : ℝ)) = fun y : O => (turn (parameter d y.1)).2.1 :=
        funext fun y => by
          rw [e y]
          rfl
      rw [k]
      exact p.2.1
    · have k : (fun y => ((f y).2 : ℝ)) = fun y : O => (turn (parameter d y.1)).2.2 :=
        funext fun y => by
          rw [e y]
          rfl
      rw [k]
      exact p.2.2
  obtain ⟨z₀⟩ := ‹Nonempty O›
  let g : Square M → O := invFun f
  have left : LeftInverse g f := leftInverse_invFun hf.injective
  refine comap_eq_of_smooth hf fwd left ?_
  have ro := hf.isOpen_range
  set R : Opens (Square M) := ⟨range f, ro⟩ with hR
  change τ.SmoothOn θ g R
  rw [smoothOn_iff_restrict]
  set β := τ.restrict R with hβ
  have u : β.Smooth τ Subtype.val := τ.smooth_comap R.isOpen.isOpenEmbedding_subtypeVal
  have cu := coords β Subtype.val u
  have data : ∀ y : R, parameter d (g y.1).1 ∈ turnDomain ∧
      turn (parameter d (g y.1).1) = (d y.1.1.1, y.1.1.2.1, y.1.2.1) := by
    rintro ⟨_, a, rfl⟩
    rw [left a]
    refine ⟨into a, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact (congrArg (fun q : Square M => d q.1.1) (e a)).symm
    · exact (congrArg (fun q : Square M => (q.1.2 : ℝ)) (e a)).symm
    · exact (congrArg (fun q : Square M => (q.2 : ℝ)) (e a)).symm
  have xg : ∀ y : R, (g y.1).1.1.1 = y.1.1.1 := by
    rintro ⟨_, a, rfl⟩
    rw [left a]
    exact (congrArg (fun q : Square M => q.1.1) (e a)).symm
  have a := vec β _ _ _ cu.2.1 cu.2.2.1 cu.2.2.2
  have b : letI := β.chartedSpace
      ContMDiff (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun y : R => unturn (d y.1.1.1, y.1.1.2.1, y.1.2.1) := by
    let _ := β.chartedSpace
    refine contDiffOn_unturn.contMDiffOn.comp_contMDiff a fun y => ?_
    exact ⟨_, (data y).1, (data y).2⟩
  have p := pick β _ b
  have un : ∀ y : R, unturn (d y.1.1.1, y.1.1.2.1, y.1.2.1) = parameter d (g y.1).1 := by
    intro y
    rw [← (data y).2, unturn_turn (data y).1]
  have incl : β.Smooth τ fun y : R => ((g y.1 : O) : Square M) := by
    refine build β _ ?_ ?_ ?_
    · have k : (fun y : R => ((g y.1 : O) : Square M).1.1) = fun y : R => y.1.1.1 := funext xg
      rw [k]
      exact cu.1
    · have k : (fun y : R => (((g y.1 : O) : Square M).1.2 : ℝ))
          = fun y : R => (unturn (d y.1.1.1, y.1.1.2.1, y.1.2.1)).2.1 :=
        funext fun y => by
          rw [un]
          rfl
      rw [k]
      exact p.2.1
    · have k : (fun y : R => (((g y.1 : O) : Square M).2 : ℝ))
          = fun y : R => (unturn (d y.1.1.1, y.1.1.2.1, y.1.2.1)).2.2 :=
        funext fun y => by
          rw [un]
          rfl
      rw [k]
      exact p.2.2
  exact smooth_into_restrict incl

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) M] in
theorem comap_affine (β : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × strip))
    {O : Opens (Square M)} (f : O → Square M) (hf : IsOpenEmbedding f)
    (e : ∀ z : O, (f z).1 = z.1.1 ∧ ((f z).2 : ℝ) = (z.1.2 + 2) / 4) :
    (β.prod interval).comap f hf = (β.prod interval).restrict O := by
  set τ := β.prod interval with hτ
  set θ := τ.restrict O with hθ
  cases isEmpty_or_nonempty O
  · exact Subsingleton.elim _ _
  have v : θ.Smooth τ Subtype.val := τ.smooth_comap O.isOpen.isOpenEmbedding_subtypeVal
  have p1 : τ.Smooth β Prod.fst := smooth_fst _ _
  have pt : τ.Smooth lineStructure fun z => (z.2 : ℝ) :=
    smooth_interval_val.comp (smooth_snd _ interval)
  have vec : ∀ {Y : Type _} [TopologicalSpace Y] (γ : DiffStructure
      (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) Y) (a : Y → ℝ) (k : ℝ → ℝ),
      ContDiff ℝ ∞ k → γ.Smooth lineStructure a → γ.Smooth lineStructure (k ∘ a) := by
    intro Y _ γ a k hk ha
    refine (smooth_vector_iff γ _).2 ?_
    have ha' := (smooth_vector_iff γ _).1 ha
    let _ := γ.chartedSpace
    exact hk.contMDiff.comp ha'
  have a1 : ContDiff ℝ ∞ fun t : ℝ => (t + 2) / 4 := (contDiff_id.add contDiff_const).div_const 4
  have a2 : ContDiff ℝ ∞ fun w : ℝ => 4 * w - 2 := (contDiff_const.mul contDiff_id).sub
    contDiff_const
  have fwd : θ.Smooth τ f := by
    refine Smooth.prodMk (f := fun z => (f z).1) (g := fun z => (f z).2) ?_
      (smooth_into_interval ?_)
    · have k : (fun z => (f z).1) = fun z : O => z.1.1 := funext fun z => (e z).1
      rw [k]
      exact p1.comp v
    · have k : (fun z => ((f z).2 : ℝ)) = (fun t => (t + 2) / 4) ∘ fun z : O => (z.1.2 : ℝ) :=
        funext fun z => (e z).2
      rw [k]
      exact vec θ _ _ a1 (pt.comp v)
  obtain ⟨z₀⟩ := ‹Nonempty O›
  let g : Square M → O := invFun f
  have left : LeftInverse g f := leftInverse_invFun hf.injective
  refine comap_eq_of_smooth hf fwd left ?_
  set R : Opens (Square M) := ⟨range f, hf.isOpen_range⟩ with hR
  change τ.SmoothOn θ g R
  rw [smoothOn_iff_restrict]
  set γ := τ.restrict R with hγ
  have u : γ.Smooth τ Subtype.val := τ.smooth_comap R.isOpen.isOpenEmbedding_subtypeVal
  have data : ∀ y : R, ((g y.1 : O) : Square M).1 = y.1.1 ∧
      (((g y.1 : O) : Square M).2 : ℝ) = 4 * (y.1.2 : ℝ) - 2 := by
    rintro ⟨_, a, rfl⟩
    rw [left a]
    refine ⟨(e a).1.symm, ?_⟩
    change (a.1.2 : ℝ) = 4 * ((f a).2 : ℝ) - 2
    rw [(e a).2]
    ring
  have incl : γ.Smooth τ fun y : R => ((g y.1 : O) : Square M) := by
    refine Smooth.prodMk (f := fun y : R => ((g y.1 : O) : Square M).1)
      (g := fun y : R => ((g y.1 : O) : Square M).2) ?_ (smooth_into_interval ?_)
    · have k : (fun y : R => ((g y.1 : O) : Square M).1) = fun y : R => y.1.1 :=
        funext fun y => (data y).1
      rw [k]
      exact p1.comp u
    · have k : (fun y : R => (((g y.1 : O) : Square M).2 : ℝ))
          = (fun w => 4 * w - 2) ∘ fun y : R => (y.1.2 : ℝ) := funext fun y => (data y).2
      rw [k]
      exact vec γ _ _ a2 (pt.comp u)
  exact smooth_into_restrict incl

theorem exists_square [MetrizableSpace M] (hb : (manifoldModel (n + 1)).boundary M = ∅)
    {σ α : DiffStructure (manifoldModel (n + 1)) M}
    (Γ : DiffStructure ((manifoldModel (n + 1)).prod (𝓡∂ 1)) (M × unitInterval))
    (δ : M → ℝ) (δs : α.Smooth lineStructure δ) (δ0 : ∀ x, δ x ∈ Ioc (0 : ℝ) (1 / 3))
    (c : M → ℝ) (cc : Continuous c) (c0 : ∀ x, c x ∈ Ioc (0 : ℝ) (1 / 16))
    {P₀ P₁ : Opens (M × unitInterval)}
    (e₀ : Γ.restrict P₀ = (σ.prod interval).restrict P₀)
    (e₁ : Γ.restrict P₁ = (α.prod interval).restrict P₁)
    (h₀ : ∀ x (t : unitInterval), (t : ℝ) < c x → (x, t) ∈ P₀)
    (h₁ : ∀ x (t : unitInterval), 1 - δ x < t → (x, t) ∈ P₁)
    {U : Opens M} (hU : ∀ x ∈ U, ∀ t : unitInterval, (x, t) ∈ P₀)
    (hαU : α.restrict U = σ.restrict U) :
    ∃ Θ : DiffStructure (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) (Square M),
      (∀ z : Square M, (z.2 : ℝ) < c z.1.1 ∨ (z.1.2 : ℝ) < c z.1.1 ∨ z.1.1 ∈ U →
        ∃ O : Opens (Square M), z ∈ O ∧
          Θ.restrict O = ((σ.prod (line.restrict strip)).prod interval).restrict O) ∧
      (∀ z : Square M, 1 - 5 * δ z.1.1 / 8 < (z.2 : ℝ) → ∃ O : Opens (Square M), z ∈ O ∧
          Θ.restrict O = ((stripStructure hb Γ).prod interval).restrict O) ∧
      (∀ z : Square M, 0 < (z.2 : ℝ) → (z.2 : ℝ) < 1 → ∀ f : middle (M := M) → Square M,
        ∀ hf : IsOpenEmbedding f, (∀ w, f w = corner (d := δ) (fun x =>
          ⟨(δ0 x).1, lt_of_le_of_lt (δ0 x).2 (by norm_num)⟩) w) →
        Θ.restrict middle = ((stripStructure hb Γ).prod interval).comap f hf) := by
  classical
  have d0 : ∀ x, δ x ∈ Ioo (0 : ℝ) 1 := fun x =>
    ⟨(δ0 x).1, lt_of_le_of_lt (δ0 x).2 (by norm_num)⟩
  have δc : Continuous δ := δs.continuous
  set γ := stripStructure hb Γ with hγ
  set σl := σ.prod (line.restrict strip) with hσl
  set αl := α.prod (line.restrict strip) with hαl
  set τs := σl.prod interval with hτs
  set τg := γ.prod interval with hτg
  have xc : Continuous fun z : Square M => z.1.1 := continuous_fst.comp continuous_fst
  have sc : Continuous fun z : Square M => (z.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have tc : Continuous fun z : Square M => (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  let W₀ : Opens (Square M) := ⟨{z | (z.2 : ℝ) < c z.1.1 ∨ (z.1.2 : ℝ) < c z.1.1},
    (isOpen_lt tc (cc.comp xc)).union (isOpen_lt sc (cc.comp xc))⟩
  let W₂ : Opens (Square M) := ⟨{z | 1 - 5 * δ z.1.1 / 8 < (z.2 : ℝ)},
    isOpen_lt (continuous_const.sub ((continuous_const.mul (δc.comp xc)).div_const 8)) tc⟩
  let W : Fin 3 → Opens (Square M) := ![W₀, middle, W₂]
  let g : middle (M := M) → Square M := corner d0
  have go : IsOpenEmbedding g := isOpenEmbedding_corner δc d0
  let ρ : ∀ i, DiffStructure (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) (W i) :=
    Fin.cons (τs.restrict W₀) (Fin.cons (τg.comap g go)
      (Fin.cons (τg.restrict W₂) finZeroElim))
  have cov : ∀ z : Square M, ∃ i, z ∈ W i := by
    intro z
    have k := c0 z.1.1
    rcases lt_or_ge (z.2 : ℝ) (c z.1.1) with h | h
    · exact ⟨0, Or.inl h⟩
    rcases lt_or_ge (z.2 : ℝ) 1 with h' | h'
    · exact ⟨1, k.1.trans_le h, h'⟩
    · refine ⟨2, ?_⟩
      change 1 - 5 * δ z.1.1 / 8 < (z.2 : ℝ)
      linarith [(δ0 z.1.1).1]
  let Q₀ : Opens (M × strip) := ⟨{y | (y.2 : ℝ) < c y.1},
    isOpen_lt (continuous_subtype_val.comp continuous_snd) (cc.comp continuous_fst)⟩
  let Q₁ : Opens (M × strip) := ⟨{y | 1 - δ y.1 < (y.2 : ℝ)},
    isOpen_lt (continuous_const.sub (δc.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd)⟩
  let QU : Opens (M × strip) := ⟨{y | y.1 ∈ U}, U.isOpen.preimage continuous_fst⟩
  have g₀ : γ.restrict Q₀ = σl.restrict Q₀ :=
    stripStructure_restrict hb Γ σ e₀ fun y hy => h₀ _ _ hy
  have g₁ : γ.restrict Q₁ = αl.restrict Q₁ :=
    stripStructure_restrict hb Γ α e₁ fun y hy => h₁ _ _ hy
  have gU : γ.restrict QU = σl.restrict QU :=
    stripStructure_restrict hb Γ σ e₀ fun y hy => hU _ hy _
  have lift : ∀ (β β' : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × strip))
      (Q : Opens (M × strip)), β.restrict Q = β'.restrict Q →
      ∀ {Y : Type _} [TopologicalSpace Y] (f : Y → Square M) (hf : IsOpenEmbedding f),
      (∀ y, (f y).1 ∈ Q) →
      (β.prod interval).comap f hf = (β'.prod interval).comap f hf := by
    intro β β' Q h Y _ f hf hm
    have v : IsOpenEmbedding (Subtype.val : Q → M × strip) := Q.isOpen.isOpenEmbedding_subtypeVal
    have h' : (β.prod interval).restrict
          ⟨Prod.fst ⁻¹' (Q : Set (M × strip)), Q.isOpen.preimage continuous_fst⟩
        = (β'.prod interval).restrict
          ⟨Prod.fst ⁻¹' (Q : Set (M × strip)), Q.isOpen.preimage continuous_fst⟩ := by
      have vv : IsOpenEmbedding (Prod.map (Subtype.val : Q → M × strip)
          (id : unitInterval → unitInterval)) := v.prodMap IsOpenEmbedding.id
      have h2 : β.comap Subtype.val v = β'.comap Subtype.val v := h
      have k : (β.prod interval).comap _ vv = (β'.prod interval).comap _ vv := by
        rw [comap_prod β interval v IsOpenEmbedding.id,
          comap_prod β' interval v IsOpenEmbedding.id, h2]
      refine restrict_eq_of_comap_eq vv k fun z hz => ⟨(⟨z.1, hz⟩, z.2), rfl⟩
    exact comap_eq_of_eq_restrict h' hf hm
  have incl : ∀ {O O' : Opens (Square M)} (h : O ≤ O') (β : DiffStructure
      (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) (Square M)),
      (β.restrict O').comap (Opens.inclusion h) (Opens.isOpenEmbedding_of_le h)
        = β.restrict O := by
    intro O O' h β
    simp only [DiffStructure.restrict, comap_comp]
    rfl
  have inclg : ∀ {O : Opens (Square M)} (h : O ≤ middle),
      (τg.comap g go).comap (Opens.inclusion h) (Opens.isOpenEmbedding_of_le h)
        = τg.comap (g ∘ Opens.inclusion h) (go.comp (Opens.isOpenEmbedding_of_le h)) :=
    fun h => comap_comp _ _ _
  have c01 : ∀ z : Square M, z ∈ W₀ → z ∈ middle → ∃ (O : Opens (Square M)) (hi : O ≤ W₀)
      (hj : O ≤ middle), z ∈ O ∧
      (τs.restrict W₀).comap (Opens.inclusion hi) (Opens.isOpenEmbedding_of_le hi)
        = (τg.comap g go).comap (Opens.inclusion hj) (Opens.isOpenEmbedding_of_le hj) := by
    intro z z0 z1
    refine ⟨W₀ ⊓ middle, inf_le_left, inf_le_right, ⟨z0, z1⟩, ?_⟩
    have le : W₀ ⊓ middle ≤ (middle (M := M)) := inf_le_right
    rw [incl, inclg le]
    have od : IsOpenEmbedding (g ∘ Opens.inclusion le) :=
      go.comp (Opens.isOpenEmbedding_of_le le)
    have q : ∀ y : (W₀ ⊓ middle : Opens (Square M)), (g (Opens.inclusion le y)).1 ∈ Q₀ := by
      intro y
      have m := turn_mem_square d0 (Opens.inclusion le y)
      have k0 := d0 y.1.1.1
      change (turn (parameter δ y.1)).2.1 < c y.1.1.1
      have a : (turn (parameter δ y.1)).2.1 ≤ y.1.1.2 := turnU_le_left k0.1 k0.2 y.2.2.1
      have b : (turn (parameter δ y.1)).2.1 ≤ y.1.2 := turnU_le_right k0.1 k0.2 y.2.2.1
      rcases y.2.1 with h | h
      · exact b.trans_lt h
      · exact a.trans_lt h
    have s1 : τg.comap (g ∘ Opens.inclusion le) od
        = τs.comap (g ∘ Opens.inclusion le) od := lift γ σl Q₀ g₀ _ od q
    rw [s1]
    refine (comap_corner σ (d := fun _ => 1 / 4) (O := W₀ ⊓ middle)
      (by
        let _ := σ.chartedSpace
        refine (smooth_vector_iff σ _).2 ?_
        exact contMDiff_const) (fun _ => ⟨by norm_num, by norm_num⟩) _ od
      (fun y => y.2.2) fun y => ?_).symm
    have k0 := d0 y.1.1.1
    have s : (y.1.1.2 : ℝ) < 1 / 16 ∨ (y.1.2 : ℝ) ≤ 1 / 8 := by
      have k := (c0 y.1.1.1).2
      rcases y.2.1 with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have t := turn_eq_turn (δ := δ y.1.1.1) (δ' := 1 / 4) (s := y.1.1.2) (t := y.1.2) k0.1 k0.2
      (by norm_num) (by norm_num) y.2.2.1 s
    exact corner_congr d0 _ (Opens.inclusion le y) t
  have c12 : ∀ z : Square M, z ∈ middle → z ∈ W₂ → ∃ (O : Opens (Square M)) (hi : O ≤ middle)
      (hj : O ≤ W₂), z ∈ O ∧
      (τg.comap g go).comap (Opens.inclusion hi) (Opens.isOpenEmbedding_of_le hi)
        = (τg.restrict W₂).comap (Opens.inclusion hj) (Opens.isOpenEmbedding_of_le hj) := by
    intro z z1 z2
    have k0 := d0 z.1.1
    have Lc : Continuous fun w : Square M => scale (δ w.1.1) w.2 :=
      tc.mul (contDiff_width.continuous.comp ((δc.comp xc).prodMk tc))
    rcases lt_or_ge (z.1.2 : ℝ) (z.2 - scale (δ z.1.1) z.2) with h | h
    · let O : Opens (Square M) := middle ⊓ W₂ ⊓
        ⟨{w | (w.1.2 : ℝ) < w.2 - scale (δ w.1.1) w.2}, isOpen_lt sc (tc.sub Lc)⟩
      have le : O ≤ middle := inf_le_left.trans inf_le_left
      refine ⟨O, le, inf_le_left.trans inf_le_right, ⟨⟨z1, z2⟩, h⟩, ?_⟩
      rw [incl, inclg le]
      refine comap_affine γ _ (go.comp (Opens.isOpenEmbedding_of_le le)) fun y => ?_
      have k := d0 y.1.1.1
      have t := turn_eq_of_le k.1 k.2 (s := y.1.1.2) y.2.1.1.1 y.2.2.le
      refine ⟨Prod.ext rfl (Subtype.ext ?_), ?_⟩
      · exact congrArg (fun p => p.2.1) t
      · exact congrArg (fun p => p.2.2) t
    · let O : Opens (Square M) := middle ⊓ W₂ ⊓
        ⟨{w | w.2 - 2 * scale (δ w.1.1) w.2 < (w.1.2 : ℝ)},
          isOpen_lt (tc.sub (continuous_const.mul Lc)) sc⟩
      have le : O ≤ middle := inf_le_left.trans inf_le_left
      have zO : z ∈ O := by
        refine ⟨⟨z1, z2⟩, ?_⟩
        change (z.2 : ℝ) - 2 * scale (δ z.1.1) z.2 < z.1.2
        have := scale_pos k0.1 k0.2 z1.1
        linarith
      refine ⟨O, le, inf_le_left.trans inf_le_right, zO, ?_⟩
      rw [incl, inclg le]
      have bound : ∀ y : O, 1 - δ y.1.1.1 < y.1.2 - 2 * scale (δ y.1.1.1) y.1.2 := by
        intro y
        have k := d0 y.1.1.1
        have k3 := (δ0 y.1.1.1).2
        have t2 : 1 - 5 * δ y.1.1.1 / 8 < (y.1.2 : ℝ) := y.2.1.2
        have t4 : (1 / 4 : ℝ) ≤ y.1.2 := by linarith
        have e : scale (δ y.1.1.1) y.1.2 = y.1.2 * (δ y.1.1.1 / 8) := by
          rw [scale, width_of_ge t4]
        rw [e]
        have m := mul_lt_mul_of_pos_right t2 (show 0 < 1 - δ y.1.1.1 / 4 by linarith [k.2])
        linarith [mul_pos k.1 k.1, k.1]
      have q₁ : ∀ y : O, (y.1).1 ∈ Q₁ := fun y => (bound y).trans y.2.2
      have q₂ : ∀ y : O, (g (Opens.inclusion le y)).1 ∈ Q₁ := by
        intro y
        have k := d0 y.1.1.1
        have t0 := y.2.1.1.1
        have L := scale_pos k.1 k.2 t0
        change 1 - δ y.1.1.1 < (turn (parameter δ y.1)).2.1
        refine (bound y).trans ?_
        change (y.1.2 : ℝ) - 2 * scale (δ y.1.1.1) y.1.2 < turnU (δ y.1.1.1) y.1.1.2 y.1.2
        have y2 : (y.1.2 : ℝ) - 2 * scale (δ y.1.1.1) y.1.2 < y.1.1.2 := y.2.2
        rcases le_or_gt (y.1.1.2 : ℝ) (y.1.2 - scale (δ y.1.1.1) y.1.2) with a | a
        · rwa [turnU_eq_left k.1 k.2 t0 a]
        · exact lt_of_lt_of_le (by linarith) (sub_scale_le_turnU k.1 k.2 t0 a.le)
      have od : IsOpenEmbedding (g ∘ Opens.inclusion le) :=
        go.comp (Opens.isOpenEmbedding_of_le le)
      have s1 : τg.comap (g ∘ Opens.inclusion le) od
          = (αl.prod interval).comap (g ∘ Opens.inclusion le) od := lift γ αl Q₁ g₁ _ od q₂
      have s2 : τg.restrict O = (αl.prod interval).restrict O :=
        lift γ αl Q₁ g₁ _ O.isOpen.isOpenEmbedding_subtypeVal q₁
      rw [s1, s2]
      exact comap_corner α δs d0 _ od (fun y => y.2.1.1) fun y => rfl
  have c02 : ∀ z : Square M, z ∈ W₀ → z ∈ W₂ → ∃ (O : Opens (Square M)) (hi : O ≤ W₀)
      (hj : O ≤ W₂), z ∈ O ∧
      (τs.restrict W₀).comap (Opens.inclusion hi) (Opens.isOpenEmbedding_of_le hi)
        = (τg.restrict W₂).comap (Opens.inclusion hj) (Opens.isOpenEmbedding_of_le hj) := by
    intro z z0 z2
    refine ⟨W₀ ⊓ W₂, inf_le_left, inf_le_right, ⟨z0, z2⟩, ?_⟩
    rw [incl, incl]
    refine (lift γ σl Q₀ g₀ _ (W₀ ⊓ W₂).isOpen.isOpenEmbedding_subtypeVal fun y => ?_).symm
    have k := (c0 y.1.1.1).2
    have k' := (δ0 y.1.1.1).2
    have t2 : 1 - 5 * δ y.1.1.1 / 8 < (y.1.2 : ℝ) := y.2.2
    rcases y.2.1 with h | h
    · exfalso
      linarith
    · exact h
  have compat : ∀ i j z, z ∈ W i → z ∈ W j → ∃ (O : Opens (Square M)) (hi : O ≤ W i)
      (hj : O ≤ W j), z ∈ O ∧
      (ρ i).comap (Opens.inclusion hi) (Opens.isOpenEmbedding_of_le hi)
        = (ρ j).comap (Opens.inclusion hj) (Opens.isOpenEmbedding_of_le hj) := by
    have same : ∀ i z, z ∈ W i → ∃ (O : Opens (Square M)) (hi : O ≤ W i) (hj : O ≤ W i), z ∈ O ∧
        (ρ i).comap (Opens.inclusion hi) (Opens.isOpenEmbedding_of_le hi)
          = (ρ i).comap (Opens.inclusion hj) (Opens.isOpenEmbedding_of_le hj) :=
      fun i z h => ⟨W i, le_rfl, le_rfl, h, rfl⟩
    have swap : ∀ i j z, (∃ (O : Opens (Square M)) (hi : O ≤ W i) (hj : O ≤ W j), z ∈ O ∧
        (ρ i).comap (Opens.inclusion hi) (Opens.isOpenEmbedding_of_le hi)
          = (ρ j).comap (Opens.inclusion hj) (Opens.isOpenEmbedding_of_le hj)) →
        ∃ (O : Opens (Square M)) (hi : O ≤ W j) (hj : O ≤ W i), z ∈ O ∧
        (ρ j).comap (Opens.inclusion hi) (Opens.isOpenEmbedding_of_le hi)
          = (ρ i).comap (Opens.inclusion hj) (Opens.isOpenEmbedding_of_le hj) :=
      fun i j z ⟨O, hi, hj, m, e⟩ => ⟨O, hj, hi, m, e.symm⟩
    intro i j z zi zj
    fin_cases i <;> fin_cases j
    · exact same 0 z zi
    · exact c01 z zi zj
    · exact c02 z zi zj
    · exact swap 0 1 z (c01 z zj zi)
    · exact same 1 z zi
    · exact c12 z zi zj
    · exact swap 0 2 z (c02 z zj zi)
    · exact swap 1 2 z (c12 z zj zi)
    · exact same 2 z zi
  obtain ⟨Θ, hΘ⟩ := exists_glue_of_local W cov ρ compat
  have Θ₀ : Θ.restrict W₀ = τs.restrict W₀ := hΘ 0
  have Θ₁ : Θ.restrict middle = τg.comap g go := hΘ 1
  have Θ₂ : Θ.restrict W₂ = τg.restrict W₂ := hΘ 2
  refine ⟨Θ, fun z hz => ?_, fun z hz => ⟨W₂, hz, Θ₂⟩, fun z _ _ f hf e => ?_⟩
  swap
  · have : f = g := funext e
    subst this
    exact Θ₁
  by_cases h0 : z ∈ W₀
  · exact ⟨W₀, h0, Θ₀⟩
  have zU : z.1.1 ∈ U := by
    rcases hz with h | h | h
    · exact (h0 (Or.inl h)).elim
    · exact (h0 (Or.inr h)).elim
    · exact h
  have t0 : 0 < (z.2 : ℝ) := (c0 z.1.1).1.trans_le (not_lt.1 fun h => h0 (Or.inl h))
  let OU : Opens (Square M) := ⟨{w | w.1.1 ∈ U}, U.isOpen.preimage xc⟩
  have sU : ∀ O : Opens (Square M), O ≤ OU → τg.restrict O = τs.restrict O := fun O le =>
    lift γ σl QU gU _ O.isOpen.isOpenEmbedding_subtypeVal fun y => le y.2
  rcases lt_or_ge (z.2 : ℝ) 1 with t1 | t1
  swap
  · have z2 : z ∈ W₂ := by
      change 1 - 5 * δ z.1.1 / 8 < (z.2 : ℝ)
      linarith [(δ0 z.1.1).1]
    refine ⟨W₂ ⊓ OU, ⟨z2, zU⟩, ?_⟩
    have le : W₂ ⊓ OU ≤ W₂ := inf_le_left
    rw [← incl le Θ, Θ₂, incl le τg]
    exact sU _ inf_le_right
  refine ⟨middle ⊓ OU, ⟨⟨t0, t1⟩, zU⟩, ?_⟩
  have le : middle ⊓ OU ≤ (middle (M := M)) := inf_le_left
  rw [← incl le Θ, Θ₁, inclg le]
  have od : IsOpenEmbedding (g ∘ Opens.inclusion le) := go.comp (Opens.isOpenEmbedding_of_le le)
  have q : ∀ y : (middle ⊓ OU : Opens (Square M)), (g (Opens.inclusion le y)).1 ∈ QU :=
    fun y => y.2.2
  have s1 : τg.comap (g ∘ Opens.inclusion le) od
      = (αl.prod interval).comap (g ∘ Opens.inclusion le) od := by
    have a : γ.restrict QU = αl.restrict QU := by
      rw [gU]
      have vU : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (id : strip → strip)) :=
        U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have h2 : σ.comap Subtype.val U.isOpen.isOpenEmbedding_subtypeVal
          = α.comap Subtype.val U.isOpen.isOpenEmbedding_subtypeVal := hαU.symm
      have h3 : σl.comap _ vU = αl.comap _ vU := by
        exact (comap_prod σ (line.restrict strip) U.isOpen.isOpenEmbedding_subtypeVal
          IsOpenEmbedding.id).trans ((congrArg (fun τ : DiffStructure (manifoldModel (n + 1)) U =>
            τ.prod ((line.restrict strip).comap id IsOpenEmbedding.id)) h2).trans
          (comap_prod α (line.restrict strip) U.isOpen.isOpenEmbedding_subtypeVal
            IsOpenEmbedding.id).symm)
      exact restrict_eq_of_comap_eq vU h3 fun y hy => ⟨(⟨y.1, hy⟩, y.2), rfl⟩
    exact lift γ αl QU a _ od q
  have s2 : τs.restrict (middle ⊓ OU) = (αl.prod interval).restrict (middle ⊓ OU) := by
    have a : σl.restrict QU = αl.restrict QU := by
      have vU : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (id : strip → strip)) :=
        U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have h2 : σ.comap Subtype.val U.isOpen.isOpenEmbedding_subtypeVal
          = α.comap Subtype.val U.isOpen.isOpenEmbedding_subtypeVal := hαU.symm
      have h3 : σl.comap _ vU = αl.comap _ vU := by
        exact (comap_prod σ (line.restrict strip) U.isOpen.isOpenEmbedding_subtypeVal
          IsOpenEmbedding.id).trans ((congrArg (fun τ : DiffStructure (manifoldModel (n + 1)) U =>
            τ.prod ((line.restrict strip).comap id IsOpenEmbedding.id)) h2).trans
          (comap_prod α (line.restrict strip) U.isOpen.isOpenEmbedding_subtypeVal
            IsOpenEmbedding.id).symm)
      exact restrict_eq_of_comap_eq vU h3 fun y hy => ⟨(⟨y.1, hy⟩, y.2), rfl⟩
    exact lift σl αl QU a _ (middle ⊓ OU).isOpen.isOpenEmbedding_subtypeVal fun y => y.2.2
  rw [s1, s2]
  exact comap_corner α δs d0 _ od (fun y => y.2.1) fun y => rfl

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) M] in
theorem prod_restrict_eq {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {β β' : DiffStructure I X}
    (τ : DiffStructure J Y) {Q : Opens X} (h : β.restrict Q = β'.restrict Q)
    {O : Opens (X × Y)} (hO : ∀ z ∈ O, z.1 ∈ Q) :
    (β.prod τ).restrict O = (β'.prod τ).restrict O := by
  have v : IsOpenEmbedding (Subtype.val : Q → X) := Q.isOpen.isOpenEmbedding_subtypeVal
  have vv : IsOpenEmbedding (Prod.map (Subtype.val : Q → X) (id : Y → Y)) :=
    v.prodMap IsOpenEmbedding.id
  have h2 : β.comap Subtype.val v = β'.comap Subtype.val v := h
  have k : (β.prod τ).comap _ vv = (β'.prod τ).comap _ vv := by
    rw [comap_prod β τ v IsOpenEmbedding.id, comap_prod β' τ v IsOpenEmbedding.id, h2]
  exact restrict_eq_of_comap_eq vv k fun z hz => ⟨(⟨z.1, hO z hz⟩, z.2), rfl⟩

theorem not_mem_frontier_of_pos {k : ℕ} {v : ManifoldHalfSpace (k + 1)} (h : 0 < v.1 0) :
    manifoldModel (k + 1) v ∉ frontier (range (manifoldModel (k + 1))) := by
  have o : IsOpen {w : Fin (k + 1) → ℝ | 0 < w 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have sub : {w : Fin (k + 1) → ℝ | 0 < w 0} ⊆ range (manifoldModel (k + 1)) := fun w hw => by
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    exact le_of_lt (show 0 < w 0 from hw)
  exact fun m => m.2 (interior_maximal sub o h)

end Concordance

open Concordance Turning Windowblind in
theorem concordance_isotopy_of_conditioned {n : ℕ} (hm : 5 ≤ n + 1) {M : Type*} [MetricSpace M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
    (hb : (manifoldModel (n + 1)).boundary M = ∅)
    {σ α : DiffStructure (manifoldModel (n + 1)) M} (Γ : σ.Concordance α)
    (h0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    (h1 : Γ.total.AgreeNear (α.prod interval) (univ ×ˢ {1}))
    {C U : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (κ : C(M, ℝ)) (κ0 : ∀ x, 0 < κ x)
    (hκ : ∃ Q : Opens (M × unitInterval), {z : M × unitInterval | (z.2 : ℝ) < κ z.1} ⊆ Q ∧
      Γ.total.restrict Q = (σ.prod interval).restrict Q)
    (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbedding Γ.total (h.slice 1) ∧
      h.IsRel (univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      (∀ t (z : M × unitInterval), (z.2 : ℝ) < min (κ z.1) (1 / 16) / 4 → h.slice t z = z) ∧
      ∀ t w, dist (h.slice t w) w < ε w.1 := by
  classical
  have h0' := h0
  obtain ⟨e, elip, -, eε, epos⟩ := Collaring.exists_lipschitz_minorant
    ⟨fun x => ε x / 8, ε.continuous.div_const 8⟩ fun x => (div_pos (hε x) (by norm_num)).le
  replace eε : ∀ x, e x ≤ ε x / 8 := eε
  replace epos : ∀ x, 0 < e x := fun x => epos x (div_pos (hε x) (by norm_num))
  have ec : Continuous e := elip.continuous
  obtain ⟨P₀', hP₀', e₀'⟩ := h0
  obtain ⟨P₁, hP₁, e₁⟩ := h1
  obtain ⟨Q, hQ, eQ⟩ := hκ
  set UU : Opens (M × unitInterval) := ⟨U ×ˢ univ, hU.prod isOpen_univ⟩ with hUU
  set P₀ := P₀' ⊔ UU ⊔ Q with hP₀
  have e₀ : Γ.total.restrict P₀ = (σ.prod interval).restrict P₀ := by
    refine restrict_eq_of_forall fun y hy => ?_
    rcases hy with (hy | hy) | hy
    · exact ⟨P₀', hy, e₀'⟩
    · exact ⟨UU, hy, hΓU⟩
    · exact ⟨Q, hy, eQ⟩
  have z₁ : ∀ x : M, (x, (1 : unitInterval)) ∈ P₁ := fun x => hP₁ ⟨mem_univ _, rfl⟩
  have near : ∀ (P : Opens (M × unitInterval)) (x : M) (t : unitInterval), (x, t) ∈ P →
      ∃ u : Set M, IsOpen u ∧ x ∈ u ∧ ∃ r > 0, ∀ y ∈ u, ∀ s : unitInterval,
        |(s : ℝ) - t| < r → (y, s) ∈ P := by
    intro P x t h
    obtain ⟨u, v, uo, vo, xu, tv, sub⟩ := isOpen_prod_iff.1 P.isOpen x t h
    obtain ⟨r, r0, rv⟩ := Metric.isOpen_iff.1 vo t tv
    refine ⟨u, uo, xu, r, r0, fun y hy s hs => sub ⟨hy, rv ?_⟩⟩
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hs
  obtain ⟨δ, δs, δt⟩ : ∃ g : M → ℝ, α.Smooth lineStructure g ∧ ∀ x, g x ∈ {d : ℝ | 0 < d ∧
      d ≤ 1 / 3 ∧ d ≤ e x ∧ ∀ s : unitInterval, 1 - d < (s : ℝ) → (x, s) ∈ P₁} := by
    refine exists_smooth_forall_mem_convex α (fun x => ?_) fun x => ?_
    · refine OrdConnected.convex ⟨fun a ha b hb d hd => ⟨ha.1.trans_le hd.1,
        hd.2.trans hb.2.1, hd.2.trans hb.2.2.1, fun s hs => hb.2.2.2 s ?_⟩⟩
      linarith [hd.2]
    obtain ⟨u, uo, xu, r, r0, h⟩ := near P₁ x 1 (z₁ x)
    refine ⟨min (r / 2) (min (1 / 3) (e x / 2)), ?_⟩
    have l : e x / 2 < e x := half_lt_self (epos x)
    filter_upwards [uo.mem_nhds xu, ec.continuousAt.eventually_const_lt l] with y hy hy'
    refine ⟨lt_min (half_pos r0) (lt_min (by norm_num) (half_pos (epos x))),
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans hy'.le, fun s hs => h y hy s ?_⟩
    have a := min_le_left (r / 2) (min (1 / 3) (e x / 2))
    have b : (s : ℝ) ≤ 1 := s.2.2
    change |(s : ℝ) - 1| < r
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨c, cs, cb⟩ : ∃ g : M → ℝ, σ.Smooth lineStructure g ∧
      ∀ x, g x ∈ Icc (min (κ x) (1 / 16) / 2) (min (κ x) (1 / 16)) := by
    refine exists_smooth_forall_mem_convex σ (fun x => convex_Icc _ _) fun x => ?_
    have m0 : 0 < min (κ x) (1 / 16) := lt_min (κ0 x) (by norm_num)
    have mc : Continuous fun y => min (κ y) (1 / 16) := κ.continuous.min continuous_const
    have l : min (κ x) (1 / 16) / 2 < 3 / 4 * min (κ x) (1 / 16) := by linarith
    have r : 3 / 4 * min (κ x) (1 / 16) < min (κ x) (1 / 16) := by linarith
    refine ⟨3 / 4 * min (κ x) (1 / 16), ?_⟩
    filter_upwards [(mc.div_const 2).continuousAt.eventually_lt_const l,
      mc.continuousAt.eventually_const_lt r] with y hy hy'
    exact ⟨hy.le, hy'.le⟩
  have ct : ∀ x, 0 < c x ∧ c x ≤ 1 / 16 ∧ ∀ s : unitInterval, (s : ℝ) < c x → (x, s) ∈ P₀ := by
    refine fun x => ⟨?_, (cb x).2.trans (min_le_right _ _), fun s hs => Or.inr (hQ ?_)⟩
    · exact lt_of_lt_of_le (half_pos (lt_min (κ0 x) (by norm_num))) (cb x).1
    · exact hs.trans_le ((cb x).2.trans (min_le_left _ _))
  have δc : Continuous δ := δs.continuous
  have cc : Continuous c := cs.continuous
  set W : M → ℝ := fun x => δ x / 16 with hW
  have Wc : Continuous W := δc.div_const 16
  have W0 : ∀ x, 0 < W x := fun x => div_pos (δt x).1 (by norm_num)
  have W1 : ∀ x, W x ≤ 1 / 48 := fun x => by
    have := (δt x).2.1
    change δ x / 16 ≤ 1 / 48
    linarith
  have We : ∀ x, W x ≤ e x / 16 := fun x => by
    have := (δt x).2.2.1
    change δ x / 16 ≤ e x / 16
    linarith
  set Z0 : Set (M × M) := {p | |W p.2 - W p.1| < W p.1 / 8} with hZ0
  have Z0o : IsOpen Z0 := isOpen_lt ((Wc.comp continuous_snd).sub (Wc.comp continuous_fst)).abs
    ((Wc.comp continuous_fst).div_const 8)
  set ε₁ : M → ℝ := fun x => min (e x) (gauge Z0 (x, x)) with hε₁
  have ε₁c : Continuous ε₁ :=
    ec.min (continuous_gauge.comp (continuous_id.prodMk continuous_id))
  have ε₁0 : ∀ x, 0 < ε₁ x := fun x => lt_min (epos x) (gauge_pos Z0o (by
    change |W x - W x| < W x / 8
    rw [sub_self, abs_zero]
    exact div_pos (W0 x) (by norm_num)))
  obtain ⟨f, f0, fimb, frel, fresp, fsurj, fsmall⟩ :=
    concordance_implies_isotopy_majorant hm hb Γ h0' (C := C) (U := U) (D := univ) (V := univ)
      hC hU hCU hΓU isClosed_univ isOpen_univ (subset_univ _) ⟨ε₁, ε₁c⟩ ε₁0
  obtain ⟨f1o, f1e⟩ : (σ.prod interval).IsImbedding Γ.total (f.slice 1) :=
    isImbedding_of_near_univ (by rwa [union_univ, univ_prod_univ] at fimb)
  have at1 : ∀ (τ : unitInterval) (x : M), (f.slice τ (x, 1)).2 = 1 := fun τ x =>
    (fresp τ ⟨mem_univ x, mem_singleton _⟩).2
  have at1' : ∀ (τ : unitInterval) (x : M), ((f.slice τ).symm (x, 1)).2 = 1 := by
    intro τ x
    obtain ⟨z, hz, ez⟩ := fsurj τ (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from
      ⟨mem_univ _, mem_singleton _⟩)
    rw [← ez, (f.slice τ).symm_apply_apply]
    exact hz.2
  obtain ⟨Zf, Zfo, subZf, fixZf⟩ := frel
  have fZ : ∀ (τ : unitInterval) (z : M × unitInterval), z ∈ Zf → f.slice τ z = z := by
    intro τ z hz
    rw [fixZf τ hz, f0]
    rfl
  have f0a : ∀ z : M × unitInterval, f.slice 0 z = z := fun z => by
    rw [f0]
    rfl
  have fc : Continuous fun p : unitInterval × (M × unitInterval) => f.slice p.1 p.2 :=
    continuous_snd.comp f.toHomeomorph.continuous
  have fc' : Continuous fun p : unitInterval × (M × unitInterval) => (f.slice p.1).symm p.2 :=
    continuous_snd.comp f.toHomeomorph.symm.continuous
  set R : unitInterval → M → unitInterval → ℝ :=
    fun τ x t => W (f.slice τ (x, t)).1 / W x with hR
  have Rb : ∀ τ x t, 3 / 4 < R τ x t ∧ R τ x t < 5 / 4 := by
    intro τ x t
    have d : dist (f.slice τ (x, t)).1 x < ε₁ x := fsmall τ (x, t)
    have m : (x, (f.slice τ (x, t)).1) ∈ Z0 := by
      refine mem_of_dist_lt_gauge (x := (x, x)) ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact d.trans_le (min_le_right _ _)
    have k := abs_sub_lt_iff.1 (show |W (f.slice τ (x, t)).1 - W x| < W x / 8 from m)
    have w0 := W0 x
    constructor
    · change 3 / 4 < W (f.slice τ (x, t)).1 / W x
      rw [lt_div_iff₀ w0]
      linarith [k.2]
    · change W (f.slice τ (x, t)).1 / W x < 5 / 4
      rw [div_lt_iff₀ w0]
      linarith [k.1]
  let q : unitInterval → (M × ℝ) × unitInterval → ℝ :=
    fun τ w => unslide (R τ w.1.1 w.2) ((1 - w.1.2) / W w.1.1)
  let fwd : unitInterval → (M × ℝ) × unitInterval → (M × ℝ) × unitInterval := fun τ w =>
    (((f.slice (τ * damp (q τ w)) (w.1.1, w.2)).1,
      1 - W (f.slice (τ * damp (q τ w)) (w.1.1, w.2)).1 * q τ w),
      (f.slice (τ * damp (q τ w)) (w.1.1, w.2)).2)
  let q' : (M × ℝ) × unitInterval → ℝ := fun w => (1 - w.1.2) / W w.1.1
  let pre : unitInterval → (M × ℝ) × unitInterval → M × unitInterval := fun τ w =>
    (f.slice (τ * damp (q' w))).symm (w.1.1, w.2)
  let bwd : unitInterval → (M × ℝ) × unitInterval → (M × ℝ) × unitInterval := fun τ w =>
    (((pre τ w).1, 1 - W (pre τ w).1 * slide (R τ (pre τ w).1 (pre τ w).2) (q' w)), (pre τ w).2)
  have one_sub : ∀ a : ℝ, 1 - (1 - a) = a := fun a => sub_sub_cancel 1 a
  have left : ∀ τ w, bwd τ (fwd τ w) = w := by
    intro τ w
    have e1 : q' (fwd τ w) = q τ w := by
      change (1 - (1 - W (f.slice (τ * damp (q τ w)) (w.1.1, w.2)).1 * q τ w))
        / W (f.slice (τ * damp (q τ w)) (w.1.1, w.2)).1 = q τ w
      rw [one_sub, mul_div_cancel_left₀ _ (W0 _).ne']
    have e2 : pre τ (fwd τ w) = (w.1.1, w.2) := by
      change (f.slice (τ * damp (q' (fwd τ w)))).symm (f.slice (τ * damp (q τ w)) (w.1.1, w.2))
        = (w.1.1, w.2)
      rw [e1, Homeomorph.symm_apply_apply]
    refine Prod.ext (Prod.ext (congrArg Prod.fst e2 :) ?_) (congrArg Prod.snd e2 :)
    change 1 - W (pre τ (fwd τ w)).1 * slide (R τ (pre τ (fwd τ w)).1 (pre τ (fwd τ w)).2)
      (q' (fwd τ w)) = w.1.2
    rw [e1, e2]
    change 1 - W w.1.1 * slide (R τ w.1.1 w.2)
      (unslide (R τ w.1.1 w.2) ((1 - w.1.2) / W w.1.1)) = w.1.2
    rw [slide_unslide (Rb _ _ _).1 (Rb _ _ _).2, mul_div_cancel₀ _ (W0 _).ne', one_sub]
  have right : ∀ τ w, fwd τ (bwd τ w) = w := by
    intro τ w
    have e1 : q τ (bwd τ w) = q' w := by
      change unslide (R τ (pre τ w).1 (pre τ w).2)
        ((1 - (1 - W (pre τ w).1 * slide (R τ (pre τ w).1 (pre τ w).2) (q' w)))
          / W (pre τ w).1) = q' w
      rw [one_sub, mul_div_cancel_left₀ _ (W0 _).ne',
        unslide_slide (Rb _ _ _).1 (Rb _ _ _).2]
    have e2 : f.slice (τ * damp (q τ (bwd τ w))) ((bwd τ w).1.1, (bwd τ w).2)
        = (w.1.1, w.2) := by
      rw [e1]
      exact (f.slice (τ * damp (q' w))).apply_symm_apply _
    refine Prod.ext (Prod.ext (congrArg Prod.fst e2 :) ?_) (congrArg Prod.snd e2 :)
    change 1 - W (f.slice (τ * damp (q τ (bwd τ w))) ((bwd τ w).1.1, (bwd τ w).2)).1
      * q τ (bwd τ w) = w.1.2
    rw [e2, e1]
    change 1 - W w.1.1 * ((1 - w.1.2) / W w.1.1) = w.1.2
    rw [mul_div_cancel₀ _ (W0 _).ne', one_sub]
  have xc : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) => p.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have sc : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) => p.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have tc : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) => p.2.2 :=
    continuous_snd.comp continuous_snd
  have Rc : ∀ {Y : Type _} [TopologicalSpace Y] (a : Y → unitInterval) (x : Y → M)
      (t : Y → unitInterval), Continuous a → Continuous x → Continuous t →
      Continuous fun y => R (a y) (x y) (t y) := by
    intro Y _ a x t ha hx ht
    exact (Wc.comp (continuous_fst.comp (fc.comp (ha.prodMk (hx.prodMk ht))))).div
      (Wc.comp hx) fun y => (W0 _).ne'
  have rc : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) =>
      (1 - p.2.1.2) / W p.2.1.1 :=
    (continuous_const.sub sc).div (Wc.comp xc) fun _ => (W0 _).ne'
  have qc : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) => q p.1 p.2 :=
    continuous_unslide (Rc _ _ _ continuous_fst xc tc) rc (fun _ => (Rb _ _ _).1)
      fun _ => (Rb _ _ _).2
  have fwdc : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) => fwd p.1 p.2 := by
    have a : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) =>
        f.slice (p.1 * damp (q p.1 p.2)) (p.2.1.1, p.2.2) :=
      fc.comp ((continuous_fst.mul (continuous_damp.comp qc)).prodMk (xc.prodMk tc))
    exact ((continuous_fst.comp a).prodMk (continuous_const.sub
      ((Wc.comp (continuous_fst.comp a)).mul qc))).prodMk (continuous_snd.comp a)
  have bwdc : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) => bwd p.1 p.2 := by
    have a : Continuous fun p : unitInterval × ((M × ℝ) × unitInterval) => pre p.1 p.2 :=
      fc'.comp ((continuous_fst.mul (continuous_damp.comp rc)).prodMk (xc.prodMk tc))
    have x1 := continuous_fst.comp a
    have t1 := continuous_snd.comp a
    exact (x1.prodMk (continuous_const.sub ((Wc.comp x1).mul
      (continuous_slide (Rc _ _ _ continuous_fst x1 t1) rc)))).prodMk t1
  let F : unitInterval → (M × ℝ) × unitInterval ≃ₜ (M × ℝ) × unitInterval := fun τ =>
    { toFun := fwd τ
      invFun := bwd τ
      left_inv := left τ
      right_inv := right τ
      continuous_toFun := fwdc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := bwdc.comp (continuous_const.prodMk continuous_id) }
  have finish : ∀ (w : (M × ℝ) × unitInterval) (y : M × unitInterval) (v : ℝ),
      y = (w.1.1, w.2) → W y.1 * v = 1 - w.1.2 → ((y.1, 1 - W y.1 * v), y.2) = w := by
    intro w y v hy hv
    subst hy
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change 1 - W w.1.1 * v = w.1.2
    change W w.1.1 * v = 1 - w.1.2 at hv
    rw [hv, one_sub]
  have Ffix : ∀ τ w, (∀ a, f.slice a (w.1.1, w.2) = (w.1.1, w.2)) → F τ w = w := by
    intro τ w h
    have r1 : R τ w.1.1 w.2 = 1 := by
      change W (f.slice τ (w.1.1, w.2)).1 / W w.1.1 = 1
      rw [h]
      exact div_self (W0 _).ne'
    have q1 : q τ w = (1 - w.1.2) / W w.1.1 := by
      have k := unslide_slide (R := 1) (by norm_num) (by norm_num) ((1 - w.1.2) / W w.1.1)
      rw [slide_one] at k
      change unslide (R τ w.1.1 w.2) _ = _
      rw [r1, k]
    exact finish w _ _ (h _) (by rw [h, q1, mul_div_cancel₀ _ (W0 _).ne'])
  have Ffar : ∀ τ w, 3 / 4 ≤ (1 - w.1.2) / W w.1.1 → F τ w = w := by
    intro τ w h
    have q1 : q τ w = (1 - w.1.2) / W w.1.1 := by
      have k := unslide_slide (Rb τ w.1.1 w.2).1 (Rb τ w.1.1 w.2).2 ((1 - w.1.2) / W w.1.1)
      rwa [slide_of_ge h] at k
    have d0 : τ * damp (q τ w) = 0 := by rw [q1, damp_of_ge h, mul_zero]
    have a : f.slice (τ * damp (q τ w)) (w.1.1, w.2) = (w.1.1, w.2) := by rw [d0, f0a]
    exact finish w _ _ a (by rw [a, q1, mul_div_cancel₀ _ (W0 _).ne'])
  have Fzero : ∀ w, F 0 w = w := by
    intro w
    have r1 : R 0 w.1.1 w.2 = 1 := by
      change W (f.slice 0 (w.1.1, w.2)).1 / W w.1.1 = 1
      rw [f0a]
      exact div_self (W0 _).ne'
    have q1 : q 0 w = (1 - w.1.2) / W w.1.1 := by
      have k := unslide_slide (R := 1) (by norm_num) (by norm_num) ((1 - w.1.2) / W w.1.1)
      rw [slide_one] at k
      change unslide (R 0 w.1.1 w.2) _ = _
      rw [r1, k]
    have a : f.slice (0 * damp (q 0 w)) (w.1.1, w.2) = (w.1.1, w.2) := by rw [zero_mul, f0a]
    exact finish w _ _ a (by rw [a, q1, mul_div_cancel₀ _ (W0 _).ne'])
  have Fnear : ∀ τ w, 1 - w.1.2 ≤ W (f.slice τ (w.1.1, w.2)).1 / 4 →
      F τ w = (((f.slice τ (w.1.1, w.2)).1, w.1.2), (f.slice τ (w.1.1, w.2)).2) := by
    intro τ w h
    set y := f.slice τ (w.1.1, w.2) with hy
    have b := Rb τ w.1.1 w.2
    have wx := W0 w.1.1
    have wy := W0 y.1
    have r1 : R τ w.1.1 w.2 = W y.1 / W w.1.1 := rfl
    have q1 : q τ w = (1 - w.1.2) / W y.1 := by
      have le : (1 - w.1.2) / W w.1.1 ≤ R τ w.1.1 w.2 / 2 := by
        rw [r1, div_div, div_le_div_iff₀ wx (mul_pos wx two_pos)]
        have := mul_le_mul_of_nonneg_right (show (1 - w.1.2) * 2 ≤ W y.1 by linarith) wx.le
        linarith
      change unslide (R τ w.1.1 w.2) _ = _
      rw [unslide, ite_eq_left le, r1, div_div_div_cancel_right₀ wx.ne']
    have q2 : q τ w ≤ 1 / 2 := by
      rw [q1, div_le_iff₀ wy]
      linarith
    have d1 : τ * damp (q τ w) = τ := by rw [damp_of_le q2, mul_one]
    have e : f.slice (τ * damp (q τ w)) (w.1.1, w.2) = y := by rw [d1]
    change ((_, _), _) = ((y.1, w.1.2), y.2)
    rw [e, q1, mul_div_cancel₀ _ wy.ne', one_sub]
  have sign : ∀ (τ : unitInterval) (w : (M × ℝ) × unitInterval),
      ((F τ w).1.2 < 1 ↔ w.1.2 < 1) ∧ ((F τ w).1.2 ≤ 1 ↔ w.1.2 ≤ 1) ∧
      (0 < (F τ w).1.2 ↔ 0 < w.1.2) ∧ (0 ≤ (F τ w).1.2 ↔ 0 ≤ w.1.2) := by
    intro τ w
    rcases le_or_gt (3 / 4) ((1 - w.1.2) / W w.1.1) with h | h
    · rw [Ffar τ w h]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
    have b := Rb τ w.1.1 w.2
    have wx := W0 w.1.1
    set r := (1 - w.1.2) / W w.1.1 with hr
    have sq : slide (R τ w.1.1 w.2) (q τ w) = r := slide_unslide b.1 b.2 r
    have q34 : q τ w < 3 / 4 := by
      by_contra n
      rw [slide_of_ge (not_lt.1 n)] at sq
      exact absurd (sq ▸ not_lt.1 n) (not_le.2 h)
    have pos : 0 < q τ w ↔ 0 < r := by
      constructor
      · intro k
        by_contra n
        have : q τ w = r / R τ w.1.1 w.2 := by
          change unslide (R τ w.1.1 w.2) r = _
          rw [unslide, ite_eq_left (by linarith [not_lt.1 n, b.1])]
        rw [this] at k
        exact n (by
          have := mul_pos k (show 0 < R τ w.1.1 w.2 by linarith [b.1])
          rwa [div_mul_cancel₀ _ (show R τ w.1.1 w.2 ≠ 0 by linarith [b.1])] at this)
      · intro k
        by_contra n
        rw [slide_of_le (by linarith [not_lt.1 n])] at sq
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 n)
          (show 0 ≤ R τ w.1.1 w.2 by linarith [b.1])
        linarith
    have nonneg : 0 ≤ q τ w ↔ 0 ≤ r := by
      constructor
      · intro k
        rcases k.lt_or_eq with k | k
        · exact (pos.1 k).le
        · rw [← k, slide_of_le (by norm_num), zero_mul] at sq
          exact sq.le
      · intro k
        rcases k.lt_or_eq with k | k
        · exact (pos.2 k).le
        · change 0 ≤ unslide (R τ w.1.1 w.2) r
          rw [← k, unslide, ite_eq_left (by linarith [b.1]), zero_div]
    have rs : r * W w.1.1 = 1 - w.1.2 := by rw [hr, div_mul_cancel₀ _ wx.ne']
    have rpos : 0 < r ↔ w.1.2 < 1 := by
      rw [← sub_pos (a := (1 : ℝ)), ← rs]
      exact ⟨fun k => mul_pos k wx, fun k => pos_of_mul_pos_left k wx.le⟩
    have rnn : 0 ≤ r ↔ w.1.2 ≤ 1 := by
      rw [← sub_nonneg (a := (1 : ℝ)), ← rs]
      exact ⟨fun k => mul_nonneg k wx.le, fun k => nonneg_of_mul_nonneg_left k wx⟩
    set wy := W (f.slice (τ * damp (q τ w)) (w.1.1, w.2)).1 with hwy
    have wy0 : 0 < wy := W0 _
    have wy1 : wy ≤ 1 / 48 := W1 _
    have e : (F τ w).1.2 = 1 - wy * q τ w := rfl
    have big : 0 < (F τ w).1.2 := by
      rw [e]
      have := mul_le_mul_of_nonneg_left q34.le wy0.le
      linarith
    have sbig : 0 < w.1.2 := by
      have := mul_lt_mul_of_pos_right h wx
      have := W1 w.1.1
      linarith
    refine ⟨?_, ?_, ⟨fun _ => sbig, fun _ => big⟩, ⟨fun _ => sbig.le, fun _ => big.le⟩⟩
    · rw [e, ← rpos, ← pos]
      constructor
      · intro k
        exact pos_of_mul_pos_right (show 0 < wy * q τ w by linarith) wy0.le
      · intro k
        linarith [mul_pos wy0 k]
    · rw [e, ← rnn, ← nonneg]
      constructor
      · intro k
        exact nonneg_of_mul_nonneg_right (show 0 ≤ wy * q τ w by linarith) wy0
      · intro k
        linarith [mul_nonneg wy0.le k]
  set P₀s : Opens (M × unitInterval) := P₀
  have hαU : α.restrict ⟨U, hU⟩ = σ.restrict ⟨U, hU⟩ := by
    refine restrict_eq_of_forall fun x hx => ?_
    obtain ⟨u, v, uo, vo, xu, tv, sub⟩ := isOpen_prod_iff.1 (P₁ ⊓ UU).isOpen x 1
      ⟨z₁ x, hx, mem_univ _⟩
    refine ⟨⟨u, uo⟩, xu, ?_⟩
    set N : Opens M := ⟨u, uo⟩ with hN
    set J : Opens unitInterval := ⟨v, vo⟩ with hJ
    have vN : IsOpenEmbedding (Subtype.val : N → M) := N.isOpen.isOpenEmbedding_subtypeVal
    have vJ : IsOpenEmbedding (Subtype.val : J → unitInterval) := J.isOpen.isOpenEmbedding_subtypeVal
    have m : ∀ z : N × J, (Prod.map Subtype.val Subtype.val z : M × unitInterval) ∈ P₁ ⊓ UU :=
      fun z => sub ⟨z.1.2, z.2.2⟩
    have a : (α.prod interval).comap _ (vN.prodMap vJ)
        = (σ.prod interval).comap _ (vN.prodMap vJ) :=
      (comap_eq_of_eq_restrict e₁ _ fun z => (m z).1).symm.trans
        (comap_eq_of_eq_restrict hΓU _ fun z => (m z).2)
    rw [comap_prod α interval vN vJ, comap_prod σ interval vN vJ] at a
    have : Nonempty J := ⟨⟨1, tv⟩⟩
    exact prod_right_cancel a
  obtain ⟨Θ₀, ΘA, ΘC, ΘB⟩ := exists_square hb Γ.total δ δs
    (fun x => ⟨(δt x).1, (δt x).2.1⟩) c cc (fun x => ⟨(ct x).1, (ct x).2.1⟩) e₀ e₁
    (fun x t h => (ct x).2.2 t h) (fun x t h => (δt x).2.2.2 t h) (U := ⟨U, hU⟩)
    (fun x hx t => Or.inl (Or.inr ⟨hx, mem_univ _⟩)) hαU
  have mem01 : ∀ w : Square M, (F 1 ((w.1.1, w.1.2.1), w.2)).1.2 ∈ Ioo (0 : ℝ) 1 := fun w =>
    ⟨(sign 1 ((w.1.1, w.1.2.1), w.2)).2.2.1.2 w.1.2.2.1,
      (sign 1 ((w.1.1, w.1.2.1), w.2)).1.2 w.1.2.2.2⟩
  have mem01' : ∀ w : Square M, ((F 1).symm ((w.1.1, w.1.2.1), w.2)).1.2 ∈ Ioo (0 : ℝ) 1 := by
    intro w
    have k := sign 1 ((F 1).symm ((w.1.1, w.1.2.1), w.2))
    rw [(F 1).apply_symm_apply] at k
    exact ⟨k.2.2.1.1 w.1.2.2.1, k.1.1 w.1.2.2.2⟩
  have cin : Continuous fun w : Square M => (((w.1.1, w.1.2.1), w.2) : (M × ℝ) × unitInterval) :=
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
  let Fs : Square M ≃ₜ Square M :=
    { toFun := fun w => (((F 1 ((w.1.1, w.1.2.1), w.2)).1.1,
        ⟨(F 1 ((w.1.1, w.1.2.1), w.2)).1.2, mem01 w⟩), (F 1 ((w.1.1, w.1.2.1), w.2)).2)
      invFun := fun w => ((((F 1).symm ((w.1.1, w.1.2.1), w.2)).1.1,
        ⟨((F 1).symm ((w.1.1, w.1.2.1), w.2)).1.2, mem01' w⟩),
        ((F 1).symm ((w.1.1, w.1.2.1), w.2)).2)
      left_inv := fun w => by
        have k := (F 1).symm_apply_apply ((w.1.1, w.1.2.1), w.2)
        refine Prod.ext (Prod.ext (congrArg (fun p => p.1.1) k)
          (Subtype.ext (congrArg (fun p => p.1.2) k))) (congrArg (fun p => p.2) k)
      right_inv := fun w => by
        have k := (F 1).apply_symm_apply ((w.1.1, w.1.2.1), w.2)
        refine Prod.ext (Prod.ext (congrArg (fun p => p.1.1) k)
          (Subtype.ext (congrArg (fun p => p.1.2) k))) (congrArg (fun p => p.2) k)
      continuous_toFun := by
        have a := (F 1).continuous.comp cin
        exact ((continuous_fst.comp (continuous_fst.comp a)).prodMk
          ((continuous_snd.comp (continuous_fst.comp a)).subtype_mk _)).prodMk
          (continuous_snd.comp a)
      continuous_invFun := by
        have a := (F 1).symm.continuous.comp cin
        exact ((continuous_fst.comp (continuous_fst.comp a)).prodMk
          ((continuous_snd.comp (continuous_fst.comp a)).subtype_mk _)).prodMk
          (continuous_snd.comp a) }
  have Fso : IsOpenEmbedding Fs := Fs.isOpenEmbedding
  set lS := line.restrict strip with hlS
  set σl := σ.prod lS with hσl
  set τs := σl.prod interval with hτs
  set γ := stripStructure hb Γ.total with hγ
  set τg := γ.prod interval with hτg
  set Θ₁ := Θ₀.comap Fs Fso with hΘ₁
  have xs : Continuous fun w : Square M => w.1.1 := continuous_fst.comp continuous_fst
  have ss : Continuous fun w : Square M => (w.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have tsq : Continuous fun w : Square M => (w.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have keep : ∀ (w : Square M) (O : Opens (Square M)), w ∈ O → (∀ v ∈ O, Fs v = v) →
      (∃ O' : Opens (Square M), w ∈ O' ∧ Θ₀.restrict O' = τs.restrict O') →
      ∃ O' : Opens (Square M), w ∈ O' ∧ Θ₁.restrict O' = τs.restrict O' := by
    rintro w O wO fix ⟨O', wO', eq⟩
    refine ⟨O ⊓ O', ⟨wO, wO'⟩, ?_⟩
    have le : O ⊓ O' ≤ O' := inf_le_right
    have v : IsOpenEmbedding (Subtype.val : (O ⊓ O' : Opens (Square M)) → Square M) :=
      (O ⊓ O').isOpen.isOpenEmbedding_subtypeVal
    have k := comap_eq_of_eq_restrict eq v fun y => le y.2
    change (Θ₀.comap Fs Fso).comap Subtype.val v = τs.comap Subtype.val v
    rw [comap_comp]
    have i : (Fs ∘ (Subtype.val : (O ⊓ O' : Opens (Square M)) → Square M)) = Subtype.val :=
      funext fun y => fix y.1 y.2.1
    simp only [i]
    exact k
  have Fsfix : ∀ w : Square M, F 1 ((w.1.1, w.1.2.1), w.2) = ((w.1.1, w.1.2.1), w.2) →
      Fs w = w := fun w k =>
    Prod.ext (Prod.ext (congrArg (fun p => p.1.1) k)
      (Subtype.ext (congrArg (fun p => p.1.2) k))) (congrArg (fun p => p.2) k)
  have Fsfar : ∀ w : Square M, (w.1.2 : ℝ) < 1 / 2 → Fs w = w := by
    intro w h
    refine Fsfix w (Ffar 1 _ ?_)
    change 3 / 4 ≤ (1 - (w.1.2 : ℝ)) / W w.1.1
    rw [le_div_iff₀ (W0 _)]
    have := W1 w.1.1
    linarith
  have Zopen : IsOpen {w : Square M | (w.1.1, w.2) ∈ Zf} :=
    Zfo.preimage (xs.prodMk continuous_snd)
  have Fsz : ∀ w : Square M, (w.1.1, w.2) ∈ Zf → Fs w = w := fun w h =>
    Fsfix w (Ffix 1 _ fun a => fZ a _ h)
  have Θt : ∀ w : Square M, (w.1.1, w.2) ∈ Zf → (w.2 : ℝ) < c w.1.1 →
      ∃ O : Opens (Square M), w ∈ O ∧ Θ₁.restrict O = τs.restrict O := fun w hz ht =>
    keep w ⟨_, Zopen⟩ hz (fun v hv => Fsz v hv) (ΘA w (Or.inl ht))
  have Θs : ∀ w : Square M, (w.1.2 : ℝ) < c w.1.1 →
      ∃ O : Opens (Square M), w ∈ O ∧ Θ₁.restrict O = τs.restrict O := fun w hs => by
    refine keep w ⟨{v | (v.1.2 : ℝ) < 1 / 2}, isOpen_lt ss continuous_const⟩ ?_
      (fun v hv => Fsfar v hv) (ΘA w (Or.inr (Or.inl hs)))
    change (w.1.2 : ℝ) < 1 / 2
    have := (ct w.1.1).2.1
    linarith
  obtain ⟨Nx, Nxo, CN, NZ⟩ := exists_fixed_tube (S := C) Zfo
    fun z hz => subZf (Or.inr hz)
  have Θx : ∀ w : Square M, w.1.1 ∈ Nx → w.1.1 ∈ U →
      ∃ O : Opens (Square M), w ∈ O ∧ Θ₁.restrict O = τs.restrict O := fun w hx hu =>
    keep w ⟨Prod.fst ⁻¹' (Prod.fst ⁻¹' Nx), (Nxo.preimage continuous_fst).preimage
      continuous_fst⟩ hx (fun v hv => Fsz v (NZ ⟨hv, mem_univ _⟩))
      (ΘA w (Or.inr (Or.inr hu)))
  let E : (M × unitInterval) × strip → Square M := fun z => ((z.1.1, z.2), z.1.2)
  let E' : Square M → (M × unitInterval) × strip := fun w => ((w.1.1, w.2), w.1.2)
  have Ec : Continuous E := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)
  have E'c : Continuous E' := (xs.prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)
  set Γl := Γ.total.prod lS with hΓl
  have swap : ∀ ρ : DiffStructure (manifoldModel (n + 1)) M,
      ((ρ.prod interval).prod lS).Smooth ((ρ.prod lS).prod interval) E ∧
      ((ρ.prod lS).prod interval).Smooth ((ρ.prod interval).prod lS) E' := by
    intro ρ
    constructor
    · have a : ((ρ.prod interval).prod lS).Smooth (ρ.prod interval) Prod.fst := smooth_fst _ _
      exact ((((smooth_fst ρ interval).comp a).prodMk (smooth_snd _ lS)).prodMk
        ((smooth_snd ρ interval).comp a))
    · have a : ((ρ.prod lS).prod interval).Smooth (ρ.prod lS) Prod.fst := smooth_fst _ _
      exact ((((smooth_fst ρ lS).comp a).prodMk (smooth_snd _ interval)).prodMk
        ((smooth_snd ρ lS).comp a))
  have vS : IsOpenEmbedding (inStrip (M := M)) := isOpenEmbedding_inStrip
  have down : γ.Smooth Γ.total inStrip :=
    (Γ.total.smooth_comap vS).comp (smooth_stripStructure hb Γ.total).2
  have up : ∀ [Nonempty (M × strip)],
      Γ.total.SmoothOn γ (invFun inStrip) (range (inStrip (M := M))) := by
    intro _
    have a := Γ.total.smoothOn_invFun_comap vS
    have b := SmoothOn.trans a (Smooth.smoothOn (smooth_stripStructure hb Γ.total).1 univ)
      (mapsTo_univ _ _)
    exact b
  have affine : (line.restrict strip).Smooth interval (fun s : strip =>
        (⟨(2 - (s : ℝ)) / 4, by
          have := s.2.1
          have := s.2.2
          constructor <;> linarith⟩ : unitInterval)) ∧
      ∀ {Y : Type _} [TopologicalSpace Y] (β : DiffStructure
        ((((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1))) Y) (g : Y → unitInterval)
        (a : Y → strip), β.Smooth interval g → (∀ y, (a y : ℝ) = 2 - 4 * (g y : ℝ)) →
        β.Smooth lS a := by
    have w : IsOpenEmbedding (Subtype.val : strip → ℝ) := strip.isOpen.isOpenEmbedding_subtypeVal
    have sv : lS.Smooth lineStructure Subtype.val := line.smooth_comap w
    constructor
    · refine smooth_into_interval ((smooth_vector_iff _ _).2 ?_)
      have v := (smooth_vector_iff lS _).1 sv
      let _ := lS.chartedSpace
      exact (((contDiff_const.sub contDiff_id).div_const 4 :
        ContDiff ℝ ∞ fun r : ℝ => (2 - r) / 4).contMDiff).comp v
    · intro Y _ β g a hg ha
      refine smooth_into_restrict ((smooth_vector_iff β _).2 ?_)
      have v := (smooth_vector_iff β _).1 (smooth_interval_val.comp hg)
      have k : (fun y => (a y : ℝ)) = (fun r : ℝ => 2 - 4 * r) ∘ fun y => (g y : ℝ) := funext ha
      let _ := β.chartedSpace
      rw [k]
      exact ((contDiff_const.sub (contDiff_const.mul contDiff_id) :
        ContDiff ℝ ∞ fun r : ℝ => 2 - 4 * r).contMDiff).comp v
  set Rg : Set (Square M) := {w | 1 - δ w.1.1 / 8 < (w.1.2 : ℝ)} with hRg
  have P : ∀ w ∈ Rg,
      (∃ u : Set ((M × unitInterval) × strip), IsOpen u ∧ E' w ∈ u ∧ Γl.SmoothOn Θ₀ E u) ∧
      ∃ u : Set (Square M), IsOpen u ∧ w ∈ u ∧ Θ₀.SmoothOn Γl E' u := by
    intro w hw
    have : Nonempty (M × strip) := ⟨w.1⟩
    have hw' : 1 - δ w.1.1 / 8 < (w.1.2 : ℝ) := hw
    have d1 := (δt w.1.1).1
    have d3 := (δt w.1.1).2.1
    have product : ∀ (ρ : DiffStructure (manifoldModel (n + 1)) M)
        (O : Opens (Square M)) (Q : Opens (M × unitInterval)) (Q' : Opens (Square M)),
        w ∈ O → w ∈ Q' → (w.1.1, w.2) ∈ Q →
        Θ₀.restrict O = τg.restrict O →
        Γ.total.restrict Q = (ρ.prod interval).restrict Q →
        τg.restrict Q' = ((ρ.prod lS).prod interval).restrict Q' →
        (∃ u : Set ((M × unitInterval) × strip), IsOpen u ∧ E' w ∈ u ∧ Γl.SmoothOn Θ₀ E u) ∧
        ∃ u : Set (Square M), IsOpen u ∧ w ∈ u ∧ Θ₀.SmoothOn Γl E' u := by
      intro ρ O Q Q' wO wQ' wQ eO eQ eQ'
      have eO' : Θ₀.restrict (O ⊓ Q') = ((ρ.prod lS).prod interval).restrict (O ⊓ Q') := by
        have v : IsOpenEmbedding (Subtype.val : (O ⊓ Q' : Opens (Square M)) → Square M) :=
          (O ⊓ Q').isOpen.isOpenEmbedding_subtypeVal
        exact (comap_eq_of_eq_restrict eO v fun y => y.2.1).trans
          (comap_eq_of_eq_restrict eQ' v fun y => y.2.2)
      set QS : Opens ((M × unitInterval) × strip) :=
        ⟨Prod.fst ⁻¹' (Q : Set (M × unitInterval)), Q.isOpen.preimage continuous_fst⟩ with hQS
      have eQS : Γl.restrict QS = ((ρ.prod interval).prod lS).restrict QS :=
        prod_restrict_eq lS eQ fun z hz => hz
      constructor
      · refine ⟨QS ∩ E ⁻¹' (O ⊓ Q' : Opens (Square M)), QS.isOpen.inter
          ((O ⊓ Q').isOpen.preimage Ec), ⟨wQ, wO, wQ'⟩, ?_⟩
        have a : Γl.SmoothOn ((ρ.prod interval).prod lS) id QS := smoothOn_id_of_restrict_eq eQS
        have b := SmoothOn.trans (a.restrictSet
          (inter_subset_left (t := E ⁻¹' (O ⊓ Q' : Opens (Square M)))))
          (Smooth.smoothOn (swap ρ).1 univ) (mapsTo_univ _ _)
        exact SmoothOn.trans b (smoothOn_id_of_restrict_eq eO'.symm) fun z hz => hz.2
      · refine ⟨(O ⊓ Q' : Opens (Square M)) ∩ E' ⁻¹' QS, (O ⊓ Q').isOpen.inter
          (QS.isOpen.preimage E'c), ⟨⟨wO, wQ'⟩, wQ⟩, ?_⟩
        have a : Θ₀.SmoothOn ((ρ.prod lS).prod interval) id (O ⊓ Q' : Opens (Square M)) :=
          smoothOn_id_of_restrict_eq eO'
        have b := SmoothOn.trans (a.restrictSet
          (inter_subset_left (t := E' ⁻¹' (QS : Set ((M × unitInterval) × strip)))))
          (Smooth.smoothOn (swap ρ).2 univ) (mapsTo_univ _ _)
        exact SmoothOn.trans b (smoothOn_id_of_restrict_eq eQS.symm) fun z hz => hz.2
    have q1 : ∀ v : Square M, 1 - δ v.1.1 < (v.1.2 : ℝ) → v ∈
        (⟨{v | 1 - δ v.1.1 < (v.1.2 : ℝ)}, isOpen_lt (continuous_const.sub (δc.comp xs)) ss⟩ :
          Opens (Square M)) := fun v h => h
    rcases lt_or_ge (w.2 : ℝ) (c w.1.1) with ht | ht
    · obtain ⟨O, wO, eO⟩ := ΘA w (Or.inl ht)
      have wQ : (w.1.1, w.2) ∈ P₀s := (ct w.1.1).2.2 _ ht
      set QS : Opens ((M × unitInterval) × strip) :=
        ⟨Prod.fst ⁻¹' (P₀s : Set (M × unitInterval)), P₀s.isOpen.preimage continuous_fst⟩ with hQS
      have eQS : Γl.restrict QS = ((σ.prod interval).prod lS).restrict QS :=
        prod_restrict_eq lS e₀ fun z hz => hz
      constructor
      · refine ⟨QS ∩ E ⁻¹' O, QS.isOpen.inter (O.isOpen.preimage Ec), ⟨wQ, wO⟩, ?_⟩
        have a : Γl.SmoothOn ((σ.prod interval).prod lS) id QS := smoothOn_id_of_restrict_eq eQS
        have b := SmoothOn.trans (a.restrictSet (inter_subset_left (t := E ⁻¹' O)))
          (Smooth.smoothOn (swap σ).1 univ) (mapsTo_univ _ _)
        exact SmoothOn.trans b (smoothOn_id_of_restrict_eq eO.symm) fun z hz => hz.2
      · refine ⟨O ∩ E' ⁻¹' QS, O.isOpen.inter (QS.isOpen.preimage E'c), ⟨wO, wQ⟩, ?_⟩
        have a : Θ₀.SmoothOn τs id O := smoothOn_id_of_restrict_eq eO
        have b := SmoothOn.trans (a.restrictSet (inter_subset_left (t := E' ⁻¹' QS)))
          (Smooth.smoothOn (swap σ).2 univ) (mapsTo_univ _ _)
        exact SmoothOn.trans b (smoothOn_id_of_restrict_eq eQS.symm) fun z hz => hz.2
    rcases lt_or_ge (1 - 5 * δ w.1.1 / 8) (w.2 : ℝ) with ht' | ht'
    · obtain ⟨O, wO, eO⟩ := ΘC w ht'
      set Q' : Opens (Square M) := ⟨{v | 1 - δ v.1.1 < (v.1.2 : ℝ)},
        isOpen_lt (continuous_const.sub (δc.comp xs)) ss⟩ with hQ'
      have wQ' : w ∈ Q' := by
        change 1 - δ w.1.1 < (w.1.2 : ℝ)
        linarith
      have wQ : (w.1.1, w.2) ∈ P₁ := (δt w.1.1).2.2.2 _ (by linarith)
      refine product α O P₁ Q' wO wQ' wQ eO e₁ ?_
      set Q₁ : Opens (M × strip) := ⟨{y | 1 - δ y.1 < (y.2 : ℝ)},
        isOpen_lt (continuous_const.sub (δc.comp continuous_fst))
          (continuous_subtype_val.comp continuous_snd)⟩ with hQ₁
      have g₁ : γ.restrict Q₁ = (α.prod lS).restrict Q₁ :=
        stripStructure_restrict hb Γ.total α e₁ fun y hy => (δt y.1).2.2.2 _ hy
      exact prod_restrict_eq interval g₁ fun z hz => hz
    have t0 : 0 < (w.2 : ℝ) := (ct w.1.1).1.trans_le ht
    have t2 : (w.2 : ℝ) < 1 - δ w.1.1 / 2 := by linarith
    have t1 : (w.2 : ℝ) < 1 := by linarith
    set K : Opens (Square M) := middle ⊓ ⟨{v | (v.2 : ℝ) < 1 - δ v.1.1 / 2},
      isOpen_lt tsq (continuous_const.sub ((δc.comp xs).div_const 2))⟩ ⊓
      ⟨{v | 1 - δ v.1.1 / 8 < (v.1.2 : ℝ)},
        isOpen_lt (continuous_const.sub ((δc.comp xs).div_const 8)) ss⟩ with hK
    have wK : w ∈ K := ⟨⟨⟨t0, t1⟩, t2⟩, hw'⟩
    have Km : K ≤ middle := inf_le_left.trans inf_le_left
    have d0 : ∀ x, δ x ∈ Ioo (0 : ℝ) 1 := fun x =>
      ⟨(δt x).1, lt_of_le_of_lt (δt x).2.1 (by norm_num)⟩
    set g : middle (M := M) → Square M := corner d0 with hg
    have go : IsOpenEmbedding g := isOpenEmbedding_corner δc d0
    have eg : Θ₀.restrict middle = τg.comap g go := ΘB w t0 t1 g go fun _ => rfl
    have val : ∀ v : middle (M := M), v.1 ∈ K →
        g v = ((v.1.1.1, ⟨v.1.2, v.2⟩),
          (⟨(2 - (v.1.1.2 : ℝ)) / 4, by
            have := v.1.1.2.2.1
            have := v.1.1.2.2.2
            constructor <;> linarith⟩ : unitInterval)) := by
      intro v hv
      have k := d0 v.1.1.1
      have a1 := (δt v.1.1.1).2.1
      have a2 : (v.1.2 : ℝ) < 1 - δ v.1.1.1 / 2 := hv.1.2
      have a3 : 1 - δ v.1.1.1 / 8 < (v.1.1.2 : ℝ) := hv.2
      have far : (v.1.2 : ℝ) + 3 * scale (δ v.1.1.1) v.1.2 ≤ v.1.1.2 := by
        have sle := scale_le k.1 k.2 v.2.1
        rcases lt_or_ge (v.1.2 : ℝ) (1 / 4) with h | h
        · linarith
        · have es : scale (δ v.1.1.1) v.1.2 = v.1.2 * (δ v.1.1.1 / 8) := by
            rw [scale, width_of_ge h]
          rw [es]
          have m := mul_le_mul_of_nonneg_right a2.le
            (show 0 ≤ 1 + 3 * (δ v.1.1.1 / 8) by linarith [k.1])
          linarith [mul_pos k.1 k.1, k.1]
      have t := turn_eq_of_ge k.1 k.2 (s := v.1.1.2) v.2.1 far
      refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_)
      · exact congrArg (fun p => p.2.1) t
      · change (turn (parameter δ v.1)).2.2 = (2 - (v.1.1.2 : ℝ)) / 4
        have := congrArg (fun p => p.2.2) t
        refine this.trans ?_
        ring
    have vm : IsOpenEmbedding (Subtype.val : middle (M := M) → Square M) :=
      middle.isOpen.isOpenEmbedding_subtypeVal
    have : Nonempty (middle (M := M)) := ⟨⟨w, ⟨t0, t1⟩⟩⟩
    have valS : (Θ₀.restrict middle).Smooth Θ₀ Subtype.val := Θ₀.smooth_comap vm
    have valI : Θ₀.SmoothOn (Θ₀.restrict middle) (invFun Subtype.val)
        (range (Subtype.val : middle (M := M) → Square M)) := Θ₀.smoothOn_invFun_comap vm
    have gS : (Θ₀.restrict middle).Smooth τg g := eg ▸ τg.smooth_comap go
    have gI : τg.SmoothOn (Θ₀.restrict middle) (invFun g) (range g) :=
      eg ▸ τg.smoothOn_invFun_comap go
    constructor
    · set Kp : Set ((M × unitInterval) × strip) := E ⁻¹' K with hKp
      have Kpo : IsOpen Kp := K.isOpen.preimage Ec
      refine ⟨Kp, Kpo, wK, ?_⟩
      let G : (M × unitInterval) × strip → Square M := fun z =>
        ((invFun inStrip z.1 : M × strip),
          (⟨(2 - (z.2 : ℝ)) / 4, by
            have := z.2.2.1
            have := z.2.2.2
            constructor <;> linarith⟩ : unitInterval))
      have inv : ∀ z ∈ Kp, ∃ v : middle (M := M), v.1 = E z ∧ g v = G z := by
        intro z hz
        have hz' : E z ∈ K := hz
        refine ⟨⟨E z, Km hz'⟩, rfl, ?_⟩
        rw [val _ hz']
        have : Nonempty (M × strip) := ⟨(z.1.1, ⟨z.1.2, Km hz'⟩)⟩
        have m : inStrip (z.1.1, (⟨z.1.2, Km hz'⟩ : strip)) = z.1 := rfl
        refine Prod.ext ?_ rfl
        change (z.1.1, (⟨z.1.2, Km hz'⟩ : strip)) = (invFun inStrip z.1 : M × strip)
        conv_rhs => rw [← m, leftInverse_invFun vS.injective]
      have GS : Γl.SmoothOn τg G Kp := by
        refine (smoothOn_iff_restrict Γl τg G ⟨Kp, Kpo⟩).2 ?_
        set β := Γl.restrict ⟨Kp, Kpo⟩ with hβ
        have v : β.Smooth Γl Subtype.val :=
          Γl.smooth_comap (Kpo.isOpenEmbedding_subtypeVal)
        refine Smooth.prodMk (f := fun y : (⟨Kp, Kpo⟩ : Opens _) => invFun inStrip y.1.1)
          (g := fun y : (⟨Kp, Kpo⟩ : Opens _) => (G y.1).2) ?_ ?_
        · have a : β.Smooth Γ.total fun y => y.1.1 := (smooth_fst Γ.total lS).comp v
          have ro : IsOpen (range (inStrip (M := M))) := vS.isOpen_range
          exact Smooth.compOn up ro a fun y =>
            ⟨(y.1.1.1, ⟨y.1.1.2, Km (show E y.1 ∈ K from y.2)⟩), rfl⟩
        · exact affine.1.comp ((smooth_snd Γ.total lS).comp v)
      have maps : MapsTo G Kp (range g) := fun z hz => by
        obtain ⟨v, -, e⟩ := inv z hz
        exact ⟨v, e⟩
      have a := SmoothOn.trans GS gI maps
      have b := SmoothOn.trans a (Smooth.smoothOn valS univ) (mapsTo_univ _ _)
      refine b.of_eqOn fun z hz => ?_
      obtain ⟨v, e1, e2⟩ := inv z hz
      change E z = (invFun g (G z)).1
      rw [← e2, leftInverse_invFun go.injective, e1]
    · refine ⟨K, K.isOpen, wK, ?_⟩
      have a : Θ₀.SmoothOn (Θ₀.restrict middle) (invFun Subtype.val) K :=
        valI.restrictSet fun v hv => ⟨⟨v, Km hv⟩, rfl⟩
      have b := (smoothOn_iff_restrict Θ₀ τg _ K).1
        (SmoothOn.trans a (Smooth.smoothOn gS univ) (mapsTo_univ _ _))
      refine (smoothOn_iff_restrict Θ₀ Γl E' K).2 ?_
      set β := Θ₀.restrict K with hβ
      have comp1 : β.Smooth τg fun y : K => g ⟨y.1, Km y.2⟩ := by
        have e : (g ∘ invFun Subtype.val) ∘ (Subtype.val : K → Square M)
            = fun y : K => g ⟨y.1, Km y.2⟩ := funext fun y => by
          change g (invFun Subtype.val y.1) = _
          have k : (Subtype.val : middle (M := M) → Square M) ⟨y.1, Km y.2⟩ = y.1 := rfl
          conv_lhs => rw [← k, leftInverse_invFun vm.injective]
        rwa [e] at b
      have first : β.Smooth Γ.total fun y : K => (y.1.1.1, y.1.2) := by
        have p1 : τg.Smooth γ Prod.fst := smooth_fst _ _
        have q := down.comp (p1.comp comp1)
        have e : (inStrip ∘ Prod.fst ∘ fun y : K => g ⟨y.1, Km y.2⟩)
            = fun y : K => (y.1.1.1, y.1.2) := funext fun y => by
          change inStrip (g ⟨y.1, Km y.2⟩).1 = _
          rw [val ⟨y.1, Km y.2⟩ y.2]
          rfl
        rwa [e] at q
      have second : β.Smooth lS fun y : K => y.1.1.2 := by
        refine affine.2 β (fun y : K => (g ⟨y.1, Km y.2⟩).2) _ ?_ fun y => ?_
        · exact (smooth_snd γ interval).comp comp1
        · rw [val ⟨y.1, Km y.2⟩ y.2]
          change (y.1.1.2 : ℝ) = 2 - 4 * ((2 - (y.1.1.2 : ℝ)) / 4)
          ring
      exact first.prodMk second
  have PE : Γl.SmoothOn Θ₀ E (E ⁻¹' Rg) := by
    refine smoothOn_of_local fun z hz => ?_
    obtain ⟨u, uo, zu, k⟩ := (P (E z) hz).1
    exact ⟨u, uo, zu, k⟩
  have PE' : Θ₀.SmoothOn Γl E' Rg := smoothOn_of_local fun w hw => (P w hw).2
  have f1S : (σ.prod interval).Smooth Γ.total (f.slice 1) := f1e ▸ Γ.total.smooth_comap f1o
  have f1I : Γ.total.Smooth (σ.prod interval) (f.slice 1).symm := by
    cases isEmpty_or_nonempty (M × unitInterval) with
    | inl h =>
      intro x
      exact (h.false x).elim
    | inr h =>
    have : Nonempty (M × unitInterval) := h
    have a := Γ.total.smoothOn_invFun_comap f1o
    rw [f1e, (f.slice 1).surjective.range_eq] at a
    have i : invFun (f.slice 1) = (f.slice 1).symm := by
      funext z
      refine (f.slice 1).injective ?_
      rw [(f.slice 1).apply_symm_apply]
      exact invFun_eq ((f.slice 1).surjective z)
    rw [i] at a
    exact smooth_of_smoothOn_nhds fun x => ⟨univ, isOpen_univ, mem_univ _, a⟩
  have Θe : ∀ w : Square M, 1 - W w.1.1 / 8 < (w.1.2 : ℝ) →
      ∃ O : Opens (Square M), w ∈ O ∧ Θ₁.restrict O = τs.restrict O := by
    intro w hw
    set O : Opens (Square M) := ⟨{v | 1 - W v.1.1 / 8 < (v.1.2 : ℝ)},
      isOpen_lt (continuous_const.sub ((Wc.comp xs).div_const 8)) ss⟩ with hO
    refine ⟨O, hw, ?_⟩
    have data : ∀ v ∈ O, Fs v = E (Prod.map (f.slice 1) id (E' v)) ∧ Fs v ∈ Rg := by
      intro v hv
      have hv' : 1 - W v.1.1 / 8 < (v.1.2 : ℝ) := hv
      have b := abs_sub_lt_iff.1 (show |W (f.slice 1 (v.1.1, v.2)).1 - W v.1.1| < W v.1.1 / 8 by
        have d : dist (f.slice 1 (v.1.1, v.2)).1 v.1.1 < ε₁ v.1.1 := fsmall 1 (v.1.1, v.2)
        have m : (v.1.1, (f.slice 1 (v.1.1, v.2)).1) ∈ Z0 := by
          refine mem_of_dist_lt_gauge (x := (v.1.1, v.1.1)) ?_
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
          exact d.trans_le (min_le_right _ _)
        exact m)
      have w0 := W0 v.1.1
      have k := Fnear 1 ((v.1.1, v.1.2.1), v.2) (by
        change 1 - (v.1.2 : ℝ) ≤ W (f.slice 1 (v.1.1, v.2)).1 / 4
        linarith [b.2])
      have e : Fs v = E (Prod.map (f.slice 1) id (E' v)) :=
        Prod.ext (Prod.ext (congrArg (fun p => p.1.1) k)
          (Subtype.ext (congrArg (fun p => p.1.2) k))) (congrArg (fun p => p.2) k)
      refine ⟨e, ?_⟩
      rw [e]
      change 1 - δ (f.slice 1 (v.1.1, v.2)).1 / 8 < (v.1.2 : ℝ)
      have h16 : W (f.slice 1 (v.1.1, v.2)).1 = δ (f.slice 1 (v.1.1, v.2)).1 / 16 := rfl
      linarith [b.2]
    have s1 : τs.Smooth Γl (Prod.map (f.slice 1) id ∘ E') := by
      have a : ((σ.prod interval).prod lS).Smooth Γl (Prod.map (f.slice 1) id) :=
        (f1S.comp (smooth_fst _ lS)).prodMk (smooth_snd (σ.prod interval) lS)
      exact a.comp (swap σ).2
    have fwdS : τs.SmoothOn Θ₀ Fs O := by
      have a := SmoothOn.trans (Smooth.smoothOn s1 O) PE fun v hv => by
        change E (Prod.map (f.slice 1) id (E' v)) ∈ Rg
        rw [← (data v hv).1]
        exact (data v hv).2
      exact a.of_eqOn fun v hv => (data v hv).1
    have bwdS : Θ₀.SmoothOn τs Fs.symm (Fs '' O) := by
      have a : Γl.Smooth τs (E ∘ Prod.map (f.slice 1).symm id) := by
        have b : Γl.Smooth ((σ.prod interval).prod lS) (Prod.map (f.slice 1).symm id) :=
          (f1I.comp (smooth_fst _ lS)).prodMk (smooth_snd Γ.total lS)
        exact (swap σ).1.comp b
      have img : Fs '' O ⊆ Rg := by
        rintro _ ⟨v, hv, rfl⟩
        exact (data v hv).2
      have b := SmoothOn.trans (PE'.restrictSet img) (Smooth.smoothOn a univ) (mapsTo_univ _ _)
      refine b.of_eqOn fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := hy
      rw [Fs.symm_apply_apply, (data v hv).1]
      change v = E (Prod.map (f.slice 1).symm id (E' (E (Prod.map (f.slice 1) id (E' v)))))
      change v = E ((f.slice 1).symm (f.slice 1 (E' v).1), (E' v).2)
      rw [(f.slice 1).symm_apply_apply]
    exact restrict_comap_homeomorph Fs fwdS bwdS
  have level1 : ∀ x : M × strip, (Fs (x, 1)).2 = 1 := fun x => at1 _ x.1
  have level1' : ∀ x : M × strip, (Fs.symm (x, 1)).2 = 1 := fun x => at1' _ x.1
  let K : (M × strip) ≃ₜ (M × strip) :=
    { toFun := fun x => (Fs (x, 1)).1
      invFun := fun x => (Fs.symm (x, 1)).1
      left_inv := fun x => by
        have k : ((Fs (x, 1)).1, (1 : unitInterval)) = Fs (x, 1) :=
          Prod.ext rfl (level1 x).symm
        change (Fs.symm ((Fs (x, 1)).1, 1)).1 = x
        rw [k, Fs.symm_apply_apply]
      right_inv := fun x => by
        have k : ((Fs.symm (x, 1)).1, (1 : unitInterval)) = Fs.symm (x, 1) :=
          Prod.ext rfl (level1' x).symm
        change (Fs ((Fs.symm (x, 1)).1, 1)).1 = x
        rw [k, Fs.apply_symm_apply]
      continuous_toFun := continuous_fst.comp (Fs.continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp (Fs.symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have FsK : ∀ x : M × strip, Fs (x, 1) = (K x, 1) := fun x => Prod.ext rfl (level1 x)
  have glueOpen : ∀ (β β' : DiffStructure (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1))
      (Square M)) (A : Set (Square M)),
      (∀ w ∈ A, ∃ O : Opens (Square M), w ∈ O ∧ β.restrict O = β'.restrict O) →
      ∃ O : Opens (Square M), A ⊆ O ∧ β.restrict O = β'.restrict O := by
    intro β β' A h
    refine ⟨⟨⋃₀ {V | ∃ O : Opens (Square M), (O : Set (Square M)) = V ∧
      β.restrict O = β'.restrict O}, isOpen_sUnion fun V ⟨O, e, _⟩ => e ▸ O.isOpen⟩,
      fun w hw => ?_, restrict_eq_of_forall fun y hy => ?_⟩
    · obtain ⟨O, wO, e⟩ := h w hw
      exact ⟨O, ⟨O, rfl, e⟩, wO⟩
    · obtain ⟨V, ⟨O, rfl, e⟩, yO⟩ := hy
      exact ⟨O, yO, e⟩
  obtain ⟨O0, sO0, eO0⟩ := glueOpen Θ₁ τs (univ ×ˢ {0}) fun w hw => by
    have t0 : w.2 = 0 := hw.2
    refine Θt w (subZf (Or.inl (Or.inr ⟨mem_univ _, t0⟩))) ?_
    rw [t0]
    exact (ct w.1.1).1
  have slice0 : σl.IsSliceOf Θ₁ 0 :=
    (isSliceOf_prod σl interval 0).of_restrict_eq eO0.symm fun x => sO0 ⟨mem_univ _, rfl⟩
  obtain ⟨O1, sO1, eO1⟩ := glueOpen Θ₀ τg (univ ×ˢ {1}) fun w hw => by
    have t1 : w.2 = 1 := hw.2
    refine ΘC w ?_
    rw [t1]
    have := (δt w.1.1).1
    change 1 - 5 * δ w.1.1 / 8 < 1
    linarith
  have slice1' : γ.IsSliceOf Θ₀ 1 :=
    (isSliceOf_prod γ interval 1).of_restrict_eq eO1.symm fun x => sO1 ⟨mem_univ _, rfl⟩
  have slice1 : (γ.comap K K.isOpenEmbedding).IsSliceOf Θ₁ 1 :=
    slice1'.comap (f := K) K.isOpenEmbedding Fso FsK
  set μ := lineModel n with hμ
  set Ψ := μ.prodRight (𝓡∂ 1) with hΨ
  set Sg := σl.changeModel μ with hSg
  set Γ' := (γ.comap K K.isOpenEmbedding).changeModel μ with hΓ'
  set total := Θ₁.changeModel Ψ with htotal
  have prodΨ : ∀ β : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × strip),
      (β.prod interval).changeModel Ψ = (β.changeModel μ).prod interval := fun β =>
    changeModel_prod β interval μ Ψ fun _ => rfl
  let lin : ((Fin (n + 1) → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have euclid : ∀ x : M × strip,
      ∃ φ : OpenPartialHomeomorph (M × strip) (Fin (n + 2) → ℝ), x ∈ φ.source := by
    intro x
    obtain ⟨c', hc'⟩ := exists_euclidean_chart hb x.1
    have v : IsOpenEmbedding (Subtype.val : strip → ℝ) := strip.isOpen.isOpenEmbedding_subtypeVal
    have : Nonempty strip := inferInstance
    refine ⟨(c'.prod (v.toOpenPartialHomeomorph _)).transHomeomorph lin.toHomeomorph,
      hc', mem_univ _⟩
  have flat : ∀ (β : DiffStructure (manifoldModel (n + 2)) (M × strip)), β.boundary = ∅ := by
    intro β
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨d, hd, xd⟩ := β.cover x
    obtain ⟨φ, xφ⟩ := euclid x
    have pos := pos_of_euclidean_chart (k := n + 1) d φ xd xφ
    let _ := β.chartedSpace
    exact not_mem_frontier_of_pos pos ((mem_boundary_iff_of_chart xd).1 hx)
  have nocorner : ∀ w : Square M, ∃ d ∈ (Θ₀.changeModel Ψ).atlas, w ∈ d.source ∧
      ¬CornerAt d w := by
    intro w
    have fromProduct : ∀ (β : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × strip))
        (O : Opens (Square M)), w ∈ O → Θ₀.restrict O = (β.prod interval).restrict O →
        ∃ d ∈ (Θ₀.changeModel Ψ).atlas, w ∈ d.source ∧ ¬CornerAt d w := by
      intro β O wO eO
      have e : ((β.changeModel μ).prod interval).restrict O = (Θ₀.changeModel Ψ).restrict O := by
        rw [← prodΨ]
        unfold DiffStructure.restrict
        rw [← changeModel_comap, ← changeModel_comap]
        exact congrArg (fun τ => τ.changeModel Ψ) eO.symm
      obtain ⟨a, ha, xa⟩ := (β.changeModel μ).cover w.1
      obtain ⟨b, hb', xb⟩ := interval.cover w.2
      obtain ⟨d, hd, wd, val⟩ := exists_chart_of_restrict_eq e (prod_mem_atlas _ _ ha hb')
        (z := w) ⟨xa, xb⟩ wO
      refine ⟨d, hd, wd, fun cor => ?_⟩
      have c1 : manifoldModel (n + 2) (d w).1 ∈ frontier (range (manifoldModel (n + 2))) := cor.1
      rw [val] at c1
      have m : w.1 ∈ (β.changeModel μ).boundary := by
        let _ := (β.changeModel μ).chartedSpace
        exact (mem_boundary_iff_of_chart xa).2 c1
      rw [flat] at m
      exact m
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w.2 from w.2.2.1) with h | h
    · have t0 : w.2 = 0 := Subtype.ext h.symm
      obtain ⟨O, wO, eO⟩ := ΘA w (Or.inl (by
        rw [t0]
        exact (ct w.1.1).1))
      exact fromProduct σl O wO eO
    rcases eq_or_lt_of_le (show (w.2 : ℝ) ≤ 1 from w.2.2.2) with h' | h'
    · obtain ⟨O, wO, eO⟩ := ΘC w (by
        rw [h']
        have := (δt w.1.1).1
        linarith)
      exact fromProduct γ O wO eO
    obtain ⟨d, hd, wd⟩ := (Θ₀.changeModel Ψ).cover w
    refine ⟨d, hd, wd, fun cor => ?_⟩
    obtain ⟨φ, xφ⟩ := euclid w.1
    have vI : IsOpenEmbedding stripTime := isOpenEmbedding_stripTime
    have vS' : IsOpenEmbedding (Subtype.val : strip → ℝ) := strip.isOpen.isOpenEmbedding_subtypeVal
    let ψ := φ.prod ((vI.toOpenPartialHomeomorph stripTime).symm.trans
      (vS'.toOpenPartialHomeomorph _))
    have wψ : w ∈ ψ.source := by
      refine ⟨xφ, ?_, mem_univ _⟩
      exact ⟨⟨w.2, h, h'⟩, mem_univ _, rfl⟩
    have pos := pos_of_euclidean_corner_chart (k := n + 1) d ψ wd wψ
    have c2 : (𝓡∂ 1) (d w).2 ∈ frontier (range (𝓡∂ 1)) := cor.2
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at c2
    have z : (0 : ℝ) = (d w).2.1 0 := c2
    exact pos.ne z
  have corners : total.HasProductCorners Sg.boundary interval.boundary := by
    have e : total = (Θ₀.changeModel Ψ).comap Fs Fso := changeModel_comap Θ₀ Ψ Fso
    refine hasProductCorners_of_charts fun z => ?_
    obtain ⟨d, hd, wd, nc⟩ := nocorner (Fs z)
    have : Nonempty (Square M) := ⟨z⟩
    set g := Fso.toOpenPartialHomeomorph Fs with hg
    refine ⟨g.trans d, e ▸ (Θ₀.changeModel Ψ).mem_atlas_comap Fso hd, ⟨mem_univ _, wd⟩, ?_⟩
    have k : CornerAt (g.trans d) z ↔ CornerAt d (Fs z) := Iff.rfl
    rw [k, flat]
    exact ⟨fun c => (nc c).elim, fun c => c.1.elim⟩
  have s0 : Sg.IsSliceOf total 0 := slice0.changeModel μ Ψ
  have s1 : Γ'.IsSliceOf total 1 := slice1.changeModel μ Ψ
  have total_eq : ∀ O : Opens (Square M), Θ₁.restrict O = τs.restrict O →
      total.restrict O = (Sg.prod interval).restrict O := by
    intro O eO
    rw [hSg, ← prodΨ]
    unfold DiffStructure.restrict
    rw [htotal, ← changeModel_comap, ← changeModel_comap]
    exact congrArg (fun τ => τ.changeModel Ψ) eO
  obtain ⟨O₁, O₁o, CO₁, c₁⟩ := normal_exists_closure_subset hC (Nxo.inter hU)
    (subset_inter CN hCU)
  set C2 : Set (M × strip) := {z | z.1 ∈ closure O₁} ∪ {z | (z.2 : ℝ) ≤ c z.1 / 2} ∪
    {z | 1 - W z.1 / 16 ≤ (z.2 : ℝ)} with hC2
  set U2 : Set (M × strip) := {z | z.1 ∈ Nx ∩ U} ∪ {z | (z.2 : ℝ) < c z.1} ∪
    {z | 1 - W z.1 / 8 < (z.2 : ℝ)} with hU2
  have s2c : Continuous fun z : M × strip => (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have C2c : IsClosed C2 :=
    ((isClosed_closure.preimage continuous_fst).union
      (isClosed_le s2c ((cc.comp continuous_fst).div_const 2))).union
      (isClosed_le (continuous_const.sub ((Wc.comp continuous_fst).div_const 16)) s2c)
  have U2o : IsOpen U2 :=
    (((Nxo.inter hU).preimage continuous_fst).union
      (isOpen_lt s2c (cc.comp continuous_fst))).union
      (isOpen_lt (continuous_const.sub ((Wc.comp continuous_fst).div_const 8)) s2c)
  have C2U2 : C2 ⊆ U2 := by
    rintro z ((h | h) | h)
    · exact Or.inl (Or.inl (c₁ h))
    · refine Or.inl (Or.inr ?_)
      exact lt_of_le_of_lt h (half_lt_self (ct z.1).1)
    · refine Or.inr ?_
      change 1 - W z.1 / 8 < (z.2 : ℝ)
      have h' : 1 - W z.1 / 16 ≤ (z.2 : ℝ) := h
      linarith [W0 z.1]
  have hU2' : total.restrict ⟨U2 ×ˢ univ, U2o.prod isOpen_univ⟩
      = (Sg.prod interval).restrict ⟨U2 ×ˢ univ, U2o.prod isOpen_univ⟩ := by
    refine total_eq _ (restrict_eq_of_forall fun w hw => ?_)
    rcases hw.1 with (h | h) | h
    · exact Θx w h.1 h.2
    · exact Θs w h
    · exact Θe w h
  have h0'' : total.AgreeNear (Sg.prod interval) (univ ×ˢ {0}) := ⟨O0, sO0, total_eq O0 eO0⟩
  let _ : ChartedSpace (ManifoldHalfSpace (n + 2)) (M × strip) := Sg.chartedSpace
  obtain ⟨g, g0, gimb, grel, gresp, gsurj, gsmall⟩ :=
    concordance_implies_isotopy_majorant (m := n + 2) (by omega) (M := M × strip) (σ := Sg)
      (σ₁ := Γ') (flat Sg) ⟨total, corners, s0, s1⟩ h0'' (C := C2) (U := U2) (D := univ)
      (V := univ) C2c U2o C2U2 hU2' isClosed_univ isOpen_univ (subset_univ _)
      ⟨fun z => e z.1, ec.comp continuous_fst⟩ fun z => epos z.1
  obtain ⟨g1o, g1e⟩ : (Sg.prod interval).IsImbedding total (g.slice 1) :=
    isImbedding_of_near_univ (by rwa [union_univ, univ_prod_univ] at gimb)
  have G1e : Θ₁.comap (g.slice 1) g1o = τs := by
    have k := congrArg (fun τ => τ.changeModel Ψ.symm) g1e
    rw [htotal, ← changeModel_comap, changeModel_symm, hSg, ← prodΨ, changeModel_symm] at k
    exact k
  have gat1 : ∀ (τ : unitInterval) (x : M × strip), (g.slice τ (x, 1)).2 = 1 := fun τ x =>
    (gresp τ ⟨mem_univ x, mem_singleton _⟩).2
  have gat1' : ∀ (τ : unitInterval) (x : M × strip), ((g.slice τ).symm (x, 1)).2 = 1 := by
    intro τ x
    obtain ⟨z, hz, ez⟩ := gsurj τ (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from
      ⟨mem_univ _, mem_singleton _⟩)
    rw [← ez, (g.slice τ).symm_apply_apply]
    exact hz.2
  let k' : unitInterval → (M × strip) ≃ₜ (M × strip) := fun τ =>
    { toFun := fun x => (g.slice τ (x, 1)).1
      invFun := fun x => ((g.slice τ).symm (x, 1)).1
      left_inv := fun x => by
        have k : ((g.slice τ (x, 1)).1, (1 : unitInterval)) = g.slice τ (x, 1) :=
          Prod.ext rfl (gat1 τ x).symm
        change ((g.slice τ).symm ((g.slice τ (x, 1)).1, 1)).1 = x
        rw [k, (g.slice τ).symm_apply_apply]
      right_inv := fun x => by
        have k : (((g.slice τ).symm (x, 1)).1, (1 : unitInterval)) = (g.slice τ).symm (x, 1) :=
          Prod.ext rfl (gat1' τ x).symm
        change (g.slice τ (((g.slice τ).symm (x, 1)).1, 1)).1 = x
        rw [k, (g.slice τ).apply_symm_apply]
      continuous_toFun := continuous_fst.comp ((g.slice τ).continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp ((g.slice τ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have gc : Continuous fun p : unitInterval × ((M × strip) × unitInterval) => g.slice p.1 p.2 :=
    continuous_snd.comp g.toHomeomorph.continuous
  have gc' : Continuous fun p : unitInterval × ((M × strip) × unitInterval) =>
      (g.slice p.1).symm p.2 :=
    continuous_snd.comp g.toHomeomorph.symm.continuous
  have kc : Continuous fun p : unitInterval × (M × strip) => k' p.1 p.2 :=
    continuous_fst.comp (gc.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)))
  have kc' : Continuous fun p : unitInterval × (M × strip) => (k' p.1).symm p.2 :=
    continuous_fst.comp (gc'.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)))
  obtain ⟨Zg, Zgo, subZg, fixZg⟩ := grel
  have kfix : ∀ (τ : unitInterval) (x : M × strip), x ∈ C2 → k' τ x = x := by
    intro τ x hx
    have m : (x, (1 : unitInterval)) ∈ Zg := subZg (Or.inr ⟨hx, mem_univ _⟩)
    change (g.slice τ (x, 1)).1 = x
    rw [fixZg τ m, g0]
    rfl
  have k0 : ∀ x : M × strip, k' 0 x = x := fun x => by
    change (g.slice 0 (x, 1)).1 = x
    rw [g0]
    rfl
  have kfix' : ∀ (τ : unitInterval) (x : M × strip), x ∈ C2 → (k' τ).symm x = x := by
    intro τ x hx
    rw [Homeomorph.symm_apply_eq, kfix τ x hx]
  set H1 : (M × strip) ≃ₜ (M × strip) := (k' 1).trans K with hH1
  have FH : ∀ x : M × strip, Fs (g.slice 1 (x, 1)) = (H1 x, 1) := by
    intro x
    have a : g.slice 1 (x, 1) = (k' 1 x, 1) := Prod.ext rfl (gat1 1 x)
    rw [a, FsK]
    rfl
  have HS : σl.Smooth γ H1 := by
    have i0 : σl.Smooth τs fun x => (x, 1) := (isSliceOf_prod σl interval 1).1
    have i1 : τs.Smooth Θ₁ (g.slice 1) := G1e ▸ Θ₁.smooth_comap g1o
    have i2 : Θ₁.Smooth Θ₀ Fs := Θ₀.smooth_comap Fso
    have i3 : Θ₀.SmoothOn γ Prod.fst O1 := by
      have a : Θ₀.SmoothOn τg id O1 := smoothOn_id_of_restrict_eq eO1
      have b := SmoothOn.trans a (Smooth.smoothOn (smooth_fst γ interval) univ) (mapsTo_univ _ _)
      exact b
    have q := Smooth.compOn i3 O1.isOpen (i2.comp (i1.comp i0)) fun x => by
      change Fs (g.slice 1 (x, 1)) ∈ O1
      rw [FH]
      exact sO1 ⟨mem_univ _, rfl⟩
    have e' : (Prod.fst ∘ Fs ∘ g.slice 1 ∘ fun x : M × strip => (x, (1 : unitInterval)))
        = H1 := funext fun x => congrArg Prod.fst (FH x)
    rwa [e'] at q
  have HI : γ.Smooth σl H1.symm := by
    have inv : ∀ x : M × strip, (g.slice 1).symm (Fs.symm (x, 1)) = (H1.symm x, 1) := by
      intro x
      rw [Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq, FH, H1.apply_symm_apply]
    cases isEmpty_or_nonempty (Square M) with
    | inl h =>
      intro x
      exact (h.false (x, 0)).elim
    | inr h =>
    have : Nonempty (Square M) := h
    have i0 : γ.Smooth τg fun x => (x, 1) := (isSliceOf_prod γ interval 1).1
    have i1 : τg.SmoothOn Θ₀ id O1 := smoothOn_id_of_restrict_eq eO1.symm
    have i01 : γ.Smooth Θ₀ fun x => (x, 1) := by
      have q := Smooth.compOn i1 O1.isOpen i0 fun x => sO1 ⟨mem_univ _, rfl⟩
      exact q
    have i2 : Θ₀.SmoothOn Θ₁ (invFun Fs) (range Fs) := Θ₀.smoothOn_invFun_comap Fso
    have i2' : Θ₀.Smooth Θ₁ Fs.symm := by
      have e' : invFun Fs = Fs.symm := by
        funext z
        refine Fs.injective ?_
        rw [Fs.apply_symm_apply]
        exact invFun_eq (Fs.surjective z)
      rw [e', Fs.surjective.range_eq] at i2
      exact smooth_of_smoothOn_nhds fun x => ⟨univ, isOpen_univ, mem_univ _, i2⟩
    have i3 : Θ₁.Smooth τs (g.slice 1).symm := by
      have a := Θ₁.smoothOn_invFun_comap g1o
      rw [G1e, (g.slice 1).surjective.range_eq] at a
      have e' : invFun (g.slice 1) = (g.slice 1).symm := by
        funext z
        refine (g.slice 1).injective ?_
        rw [(g.slice 1).apply_symm_apply]
        exact invFun_eq ((g.slice 1).surjective z)
      rw [e'] at a
      exact smooth_of_smoothOn_nhds fun x => ⟨univ, isOpen_univ, mem_univ _, a⟩
    have q := (smooth_fst σl interval).comp (i3.comp (i2'.comp i01))
    have e' : (Prod.fst ∘ (g.slice 1).symm ∘ Fs.symm ∘ fun x : M × strip => (x, (1 : unitInterval)))
        = H1.symm := funext fun x => by
      rw [comp_apply, comp_apply, comp_apply, inv]
    rwa [e'] at q
  have HJ : (Γ.total.comap inStrip vS).comap H1 H1.isOpenEmbedding
      = (σ.prod interval).comap inStrip vS := by
    have e' : (σ.prod interval).comap inStrip vS
        = (σ.prod interval).comap inStrip isOpenEmbedding_inStrip := rfl
    have st := smooth_stripStructure hb (σ.prod interval)
    rw [stripStructure_prod] at st
    have fwd : ((σ.prod interval).comap inStrip vS).Smooth (Γ.total.comap inStrip vS) H1 :=
      (smooth_stripStructure hb Γ.total).2.comp (HS.comp st.1)
    have bwd : (Γ.total.comap inStrip vS).Smooth ((σ.prod interval).comap inStrip vS) H1.symm :=
      st.2.comp (HI.comp (smooth_stripStructure hb Γ.total).1)
    cases isEmpty_or_nonempty (M × strip) with
    | inl h => exact Subsingleton.elim _ _
    | inr h =>
    refine comap_eq_of_smooth H1.isOpenEmbedding fwd H1.symm_apply_apply ?_
    exact Smooth.smoothOn bwd _
  have ks : σ.Smooth α (fun x => (f.slice 1 (x, 1)).1) ∧
      α.Smooth σ (fun x => ((f.slice 1).symm (x, 1)).1) := by
    have near1 : ∀ x : M, (x, (1 : unitInterval)) ∈ P₁ := z₁
    have a1 : Γ.total.SmoothOn (α.prod interval) id P₁ := smoothOn_id_of_restrict_eq e₁
    have a2 : (α.prod interval).SmoothOn Γ.total id P₁ := smoothOn_id_of_restrict_eq e₁.symm
    constructor
    · have i0 : σ.Smooth (σ.prod interval) fun x => (x, 1) := (isSliceOf_prod σ interval 1).1
      have q := Smooth.compOn a1 P₁.isOpen (f1S.comp i0) fun x => by
        have k : f.slice 1 (x, 1) = ((f.slice 1 (x, 1)).1, 1) := Prod.ext rfl (at1 1 x)
        change f.slice 1 (x, 1) ∈ P₁
        rw [k]
        exact near1 _
      exact (smooth_fst α interval).comp q
    · have i0 : α.Smooth (α.prod interval) fun x => (x, 1) := (isSliceOf_prod α interval 1).1
      have q := Smooth.compOn a2 P₁.isOpen i0 near1
      exact (smooth_fst σ interval).comp (f1I.comp q)
  let k₁ : M ≃ₜ M :=
    { toFun := fun x => (f.slice 1 (x, 1)).1
      invFun := fun x => ((f.slice 1).symm (x, 1)).1
      left_inv := fun x => by
        have k : ((f.slice 1 (x, 1)).1, (1 : unitInterval)) = f.slice 1 (x, 1) :=
          Prod.ext rfl (at1 1 x).symm
        change ((f.slice 1).symm ((f.slice 1 (x, 1)).1, 1)).1 = x
        rw [k, (f.slice 1).symm_apply_apply]
      right_inv := fun x => by
        have k : (((f.slice 1).symm (x, 1)).1, (1 : unitInterval)) = (f.slice 1).symm (x, 1) :=
          Prod.ext rfl (at1' 1 x).symm
        change (f.slice 1 (((f.slice 1).symm (x, 1)).1, 1)).1 = x
        rw [k, (f.slice 1).apply_symm_apply]
      continuous_toFun := continuous_fst.comp ((f.slice 1).continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp ((f.slice 1).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  let amb : M × unitInterval → (M × ℝ) × unitInterval := fun z => ((z.1, (z.2 : ℝ)), 1)
  have ambc : Continuous amb :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const
  have amb1 : ∀ τ z, ((F τ) (amb z)).2 = 1 := fun τ z => at1 _ z.1
  have amb1' : ∀ τ z, ((F τ).symm (amb z)).2 = 1 := fun τ z => at1' _ z.1
  have rangeL : ∀ τ z, ((F τ) (amb z)).1.2 ∈ Icc (0 : ℝ) 1 := fun τ z =>
    ⟨(sign τ (amb z)).2.2.2.2 z.2.2.1, (sign τ (amb z)).2.1.2 z.2.2.2⟩
  have rangeL' : ∀ τ z, ((F τ).symm (amb z)).1.2 ∈ Icc (0 : ℝ) 1 := by
    intro τ z
    have k := sign τ ((F τ).symm (amb z))
    rw [(F τ).apply_symm_apply] at k
    exact ⟨k.2.2.2.1 z.2.2.1, k.2.1.1 z.2.2.2⟩
  let L : unitInterval → M × unitInterval → M × unitInterval := fun τ z =>
    (((F τ) (amb z)).1.1, ⟨((F τ) (amb z)).1.2, rangeL τ z⟩)
  let L' : unitInterval → M × unitInterval → M × unitInterval := fun τ z =>
    (((F τ).symm (amb z)).1.1, ⟨((F τ).symm (amb z)).1.2, rangeL' τ z⟩)
  have ambL : ∀ τ z, amb (L τ z) = (F τ) (amb z) := fun τ z =>
    Prod.ext rfl (amb1 τ z).symm
  have ambL' : ∀ τ z, amb (L' τ z) = (F τ).symm (amb z) := fun τ z =>
    Prod.ext rfl (amb1' τ z).symm
  have LL : ∀ τ z, L' τ (L τ z) = z := by
    intro τ z
    have k : (F τ).symm (amb (L τ z)) = amb z := by rw [ambL, (F τ).symm_apply_apply]
    exact Prod.ext (congrArg (fun p => p.1.1) k) (Subtype.ext (congrArg (fun p => p.1.2) k))
  have LL' : ∀ τ z, L τ (L' τ z) = z := by
    intro τ z
    have k : (F τ) (amb (L' τ z)) = amb z := by rw [ambL', (F τ).apply_symm_apply]
    exact Prod.ext (congrArg (fun p => p.1.1) k) (Subtype.ext (congrArg (fun p => p.1.2) k))
  have Lc : Continuous fun p : unitInterval × (M × unitInterval) => L p.1 p.2 := by
    have a : Continuous fun p : unitInterval × (M × unitInterval) => fwd p.1 (amb p.2) :=
      fwdc.comp (continuous_fst.prodMk (ambc.comp continuous_snd))
    exact (continuous_fst.comp (continuous_fst.comp a)).prodMk
      ((continuous_snd.comp (continuous_fst.comp a)).subtype_mk _)
  have Lc' : Continuous fun p : unitInterval × (M × unitInterval) => L' p.1 p.2 := by
    have a : Continuous fun p : unitInterval × (M × unitInterval) => bwd p.1 (amb p.2) :=
      bwdc.comp (continuous_fst.prodMk (ambc.comp continuous_snd))
    exact (continuous_fst.comp (continuous_fst.comp a)).prodMk
      ((continuous_snd.comp (continuous_fst.comp a)).subtype_mk _)
  have ext : ∀ (κ : unitInterval → (M × strip) ≃ₜ (M × strip)),
      (Continuous fun p : unitInterval × (M × strip) => κ p.1 p.2) →
      (∀ τ x, x ∈ C2 → κ τ x = x) →
      ∃ P : unitInterval → M × unitInterval → M × unitInterval,
        (Continuous fun p : unitInterval × (M × unitInterval) => P p.1 p.2) ∧
        (∀ τ (x : M × strip), P τ (inStrip x) = inStrip (κ τ x)) ∧
        ∀ τ z, z ∉ range (inStrip (M := M)) → P τ z = z := by
    intro κ κc κfix
    let P : unitInterval → M × unitInterval → M × unitInterval := fun τ z =>
      if h : 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 then inStrip (κ τ (z.1, ⟨z.2, h⟩)) else z
    have Pin : ∀ τ (x : M × strip), P τ (inStrip x) = inStrip (κ τ x) := fun τ x =>
      dite_eq_left x.2.2
    have Pout : ∀ τ z, z ∉ range (inStrip (M := M)) → P τ z = z := by
      intro τ z hz
      refine dite_eq_right fun h => hz ⟨(z.1, ⟨z.2, h⟩), rfl⟩
    refine ⟨P, ?_, Pin, Pout⟩
    set A : Set (M × unitInterval) := {z | (z.2 : ℝ) < c z.1 / 2 ∨ 1 - W z.1 / 16 < (z.2 : ℝ)}
      with hA
    have s2' : Continuous fun z : M × unitInterval => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have Ao : IsOpen A := (isOpen_lt s2' ((cc.comp continuous_fst).div_const 2)).union
      (isOpen_lt (continuous_const.sub ((Wc.comp continuous_fst).div_const 16)) s2')
    have PA : ∀ τ z, z ∈ A → P τ z = z := by
      intro τ z hz
      by_cases h : z ∈ range (inStrip (M := M))
      · obtain ⟨x, rfl⟩ := h
        rw [Pin, κfix τ x]
        rcases hz with hz | hz
        · exact Or.inl (Or.inr (le_of_lt hz))
        · exact Or.inr (le_of_lt hz)
      · exact Pout τ z h
    have out : ∀ z : M × unitInterval, z ∉ range (inStrip (M := M)) → z ∈ A := by
      intro z hz
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.2 from z.2.2.1) with h | h
      · exact Or.inl (by rw [← h]; exact half_pos (ct z.1).1)
      rcases eq_or_lt_of_le (show (z.2 : ℝ) ≤ 1 from z.2.2.2) with h' | h'
      · refine Or.inr ?_
        rw [h']
        linarith [W0 z.1]
      exact (hz ⟨(z.1, ⟨z.2, h, h'⟩), rfl⟩).elim
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ range (inStrip (M := M))
    · obtain ⟨x, hx⟩ := hp
      have e : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) (inStrip (M := M))) :=
        IsOpenEmbedding.id.prodMap vS
      have p' : p = Prod.map id inStrip (p.1, x) := Prod.ext rfl hx.symm
      rw [p', ← e.continuousAt_iff]
      have q : ((fun p : unitInterval × (M × unitInterval) => P p.1 p.2) ∘
          Prod.map id inStrip) = fun p => inStrip (κ p.1 p.2) :=
        funext fun p => Pin p.1 p.2
      rw [q]
      exact (vS.continuous.comp κc).continuousAt
    · have m : ∀ᶠ q : unitInterval × (M × unitInterval) in 𝓝 p, q.2 ∈ A :=
        continuous_snd.continuousAt.preimage_mem_nhds (Ao.mem_nhds (out _ hp))
      exact continuous_snd.continuousAt.congr (m.mono fun q hq => (PA q.1 q.2 hq).symm)
  obtain ⟨P, Pc, Pin, Pout⟩ := ext k' kc kfix
  obtain ⟨P', Pc', Pin', Pout'⟩ := ext (fun τ => (k' τ).symm) kc' kfix'
  have PP : ∀ τ z, P' τ (P τ z) = z := by
    intro τ z
    by_cases h : z ∈ range (inStrip (M := M))
    · obtain ⟨x, rfl⟩ := h
      rw [Pin, Pin', (k' τ).symm_apply_apply]
    · rw [Pout τ z h, Pout' τ z h]
  have PP' : ∀ τ z, P τ (P' τ z) = z := by
    intro τ z
    by_cases h : z ∈ range (inStrip (M := M))
    · obtain ⟨x, rfl⟩ := h
      rw [Pin', Pin, (k' τ).apply_symm_apply]
    · rw [Pout' τ z h, Pout τ z h]
  set h := Collaring.isotopyOfInverse (fun τ z => L τ (P τ z)) (fun τ z => P' τ (L' τ z))
    (fun τ z => by simp only [LL, PP]) (fun τ z => by simp only [PP', LL'])
    (Lc.comp (continuous_fst.prodMk Pc)) (Pc'.comp (continuous_fst.prodMk Lc')) with hh
  have hap : ∀ τ z, h.slice τ z = L τ (P τ z) := fun _ _ => rfl
  have Lfix : ∀ τ z, (F τ) (amb z) = amb z → L τ z = z := fun τ z k =>
    Prod.ext (congrArg (fun p => p.1.1) k) (Subtype.ext (congrArg (fun p => p.1.2) k))
  have Lfar : ∀ τ z, (z.2 : ℝ) < 1 / 2 → L τ z = z := by
    intro τ z hz
    refine Lfix τ z (Ffar τ _ ?_)
    change 3 / 4 ≤ (1 - (z.2 : ℝ)) / W z.1
    rw [le_div_iff₀ (W0 _)]
    have := W1 z.1
    linarith
  have Lend : ∀ (τ : unitInterval) (z : M × unitInterval), 1 - W z.1 / 8 < (z.2 : ℝ) →
      L τ z = ((f.slice τ (z.1, 1)).1, z.2) := by
    intro τ z hz
    have b := abs_sub_lt_iff.1 (show |W (f.slice τ (z.1, 1)).1 - W z.1| < W z.1 / 8 by
      have d : dist (f.slice τ (z.1, 1)).1 z.1 < ε₁ z.1 := fsmall τ (z.1, 1)
      have m : (z.1, (f.slice τ (z.1, 1)).1) ∈ Z0 := by
        refine mem_of_dist_lt_gauge (x := (z.1, z.1)) ?_
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
        exact d.trans_le (min_le_right _ _)
      exact m)
    have w0 := W0 z.1
    have k := Fnear τ (amb z) (by
      change 1 - (z.2 : ℝ) ≤ W (f.slice τ (z.1, 1)).1 / 4
      linarith [b.2])
    exact Prod.ext (congrArg (fun p => p.1.1) k) (Subtype.ext (congrArg (fun p => p.1.2) k))
  have Pfix : ∀ (τ : unitInterval) (z : M × unitInterval),
      (z.1 ∈ O₁ ∨ (z.2 : ℝ) < c z.1 / 2 ∨ 1 - W z.1 / 16 < (z.2 : ℝ)) → P τ z = z := by
    intro τ z hz
    by_cases hr : z ∈ range (inStrip (M := M))
    · obtain ⟨x, rfl⟩ := hr
      rw [Pin, kfix τ x]
      rcases hz with hz | hz | hz
      · exact Or.inl (Or.inl (subset_closure hz))
      · exact Or.inl (Or.inr (le_of_lt hz))
      · exact Or.inr (le_of_lt hz)
    · exact Pout τ z hr
  have P0 : ∀ z, P 0 z = z := by
    intro z
    by_cases hr : z ∈ range (inStrip (M := M))
    · obtain ⟨x, rfl⟩ := hr
      rw [Pin, k0]
    · exact Pout 0 z hr
  have L0 : ∀ z, L 0 z = z := fun z => Lfix 0 z (Fzero _)
  have h_0 : h.slice 0 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun z => ?_
    rw [hap, P0, L0]
    rfl
  have top : ∀ (τ : unitInterval) (x : M), h.slice τ (x, 1) = ((f.slice τ (x, 1)).1, 1) := by
    intro τ x
    have p : P τ (x, 1) = (x, 1) := Pfix τ _ (Or.inr (Or.inr (by
      change 1 - W x / 16 < (1 : ℝ)
      linarith [W0 x])))
    rw [hap, p]
    exact Lend τ (x, 1) (by
      change 1 - W x / 8 < (1 : ℝ)
      linarith [W0 x])
  have imb : (Γ.total.comap (h.slice 1) (h.slice 1).isOpenEmbedding).restrict ⊤
      = (σ.prod interval).restrict ⊤ := by
    refine restrict_eq_of_forall fun z _ => ?_
    have s2' : Continuous fun z : M × unitInterval => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    by_cases hm' : z ∈ range (inStrip (M := M))
    · refine ⟨⟨range inStrip, vS.isOpen_range⟩, hm', ?_⟩
      have k : (Γ.total.comap (h.slice 1) (h.slice 1).isOpenEmbedding).comap inStrip vS
          = (σ.prod interval).comap inStrip vS := by
        rw [comap_comp]
        have e' : (h.slice 1 ∘ inStrip) = inStrip ∘ H1 := funext fun x => by
          change L 1 (P 1 (inStrip x)) = inStrip (K (k' 1 x))
          rw [Pin]
          have a : (F 1) (amb (inStrip (k' 1 x))) = amb (inStrip (K (k' 1 x))) := by
            refine Prod.ext rfl ?_
            exact amb1 1 _
          exact Prod.ext (congrArg (fun p => p.1.1) a) (Subtype.ext (congrArg (fun p => p.1.2) a))
        simp only [e']
        rw [← comap_comp Γ.total H1.isOpenEmbedding vS]
        exact HJ
      exact restrict_eq_of_comap_eq vS k Subset.rfl
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.2 from z.2.2.1) with hz | hz
    · set A : Opens (M × unitInterval) := ⟨{v | (v.2 : ℝ) < c v.1 / 2},
        isOpen_lt s2' ((cc.comp continuous_fst).div_const 2)⟩ with hA
      refine ⟨A, by
        change (z.2 : ℝ) < c z.1 / 2
        rw [← hz]
        exact half_pos (ct z.1).1, ?_⟩
      have v : IsOpenEmbedding (Subtype.val : A → M × unitInterval) :=
        A.isOpen.isOpenEmbedding_subtypeVal
      have fix : h.slice 1 ∘ (Subtype.val : A → M × unitInterval) = Subtype.val := by
        funext y
        have y2 : (y.1.2 : ℝ) < c y.1.1 / 2 := y.2
        change L 1 (P 1 y.1) = y.1
        rw [Pfix 1 _ (Or.inr (Or.inl y2)), Lfar]
        have := (ct y.1.1).2.1
        linarith
      change (Γ.total.comap (h.slice 1) (h.slice 1).isOpenEmbedding).comap Subtype.val v
        = (σ.prod interval).comap Subtype.val v
      rw [comap_comp]
      simp only [fix]
      refine comap_eq_of_eq_restrict e₀ v fun y => ?_
      have y2 : (y.1.2 : ℝ) < c y.1.1 / 2 := y.2
      exact (ct y.1.1).2.2 _ (by linarith [(ct y.1.1).1])
    have z1 : (z.2 : ℝ) = 1 := by
      refine le_antisymm z.2.2.2 (not_lt.1 fun k => hm' ⟨(z.1, ⟨z.2, hz, k⟩), rfl⟩)
    set A : Opens (M × unitInterval) := ⟨{v | 1 - W v.1 / 16 < (v.2 : ℝ)},
      isOpen_lt (continuous_const.sub ((Wc.comp continuous_fst).div_const 16)) s2'⟩ with hA
    refine ⟨A, by
      change 1 - W z.1 / 16 < (z.2 : ℝ)
      rw [z1]
      linarith [W0 z.1], ?_⟩
    have val : ∀ y ∈ A, h.slice 1 y = (k₁ y.1, y.2) := by
      intro y hy
      have y2 : 1 - W y.1 / 16 < (y.2 : ℝ) := hy
      rw [hap, Pfix 1 _ (Or.inr (Or.inr y2)), Lend 1 y (by linarith [W0 y.1])]
      rfl
    have data : ∀ y ∈ A, (k₁ y.1, y.2) ∈ P₁ := by
      intro y hy
      have y2 : 1 - W y.1 / 16 < (y.2 : ℝ) := hy
      have d : dist (k₁ y.1) y.1 < ε₁ y.1 := fsmall 1 (y.1, 1)
      have m : (y.1, k₁ y.1) ∈ Z0 := by
        refine mem_of_dist_lt_gauge (x := (y.1, y.1)) ?_
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
        exact d.trans_le (min_le_right _ _)
      have b := abs_sub_lt_iff.1 (show |W (k₁ y.1) - W y.1| < W y.1 / 8 from m)
      have h16 : W (k₁ y.1) = δ (k₁ y.1) / 16 := rfl
      refine (δt (k₁ y.1)).2.2.2 _ ?_
      have := W0 y.1
      linarith [b.2]
    have kI : (σ.prod interval).Smooth (α.prod interval) fun y => (k₁ y.1, y.2) :=
      (ks.1.comp (smooth_fst σ interval)).prodMk (smooth_snd σ interval)
    have kI' : (α.prod interval).Smooth (σ.prod interval) fun y => (k₁.symm y.1, y.2) :=
      (ks.2.comp (smooth_fst α interval)).prodMk (smooth_snd α interval)
    refine restrict_comap_homeomorph (h.slice 1) ?_ ?_
    · have a : (α.prod interval).SmoothOn Γ.total id P₁ := smoothOn_id_of_restrict_eq e₁.symm
      have b := SmoothOn.trans (Smooth.smoothOn kI A) a data
      exact b.of_eqOn val
    · have a : Γ.total.SmoothOn (α.prod interval) id P₁ := smoothOn_id_of_restrict_eq e₁
      have img : h.slice 1 '' A ⊆ P₁ := by
        rintro _ ⟨y, hy, rfl⟩
        rw [val y hy]
        exact data y hy
      have b := SmoothOn.trans (a.restrictSet img) (Smooth.smoothOn kI' univ) (mapsTo_univ _ _)
      refine b.of_eqOn fun w hw => ?_
      obtain ⟨y, hy, rfl⟩ := hw
      rw [(h.slice 1).symm_apply_apply]
      change y = (k₁.symm (h.slice 1 y).1, (h.slice 1 y).2)
      rw [val y hy, k₁.symm_apply_apply]
  refine ⟨h, h_0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(h.slice 1).isOpenEmbedding, ?_⟩
    refine eq_of_restrict_cover (ι := Unit) (fun _ => ⊤) (fun _ => ⟨(), trivial⟩) fun _ => imb
  · set V : Set (M × unitInterval) := {z | (z.2 : ℝ) < c z.1 / 2} ∪ Prod.fst ⁻¹' O₁ with hV
    have Vo : IsOpen V := (isOpen_lt (continuous_subtype_val.comp continuous_snd)
      ((cc.comp continuous_fst).div_const 2)).union (O₁o.preimage continuous_fst)
    have fix : ∀ (τ : unitInterval), ∀ z ∈ V, h.slice τ z = z := by
      intro τ z hz
      rcases hz with hz | hz
      · have hz' : (z.2 : ℝ) < c z.1 / 2 := hz
        rw [hap, Pfix τ z (Or.inr (Or.inl hz')), Lfar]
        have := (ct z.1).2.1
        linarith
      · rw [hap, Pfix τ z (Or.inl hz)]
        refine Lfix τ z (Ffix τ _ fun a => fZ a _ ?_)
        exact NZ ⟨(c₁ (subset_closure hz)).1, mem_univ _⟩
    refine ⟨V, Vo, ?_, fun τ z hz => ?_⟩
    · rintro z (hz | hz)
      · refine Or.inl ?_
        have z0 : z.2 = 0 := hz.2
        change (z.2 : ℝ) < c z.1 / 2
        rw [z0]
        exact half_pos (ct z.1).1
      · exact Or.inr (CO₁ hz.1)
    · rw [fix τ z hz, fix 0 z hz]
  · intro τ z hz
    have z1 : z.2 = 1 := hz.2
    have e' : z = (z.1, 1) := Prod.ext rfl z1
    rw [e', top]
    exact ⟨mem_univ _, rfl⟩
  · rintro τ ⟨y, t⟩ ⟨-, ht⟩
    have t1 : t = 1 := ht
    subst t1
    refine ⟨(((f.slice τ).symm (y, 1)).1, 1), ⟨mem_univ _, rfl⟩, ?_⟩
    rw [top]
    have k : (((f.slice τ).symm (y, 1)).1, (1 : unitInterval)) = (f.slice τ).symm (y, 1) :=
      Prod.ext rfl (at1' τ y).symm
    rw [k, (f.slice τ).apply_symm_apply]
  · intro τ z hz
    have c2 : (z.2 : ℝ) < c z.1 / 2 := by
      have := (cb z.1).1
      linarith
    rw [hap, Pfix τ z (Or.inr (Or.inl c2)), Lfar]
    have := (ct z.1).2.1
    linarith
  · intro τ z
    have step1 : dist (P τ z) z < e z.1 := by
      by_cases hr : z ∈ range (inStrip (M := M))
      · obtain ⟨x, rfl⟩ := hr
        rw [Pin]
        exact gsmall τ (x, 1)
      · rw [Pout τ z hr, dist_self]
        exact epos _
    set z' := P τ z with hz'
    have step2 : dist (L τ z') z' ≤ e z'.1 := by
      rcases le_or_gt (3 / 4) ((1 - (z'.2 : ℝ)) / W z'.1) with k | k
      · rw [Lfix τ z' (Ffar τ (amb z') k), dist_self]
        exact (epos _).le
      set v := q τ (amb z') with hv
      set y := (f.slice (τ * damp v) (z'.1, 1)).1 with hy
      have b := Rb τ z'.1 1
      have wx := W0 z'.1
      have sq : slide (R τ z'.1 1) v = (1 - (z'.2 : ℝ)) / W z'.1 := slide_unslide b.1 b.2 _
      have v34 : v < 3 / 4 := by
        by_contra c'
        rw [slide_of_ge (not_lt.1 c')] at sq
        exact absurd (sq ▸ not_lt.1 c') (not_le.2 k)
      have s1' : (L τ z').2.1 = 1 - W y * v := rfl
      have dy : dist y z'.1 < ε₁ z'.1 := fsmall _ (z'.1, 1)
      have m : (z'.1, y) ∈ Z0 := by
        refine mem_of_dist_lt_gauge (x := (z'.1, z'.1)) ?_
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
        exact dy.trans_le (min_le_right _ _)
      have bw := abs_sub_lt_iff.1 (show |W y - W z'.1| < W z'.1 / 8 from m)
      have s' : (z'.2 : ℝ) = 1 - W z'.1 * slide (R τ z'.1 1) v := by
        rw [sq, mul_div_cancel₀ _ wx.ne', sub_sub_cancel]
      have v0 : 0 ≤ v := by
        by_contra c'
        have c'' : v < 0 := not_le.1 c'
        rw [slide_of_le (by linarith)] at sq
        have a := mul_neg_of_neg_of_pos c'' (show 0 < R τ z'.1 1 by linarith [b.1])
        have d : 0 ≤ (1 - (z'.2 : ℝ)) / W z'.1 := div_nonneg (sub_nonneg.2 z'.2.2.2) wx.le
        linarith
      have sl0 : 0 ≤ slide (R τ z'.1 1) v := by
        rw [sq]
        exact div_nonneg (sub_nonneg.2 z'.2.2.2) wx.le
      have sl1 : slide (R τ z'.1 1) v ≤ 3 / 4 := by
        rw [sq]
        exact k.le
      have small : W z'.1 ≤ e z'.1 / 16 := We _
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · exact (dy.trans_le (min_le_left _ _)).le
      · rw [Subtype.dist_eq, Real.dist_eq, s1', s']
        have a1 : 0 ≤ W y * v := mul_nonneg (W0 _).le v0
        have a2 : W y * v ≤ W y * (3 / 4) := mul_le_mul_of_nonneg_left v34.le (W0 _).le
        have a3 : 0 ≤ W z'.1 * slide (R τ z'.1 1) v := mul_nonneg wx.le sl0
        have a4 : W z'.1 * slide (R τ z'.1 1) v ≤ W z'.1 * (3 / 4) :=
          mul_le_mul_of_nonneg_left sl1 wx.le
        rw [abs_le]
        constructor <;> linarith [bw.1, epos z'.1]
    have lip : e z'.1 ≤ e z.1 + dist z'.1 z.1 := by
      have := elip.dist_le_mul z'.1 z.1
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
      linarith [(abs_le.1 this).2]
    have d1 : dist z'.1 z.1 ≤ dist z' z := le_max_left _ _
    have tri := dist_triangle (L τ z') z' z
    rw [hap]
    change dist (L τ z') z < ε z.1
    linarith [eε z.1, epos z.1]

end Novikov
