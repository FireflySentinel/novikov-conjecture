module

public import Novikov.SmoothCobordism.Whitney.Statements
public import Novikov.SmoothCobordism.Slide.Sphere
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.FiberBundle.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module Metric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney

def _root_.Novikov.SmoothCobordism.Whitney.ManifoldOrientation.smul {EM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace M] [ChartedSpace EM M]
    (ε : ℤˣ) (o : ManifoldOrientation EM M) : ManifoldOrientation EM M where
  sign y := ε * o.sign y
  compatible y := (o.compatible y).mono fun z hz => by
    rw [Units.val_mul, Units.val_mul, hz, mul_assoc]

def unitSign (r : ℝ) : ℤˣ := if 0 < r then 1 else -1

theorem coe_unitSign {r : ℝ} (hr : r ≠ 0) : ((unitSign r : ℤˣ) : ℤ) = (SignType.sign r : ℤ) := by
  rcases lt_or_gt_of_ne hr with h | h
  · rw [unitSign, ite_eq_right (not_lt.mpr h.le), sign_neg h]
    rfl
  · rw [unitSign, ite_eq_left h, sign_pos h]
    rfl

theorem unitSign_mul {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    unitSign (r * t) = unitSign r * unitSign t := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_unitSign (mul_ne_zero hr ht), coe_unitSign hr, coe_unitSign ht, sign_mul,
    SignType.coe_mul]

theorem unitSign_eventually_eq {X : Type*} [TopologicalSpace X] {δ : X → ℝ} {x : X}
    (h : ContinuousAt δ x) (hx : δ x ≠ 0) : ∀ᶠ y in 𝓝 x, unitSign (δ y) = unitSign (δ x) := by
  rcases lt_or_gt_of_ne hx with h0 | h0
  · filter_upwards [h.eventually (gt_mem_nhds h0)] with y hy
    rw [unitSign, unitSign, ite_eq_right (not_lt.mpr hy.le), ite_eq_right (not_lt.mpr h0.le)]
  · filter_upwards [h.eventually (lt_mem_nhds h0)] with y hy
    rw [unitSign, unitSign, ite_eq_left hy, ite_eq_left h0]

section Transition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def chartDet (x y : M) : ℝ :=
  LinearMap.det ((show E →L[ℝ] E from mfderiv I I (chartAt H x) y) : E →ₗ[ℝ] E)

def transitionDet (x z y : M) : ℝ :=
  LinearMap.det ((fderiv ℝ (extChartAt I x ∘ (extChartAt I z).symm) (extChartAt I z y)) :
    E →ₗ[ℝ] E)

theorem mdifferentiableAt_chartAt_of_mem {x y : M} (hy : y ∈ (chartAt H x).source) :
    MDifferentiableAt I I (chartAt H x) y :=
  ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞)
    x)).contMDiffAt ((chartAt H x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)

theorem eventually_mem_interior_target {z y : M} (hy : y ∈ (chartAt H z).source)
    (hint : I.IsInteriorPoint y) :
    (extChartAt I z).target ∈ 𝓝 (extChartAt I z y) := by
  have h : I.IsInteriorPoint y ↔ extChartAt I z y ∈ interior (extChartAt I z).target :=
    I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H z) hy
  exact mem_interior_iff_mem_nhds.mp (h.mp hint)

theorem contDiffAt_transition {x z y : M} (hx : y ∈ (chartAt H x).source)
    (hz : y ∈ (chartAt H z).source) (hint : I.IsInteriorPoint y) :
    ContDiffAt ℝ ∞ (extChartAt I x ∘ (extChartAt I z).symm) (extChartAt I z y) := by
  have htarget := eventually_mem_interior_target I hz hint
  have hsymm : (extChartAt I z).symm (extChartAt I z y) = y :=
    (extChartAt I z).left_inv (by rwa [extChartAt_source])
  have h₁ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I z).symm (extChartAt I z y) :=
    (contMDiffOn_extChartAt_symm z).contMDiffAt htarget
  have h₂ : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x) ((extChartAt I z).symm (extChartAt I z y)) :=
    by rw [hsymm]; exact contMDiffAt_extChartAt' hx
  exact contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)

theorem continuousAt_transitionDet [FiniteDimensional ℝ E] {x z y : M} (hx : y ∈ (chartAt H x).source)
    (hz : y ∈ (chartAt H z).source) (hint : I.IsInteriorPoint y) :
    ContinuousAt (transitionDet I x z) y := by
  have h₁ : ContinuousAt (fderiv ℝ (extChartAt I x ∘ (extChartAt I z).symm)) (extChartAt I z y) :=
    ((contDiffAt_transition I hx hz hint).fderiv_right (m := 0) (by simp)).continuousAt
  have h₂ : ContinuousAt (extChartAt I z) y :=
    continuousAt_extChartAt' (by rwa [extChartAt_source])
  exact ContinuousLinearMap.continuous_det.continuousAt.comp (h₁.comp h₂)

theorem chartDet_eq {x z y : M} (hx : y ∈ (chartAt H x).source)
    (hz : y ∈ (chartAt H z).source) (hint : I.IsInteriorPoint y) :
    chartDet I x y = transitionDet I x z y * chartDet I z y := by
  have hev : extChartAt I x =ᶠ[𝓝 y]
      (extChartAt I x ∘ (extChartAt I z).symm) ∘ extChartAt I z := by
    have h : ∀ᶠ w in 𝓝 y, w ∈ (chartAt H z).source := (chartAt H z).open_source.mem_nhds hz
    filter_upwards [h] with w hw
    change extChartAt I x w = extChartAt I x ((extChartAt I z).symm (extChartAt I z w))
    rw [(extChartAt I z).left_inv (by rwa [extChartAt_source])]
  have hchart : ∀ u : M, y ∈ (chartAt H u).source →
      mfderiv I I (chartAt H u) y = mfderiv I 𝓘(ℝ, E) (extChartAt I u) y := by
    intro u hu
    have h₁ := (mdifferentiableAt_chartAt_of_mem I hu).hasMFDerivAt
    have h₂ := (I.hasMFDerivAt (x := chartAt H u y)).comp y h₁
    exact h₂.mfderiv.symm
  have hT : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt I x ∘ (extChartAt I z).symm)
      (extChartAt I z y) :=
    ((contDiffAt_transition I hx hz hint).differentiableAt (by simp)).mdifferentiableAt
  have hz' : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I z) y := mdifferentiableAt_extChartAt hz
  have h := (hT.hasMFDerivAt.comp y hz'.hasMFDerivAt).congr_of_eventuallyEq hev
  have key : (show E →L[ℝ] E from mfderiv I I (chartAt H x) y) =
      (fderiv ℝ (extChartAt I x ∘ (extChartAt I z).symm) (extChartAt I z y)).comp
        (show E →L[ℝ] E from mfderiv I I (chartAt H z) y) := by
    rw [hchart x hx, hchart z hz]
    refine h.mfderiv.trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  refine (congrArg (fun L : E →L[ℝ] E => LinearMap.det (L : E →ₗ[ℝ] E)) key).trans ?_
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  rfl

theorem chartDet_self (x : M) (hint : I.IsInteriorPoint x) : chartDet I x x = 1 := by
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have h : (show E →L[ℝ] E from mfderiv I I (chartAt H x) x) = ContinuousLinearMap.id ℝ E := by
    have h₁ := (mdifferentiableAt_chartAt_of_mem I hx).mfderiv
    rw [h₁]
    have htarget := eventually_mem_interior_target I hx hint
    have hev : writtenInExtChartAt I I x (chartAt H x) =ᶠ[𝓝 (extChartAt I x x)] id := by
      filter_upwards [htarget] with w hw
      exact (extChartAt I x).right_inv hw
    change fderivWithin ℝ (writtenInExtChartAt I I x (chartAt H x)) (range I) (extChartAt I x x) = _
    have hr : range I ∈ 𝓝 (extChartAt I x x) :=
      mem_of_superset htarget (extChartAt_target_subset_range x)
    rw [fderivWithin_of_mem_nhds hr, hev.fderiv_eq, fderiv_id]
  exact (congrArg (fun L : E →L[ℝ] E => LinearMap.det (L : E →ₗ[ℝ] E)) h).trans LinearMap.det_id

theorem chartDet_ne_zero {x y : M} (hx : y ∈ (chartAt H x).source) (hint : I.IsInteriorPoint y) :
    chartDet I x y ≠ 0 := by
  intro h
  have h₁ := chartDet_eq I (mem_chart_source H y) hx hint
  rw [chartDet_self I y hint, h, mul_zero] at h₁
  exact one_ne_zero h₁

theorem transitionDet_ne_zero {x z y : M} (hx : y ∈ (chartAt H x).source)
    (hz : y ∈ (chartAt H z).source) (hint : I.IsInteriorPoint y) :
    transitionDet I x z y ≠ 0 := fun h =>
  chartDet_ne_zero I hx hint (by rw [chartDet_eq I hx hz hint, h, zero_mul])

end Transition

theorem exists_sign_of_cocycle {N : Type*} [TopologicalSpace N] [SimplyConnectedSpace N]
    [LocallyPathConnectedSpace N] (U : N → Set N) (hU : ∀ x, IsOpen (U x)) (hmem : ∀ x, x ∈ U x)
    (g : N → N → ℤˣ)
    (hg : ∀ x z, ∀ y ∈ U x ∩ U z, ∀ᶠ w in 𝓝 y, g x w * g z w = g x y * g z y)
    (hself : ∀ x, g x x = 1) :
    ∃ sign : N → ℤˣ, ∀ x, ∀ᶠ y in 𝓝 x, sign y = sign x * g x y := by
  have hsq : ∀ a : ℤˣ, a * a = 1 := Int.units_mul_self
  let Z : FiberBundleCore N N ℤˣ :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := id
      mem_baseSet_at := hmem
      coordChange := fun x z y v => v * (g x y * g z y)
      coordChange_self := fun x y _ v => by rw [hsq, mul_one]
      continuousOn_coordChange := fun x z => by
        rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
        rintro ⟨⟨y, v⟩, hy, -⟩
        have h₁ : ∀ᶠ p : ((U x ∩ U z) ×ˢ (univ : Set ℤˣ) : Set (N × ℤˣ)) in 𝓝 ⟨(y, v), hy, trivial⟩,
            p.1.2 * (g x p.1.1 * g z p.1.1) = v * (g x y * g z y) := by
          have h₂ : ∀ᶠ p : N × ℤˣ in 𝓝 (y, v),
              p.2 * (g x p.1 * g z p.1) = v * (g x y * g z y) := by
            rw [nhds_prod_eq, nhds_discrete ℤˣ, Filter.prod_pure, eventually_map]
            filter_upwards [hg x z y hy] with w hw
            rw [hw]
          exact (continuous_subtype_val.tendsto (⟨(y, v), hy, trivial⟩ :
            ((U x ∩ U z) ×ˢ (univ : Set ℤˣ) : Set (N × ℤˣ)))).eventually h₂
        exact ContinuousAt.congr (continuousAt_const (y := v * (g x y * g z y)))
          (h₁.mono fun p hp => hp.symm)
      coordChange_comp := fun x z w y _ v => by
        rw [mul_assoc v, mul_assoc (g x y), ← mul_assoc (g z y), hsq, one_mul] }
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := ℤˣ) (E := Z.Fiber)
  obtain ⟨x₀⟩ : Nonempty N := PathConnectedSpace.nonempty
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id N) x₀
    (⟨x₀, (1 : ℤˣ)⟩ : Z.TotalSpace) rfl
  let σ : N → N → ℤˣ := fun x y => (Z.localTriv x (s y)).2
  have hproj : ∀ y, (s y).1 = y := fun y => congrFun hs y
  let τ : N → ℤˣ := fun y => (s y).2
  have hσ : ∀ x y, σ x y = τ y * g x y := by
    intro x y
    change τ y * (g (s y).1 (s y).1 * g x (s y).1) = _
    refine (congrArg (fun w => τ y * (g w w * g x w)) (hproj y)).trans ?_
    rw [hself, one_mul]
  have hσc : ∀ x, ∀ᶠ y in 𝓝 x, σ x y = σ x x := by
    intro x
    have h₁ : s x ∈ (Z.localTriv x).source := by
      rw [Z.mem_localTriv_source]
      change (s x).1 ∈ U x
      rw [hproj]
      exact hmem x
    have h₂ : ContinuousAt (fun y => σ x y) x :=
      continuous_snd.continuousAt.comp
        (((Z.localTriv x).continuousAt h₁).comp s.continuous.continuousAt)
    exact h₂.eventually ((isOpen_discrete {σ x x}).mem_nhds rfl)
  refine ⟨τ, fun x => ?_⟩
  filter_upwards [hσc x] with y hy
  rw [hσ, hσ, hself x, mul_one] at hy
  rw [← hy, mul_assoc, hsq, mul_one]

theorem nonempty_normalOrientation_sphere {n s : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace n) M] [IsManifold (manifoldModel n) ∞ M]
    {j : HandleSphere (s + 4) → M}
    (hj : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel n) ∞ j)
    (hint : range j ⊆ (manifoldModel n).interior M) :
    Nonempty (NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel n) j) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (s + 4))) = s + 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (HandleSphere (s + 4)) :=
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (s + 4))) 1) :=
      Whitney.pathConnectedSpace_handleSphere (s + 2)
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have : LocallyPathConnectedSpace (HandleSphere (s + 4)) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (s + 3))) (HandleSphere (s + 4))
  let EN := EuclideanSpace ℝ (Fin (s + 3))
  have hjc : Continuous j := hj.isEmbedding.continuous
  have hji : ∀ y, (manifoldModel n).IsInteriorPoint (j y) := fun y => hint (mem_range_self y)
  have hNi : ∀ y : HandleSphere (s + 4), (modelWithCornersSelf ℝ EN).IsInteriorPoint y :=
    fun y => BoundarylessManifold.isInteriorPoint
  let U : HandleSphere (s + 4) → Set (HandleSphere (s + 4)) := fun x =>
    (chartAt EN x).source ∩ j ⁻¹' (chartAt (ManifoldHalfSpace n) (j x)).source
  have hU : ∀ x, IsOpen (U x) := fun x =>
    (chartAt EN x).open_source.inter ((chartAt (ManifoldHalfSpace n) (j x)).open_source.preimage hjc)
  have hmem : ∀ x, x ∈ U x := fun x => ⟨mem_chart_source EN x, mem_chart_source _ (j x)⟩
  let g : HandleSphere (s + 4) → HandleSphere (s + 4) → ℤˣ := fun x y =>
    unitSign (chartDet (manifoldModel n) (j x) (j y)) *
      unitSign (chartDet 𝓘(ℝ, EN) x y)
  have hsq : ∀ a : ℤˣ, a * a = 1 := Int.units_mul_self
  have hratio : ∀ x z w, w ∈ U x → w ∈ U z → g x w * g z w =
      unitSign (transitionDet (manifoldModel n) (j x) (j z) (j w)) *
        unitSign (transitionDet 𝓘(ℝ, EN) x z w) := by
    intro x z w hx hz
    have h₁ := chartDet_eq (manifoldModel n) hx.2 hz.2 (hji w)
    have h₂ := chartDet_eq 𝓘(ℝ, EN) hx.1 hz.1 (hNi w)
    simp only [g]
    rw [h₁, h₂, unitSign_mul (transitionDet_ne_zero _ hx.2 hz.2 (hji w))
      (chartDet_ne_zero _ hz.2 (hji w)), unitSign_mul (transitionDet_ne_zero _ hx.1 hz.1 (hNi w))
      (chartDet_ne_zero _ hz.1 (hNi w))]
    have key : ∀ a b c d : ℤˣ, a * b * (c * d) * (b * d) = a * c := by decide
    exact key _ _ _ _
  have hg : ∀ x z, ∀ y ∈ U x ∩ U z, ∀ᶠ w in 𝓝 y, g x w * g z w = g x y * g z y := by
    intro x z y hy
    have h₁ := unitSign_eventually_eq ((continuousAt_transitionDet (manifoldModel n) hy.1.2 hy.2.2
      (hji y)).comp hjc.continuousAt)
      (transitionDet_ne_zero _ hy.1.2 hy.2.2 (hji y))
    have h₂ := unitSign_eventually_eq (continuousAt_transitionDet 𝓘(ℝ, EN) hy.1.1 hy.2.1 (hNi y))
      (transitionDet_ne_zero _ hy.1.1 hy.2.1 (hNi y))
    have h₃ : ∀ᶠ w in 𝓝 y, w ∈ U x ∩ U z := ((hU x).inter (hU z)).mem_nhds hy
    filter_upwards [h₁, h₂, h₃] with w hw₁ hw₂ hw₃
    rw [hratio x z w hw₃.1 hw₃.2, hratio x z y hy.1 hy.2]
    exact congrArg₂ (· * ·) hw₁ hw₂
  have hself : ∀ x, g x x = 1 := fun x => by
    have h1 : unitSign 1 = 1 := by simp [unitSign]
    simp only [g]
    rw [chartDet_self _ _ (hji x), chartDet_self _ _ (hNi x), h1, mul_one]
  obtain ⟨sign, hsign⟩ := exists_sign_of_cocycle U hU hmem g hg hself
  refine ⟨⟨sign, fun x => ?_⟩⟩
  have h₃ : ∀ᶠ y in 𝓝 x, y ∈ U x := (hU x).mem_nhds (hmem x)
  filter_upwards [hsign x, h₃] with y hy hyU
  change ((sign y : ℤˣ) : ℤ) = ((sign x : ℤˣ) : ℤ) *
    (SignType.sign (chartDet (manifoldModel n) (j x) (j y)) : ℤ) *
    (SignType.sign (chartDet 𝓘(ℝ, EN) x y) : ℤ)
  rw [hy, ← coe_unitSign (chartDet_ne_zero _ hyU.2 (hji y)),
    ← coe_unitSign (chartDet_ne_zero _ hyU.1 (hNi y)), mul_assoc, ← Units.val_mul,
    ← Units.val_mul]

end Novikov.SmoothCobordism.Slide
