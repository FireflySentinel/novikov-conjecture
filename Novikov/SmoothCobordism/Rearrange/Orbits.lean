module

public import Novikov.SmoothCobordism.Rearrange.Flow
public import Novikov.SmoothCobordism.Slide.MorseReverse
import Novikov.SmoothCobordism.Extension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Algebra.LieGroup

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Rearrange

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

def speed (s : ℝ) : ℝ := s * (1 - s)

theorem speed_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < speed s :=
  mul_pos hs.1 (sub_pos.mpr hs.2)

theorem speed_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ speed s :=
  mul_nonneg hs.1 (sub_nonneg.mpr hs.2)

theorem speed_le_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : speed s ≤ 1 :=
  (mul_le_of_le_one_right hs.1 (by linarith [hs.1])).trans hs.2

theorem continuous_speed : Continuous speed :=
  continuous_id.mul (continuous_const.sub continuous_id)

theorem contDiff_speed : ContDiff ℝ ∞ speed :=
  contDiff_id.mul (contDiff_const.sub contDiff_id)

def rate (ξ : f.GradientLikeField) (x : c.total) : ℝ :=
  show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (ξ.toFun x)

variable (ξ : f.GradientLikeField)

theorem rate_pos {x : c.total} (hx : x ∉ f.criticalPoints) : 0 < rate ξ x :=
  ξ.pos x hx

theorem rate_eq_zero {x : c.total} (hx : x ∈ f.criticalPoints) : rate ξ x = 0 := by
  change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (ξ.toFun x)) = 0
  rw [ξ.field_eq_zero_of_mem_criticalPoints hx]
  exact map_zero _

theorem rate_nonneg (x : c.total) : 0 ≤ rate ξ x := by
  by_cases hx : x ∈ f.criticalPoints
  · rw [rate_eq_zero ξ hx]
  · exact (rate_pos ξ hx).le

theorem contMDiff_rate : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (rate ξ) := by
  have h₁ := (f.contMDiff.contMDiff_tangentMap (m := ∞) (by exact_mod_cast le_rfl)).comp
    ξ.contMDiff
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp h₁

theorem mem_Ioo_of_mem_criticalPoints {p : c.total} (hp : p ∈ f.criticalPoints) :
    f p ∈ Ioo (0 : ℝ) 1 := by
  have hi : (cobordismModel (k + 1)).IsInteriorPoint p :=
    f.isInteriorPoint_of_isCriticalPoint p hp
  have hb : p ∉ (cobordismModel (k + 1)).boundary c.total := fun h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi h
  rw [c.boundary_total] at hb
  refine ⟨lt_of_le_of_ne (f.mem_Icc p).1 fun h => ?_, lt_of_le_of_ne (f.mem_Icc p).2 fun h => ?_⟩
  · exact hb (Or.inl (Or.inl ((f.eq_zero_iff p).mp h.symm)))
  · exact hb (Or.inr ((f.eq_one_iff p).mp h))

def scaled (h : c.total → ℝ) (x : c.total) : TangentSpace (cobordismModel (k + 1)) x :=
  h x • ξ.toFun x

theorem isSmoothField_scaled {h : c.total → ℝ}
    (hh : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ h) : IsSmoothField (scaled ξ h) :=
  ContMDiff.smul_section hh ξ.contMDiff

theorem hasDerivWithinAt_extChartAt_side (p : c.total) (b : B) (t : unitInterval)
    (h : c.side (b, t) ∈ (extChartAt (cobordismModel (k + 1)) p).source) :
    HasDerivWithinAt
      (fun r : ℝ => extChartAt (cobordismModel (k + 1)) p
        (c.side (b, projIcc (0 : ℝ) 1 zero_le_one r)))
      (chartVector ξ.toFun p (extChartAt (cobordismModel (k + 1)) p (c.side (b, t))))
      (Icc 0 1) t := by
  set I := cobordismModel (k + 1)
  set P : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hPt : P t = t := projIcc_val zero_le_one t
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc one_pos t t.2)
  have hP : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) t :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) t t.2).mdifferentiableWithinAt
      one_ne_zero
  obtain ⟨v, hv1, hfield⟩ := ξ.side b t
  have hw : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (t : ℝ) (1 : ℝ) =
      (show EuclideanSpace ℝ (Fin 1) from v) := UnitField.mfderivWithin_projIcc_one t v hv1
  have hpair : HasMFDerivWithinAt 𝓘(ℝ) ((closedModel k).prod (𝓡∂ 1)) (fun r => (b, P r))
      (Icc 0 1) (t : ℝ) ((0 : ℝ →L[ℝ] (Fin k → ℝ)).prod
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (t : ℝ))) :=
    (hasMFDerivWithinAt_const b _ _).prodMk hP.hasMFDerivWithinAt
  have hside : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) I c.side (b, P t) :=
    (c.side_isSmoothEmbedding.isImmersion.contMDiff (b, P t)).mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt I 𝓘(ℝ, cobordismSpace (k + 1)) (extChartAt I p)
      (c.side (b, P t)) := by
    refine mdifferentiableAt_extChartAt ?_
    rw [hPt, ← extChartAt_source I]
    exact h
  have htot := (hchart.hasMFDerivAt.comp (b, P t) hside.hasMFDerivAt).comp_hasMFDerivWithinAt
    (t : ℝ) hpair
  have hfd : HasFDerivWithinAt (𝕜 := ℝ)
      (fun r : ℝ => (show cobordismSpace (k + 1) from extChartAt I p (c.side (b, P r))))
      (show ℝ →L[ℝ] cobordismSpace (k + 1) from
        ((mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) (extChartAt I p) (c.side (b, P t))).comp
          (mfderiv ((closedModel k).prod (𝓡∂ 1)) I c.side (b, P t))).comp
            ((0 : ℝ →L[ℝ] (Fin k → ℝ)).prod
              (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (t : ℝ))))
      (Icc 0 1) (t : ℝ) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp htot
  have hd := hfd.hasDerivWithinAt
  refine hd.congr_deriv ?_
  change (show cobordismSpace (k + 1) from
    mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) (extChartAt I p) (c.side (b, P t))
      (mfderiv ((closedModel k).prod (𝓡∂ 1)) I c.side (b, P t)
        (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, P t) from
          (((0 : Fin k → ℝ), mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (t : ℝ) (1 : ℝ)) :
            (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1))))) = _
  rw [hw]
  unfold chartVector
  rw [(extChartAt I p).left_inv h]
  have key : ∀ s : unitInterval, s = t →
      (show cobordismSpace (k + 1) from
        mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) (extChartAt I p) (c.side (b, s))
          (mfderiv ((closedModel k).prod (𝓡∂ 1)) I c.side (b, s)
            (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, s) from
              (((0 : Fin k → ℝ), (show EuclideanSpace ℝ (Fin 1) from v)) :
                (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1))))) =
      (show cobordismSpace (k + 1) from
        mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) (extChartAt I p) (c.side (b, t))
          (ξ.toFun (c.side (b, t)))) := by
    rintro s rfl
    rw [hfield]
  exact key (P t) hPt

theorem isBoundaryTangent_scaled {h : c.total → ℝ} (h0 : ∀ x, f x = 0 ∨ f x = 1 → h x = 0) :
    IsBoundaryTangent (scaled ξ h) := by
  intro p z hz i hi
  set I := cobordismModel (k + 1)
  set φ := extChartAt I p
  set x := φ.symm z with hx
  have hsmul : chartVector (scaled ξ h) p z = h x • chartVector ξ.toFun p z := map_smul _ _ _
  rw [hsmul, map_smul]
  by_cases hf : f x = 0 ∨ f x = 1
  · rw [h0 x hf, zero_smul]
  rw [not_or] at hf
  have hxs : x ∈ φ.source := φ.map_target hz
  have hxz : φ x = z := φ.right_inv hz
  have hrange : range I = {w | ∀ j, 0 ≤ faceCoordinate k j w} := range_cobordismModel k
  have out : ∀ w, faceCoordinate k i w = 0 → w ∈ range I → w ∈ frontier (range I) := by
    intro w hw hwr
    refine ⟨subset_closure hwr, fun hint => ?_⟩
    have hc : Continuous fun s : ℝ => w + s • faceVector k i := by fun_prop
    have hn : {s : ℝ | w + s • faceVector k i ∈ interior (range I)} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_interior.preimage hc).mem_nhds (by simpa using hint)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
    have hm : -(δ / 2) ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith
    have h₁ : w + (-(δ / 2)) • faceVector k i ∈ range I := interior_subset (hball hm)
    rw [hrange] at h₁
    have h₂ := h₁ i
    rw [map_add, map_smul, hw, faceCoordinate_faceVector, ite_eq_left rfl, smul_eq_mul,
      mul_one, zero_add] at h₂
    linarith
  have hxb : x ∈ I.boundary c.total := by
    have hs : x ∈ (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
        (EuclideanHalfSpace 1)) p).source := by
      rw [← extChartAt_source I]
      exact hxs
    refine (I.isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hs).mpr ?_
    change φ x ∈ frontier φ.target
    rw [hxz]
    refine ⟨subset_closure hz, fun hint => (out z hi (extChartAt_target_subset_range p hz)).2
      (interior_mono (extChartAt_target_subset_range p) hint)⟩
  rw [c.boundary_total] at hxb
  have hside : x ∈ range c.side := by
    rcases hxb with (h' | h') | h'
    · exact absurd ((f.eq_zero_iff x).mpr h') hf.1
    · exact h'
    · exact absurd ((f.eq_one_iff x).mpr h') hf.2
  obtain ⟨⟨b, t⟩, hbt⟩ := hside
  have hft : f x = t := hbt ▸ f.apply_side b t
  have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne t.2.1 fun e => hf.1 (hft.trans e.symm),
      lt_of_le_of_ne t.2.2 fun e => hf.2 (hft.trans e)⟩
  have hxs' : c.side (b, t) ∈ φ.source := hbt.symm ▸ hxs
  have hd := (hasDerivWithinAt_extChartAt_side ξ p b t hxs').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [hbt, show (extChartAt (cobordismModel (k + 1)) p) x = z from hxz] at hd
  have hd' := (faceCoordinate k i).hasFDerivAt.comp_hasDerivAt (t : ℝ) hd
  have hmin : IsLocalMin (fun r => faceCoordinate k i (φ (c.side (b,
      projIcc (0 : ℝ) 1 zero_le_one r)))) (t : ℝ) := by
    have hcont : Continuous fun r => c.side (b, projIcc (0 : ℝ) 1 zero_le_one r) :=
      c.side_isSmoothEmbedding.isEmbedding.continuous.comp
        (continuous_const.prodMk continuous_projIcc)
    have hn : ∀ᶠ r in 𝓝 (t : ℝ), c.side (b, projIcc (0 : ℝ) 1 zero_le_one r) ∈ φ.source := by
      refine hcont.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds ?_)
      rw [projIcc_val]
      exact hxs'
    have h0' : faceCoordinate k i (φ (c.side (b, projIcc (0 : ℝ) 1 zero_le_one (t : ℝ)))) = 0 := by
      rw [projIcc_val, hbt, hxz]
      exact hi
    filter_upwards [hn] with r hr
    change faceCoordinate k i (φ (c.side (b, projIcc (0 : ℝ) 1 zero_le_one (t : ℝ)))) ≤ _
    rw [h0']
    have h₁ := extChartAt_target_subset_range p (φ.map_source hr)
    rw [hrange] at h₁
    exact h₁ i
  rw [hmin.hasDerivAt_eq_zero hd', smul_zero]

def field : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x :=
  scaled ξ fun x => speed (f x)

theorem isSmoothField_field : IsSmoothField (field ξ) :=
  isSmoothField_scaled ξ (contDiff_speed.contMDiff.comp f.contMDiff)

theorem isBoundaryTangent_field : IsBoundaryTangent (field ξ) :=
  isBoundaryTangent_scaled ξ fun x h => by
    rcases h with h | h <;> simp [speed, h]

def flow : ℝ → c.total → c.total :=
  (exists_flow (isSmoothField_field ξ) (isBoundaryTangent_field ξ)).choose

theorem contMDiff_flow :
    ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
      (uncurry (flow ξ)) :=
  (exists_flow (isSmoothField_field ξ) (isBoundaryTangent_field ξ)).choose_spec.1

theorem continuous_flow : Continuous (uncurry (flow ξ)) :=
  (contMDiff_flow ξ).continuous

theorem continuous_flow_time (x : c.total) : Continuous fun t => flow ξ t x :=
  (continuous_flow ξ).comp (continuous_id.prodMk continuous_const)

theorem continuous_flow_point (t : ℝ) : Continuous (flow ξ t) :=
  (continuous_flow ξ).comp (continuous_const.prodMk continuous_id)

@[simp]
theorem flow_zero (x : c.total) : flow ξ 0 x = x :=
  (exists_flow (isSmoothField_field ξ) (isBoundaryTangent_field ξ)).choose_spec.2.1 x

theorem flow_flow (s t : ℝ) (x : c.total) : flow ξ s (flow ξ t x) = flow ξ (s + t) x :=
  (exists_flow (isSmoothField_field ξ) (isBoundaryTangent_field ξ)).choose_spec.2.2.1 s t x

theorem isMIntegralCurve_flow (x : c.total) :
    IsMIntegralCurve (fun t => flow ξ t x) (field ξ) :=
  (exists_flow (isSmoothField_field ξ) (isBoundaryTangent_field ξ)).choose_spec.2.2.2 x

theorem flow_neg_flow (t : ℝ) (x : c.total) : flow ξ (-t) (flow ξ t x) = x := by
  rw [flow_flow, neg_add_cancel, flow_zero]

theorem flow_flow_neg (t : ℝ) (x : c.total) : flow ξ t (flow ξ (-t) x) = x := by
  rw [flow_flow, add_neg_cancel, flow_zero]

theorem flow_of_field_eq_zero {x : c.total} (h : field ξ x = 0) (t : ℝ) : flow ξ t x = x := by
  have hc : IsMIntegralCurve (fun _ : ℝ => x) (field ξ) := isMIntegralCurve_const h
  have e := eq_of_isMIntegralCurve (isSmoothField_field ξ) (isMIntegralCurve_flow ξ x) hc
    (flow_zero ξ x)
  exact congrFun e t

theorem flow_criticalPoint {p : c.total} (hp : p ∈ f.criticalPoints) (t : ℝ) : flow ξ t p = p := by
  refine flow_of_field_eq_zero ξ ?_ t
  change speed (f p) • ξ.toFun p = 0
  rw [ξ.field_eq_zero_of_mem_criticalPoints hp, smul_zero]

theorem flow_of_value_endpoint {x : c.total} (h : f x = 0 ∨ f x = 1) (t : ℝ) :
    flow ξ t x = x := by
  refine flow_of_field_eq_zero ξ ?_ t
  have h0 : speed (f x) = 0 := by
    rcases h with h | h <;> simp [speed, h]
  change speed (f x) • ξ.toFun x = 0
  rw [h0, zero_smul]

theorem value_flow_mem_Ioo {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    f (flow ξ t x) ∈ Ioo (0 : ℝ) 1 := by
  by_contra h
  have h' : f (flow ξ t x) = 0 ∨ f (flow ξ t x) = 1 := by
    have hm := f.mem_Icc (flow ξ t x)
    rcases hm.1.eq_or_lt with h₀ | h₀
    · exact Or.inl h₀.symm
    rcases hm.2.eq_or_lt with h₁ | h₁
    · exact Or.inr h₁
    exact absurd ⟨h₀, h₁⟩ h
  have e := flow_of_value_endpoint ξ h' (-t)
  rw [flow_neg_flow] at e
  rw [← e] at h'
  rcases h' with h' | h'
  · exact hx.1.ne' h'
  · exact hx.2.ne h'

theorem flow_notMem_criticalPoints {x : c.total} (hx : x ∉ f.criticalPoints) (t : ℝ) :
    flow ξ t x ∉ f.criticalPoints := by
  intro h
  have e := flow_criticalPoint ξ h (-t)
  rw [flow_neg_flow] at e
  exact hx (e ▸ h)

theorem hasDerivAt_value_flow (x : c.total) (t : ℝ) :
    HasDerivAt (fun s => f (flow ξ s x))
      (speed (f (flow ξ t x)) * rate ξ (flow ξ t x)) t := by
  set I := cobordismModel (k + 1)
  have hf : MDifferentiableAt I 𝓘(ℝ) f (flow ξ t x) :=
    (f.contMDiff _).mdifferentiableAt (by simp)
  have hc := hf.hasMFDerivAt.comp t (isMIntegralCurve_flow ξ x t)
  have hc' : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from f (flow ξ s x)))
      (show ℝ →L[ℝ] ℝ from (mfderiv I 𝓘(ℝ) f (flow ξ t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (field ξ (flow ξ t x)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp hc
  refine hc'.hasDerivAt.congr_deriv ?_
  change (show ℝ from mfderiv I 𝓘(ℝ) f (flow ξ t x) ((1 : ℝ) • field ξ (flow ξ t x))) = _
  rw [one_smul]
  change (show ℝ from mfderiv I 𝓘(ℝ) f (flow ξ t x)
    (speed (f (flow ξ t x)) • ξ.toFun (flow ξ t x))) = _
  rw [map_smul]
  rfl

theorem monotone_value_flow (x : c.total) : Monotone fun t => f (flow ξ t x) :=
  monotone_of_hasDerivAt_nonneg (fun t => hasDerivAt_value_flow ξ x t)
    fun _ => mul_nonneg (speed_nonneg (f.mem_Icc _)) (rate_nonneg ξ _)

theorem strictMono_value_flow {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hc : x ∉ f.criticalPoints) : StrictMono fun t => f (flow ξ t x) :=
  strictMono_of_hasDerivAt_pos (fun t => hasDerivAt_value_flow ξ x t)
    fun t => mul_pos (speed_pos (value_flow_mem_Ioo ξ hx t))
      (rate_pos ξ (flow_notMem_criticalPoints ξ hc t))

theorem flow_eq_of_isMIntegralCurveOn_smul {α : ℝ → c.total} {h : ℝ → ℝ} (hh : Continuous h)
    {a : ℝ} (ha : 0 ≤ a)
    (hα : ∀ t ∈ Icc 0 a, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) α (Icc 0 a) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (h t • field ξ (α t)))) :
    α a = flow ξ (∫ s in (0 : ℝ)..a, h s) (α 0) := by
  set I := cobordismModel (k + 1)
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hH
  have hHd : ∀ t, HasDerivAt H (h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      (hh.stronglyMeasurableAtFilter volume (𝓝 t)) hh.continuousAt
  have hflowd : ∀ (s : ℝ) (y : c.total),
      mfderiv I I (flow ξ s) y (field ξ y) = field ξ (flow ξ s y) := by
    intro s y
    have hs : MDifferentiableAt I I (flow ξ s) (flow ξ 0 y) :=
      ((contMDiff_flow ξ).comp (contMDiff_const.prodMk contMDiff_id)
        _).mdifferentiableAt (by simp)
    have h₁ := hs.hasMFDerivAt.comp (0 : ℝ) (isMIntegralCurve_flow ξ y 0)
    have e : (flow ξ s ∘ fun r => flow ξ r y) = fun r => flow ξ r (flow ξ s y) := by
      funext r
      simp only [comp_apply, flow_flow]
      rw [add_comm s r]
    rw [e] at h₁
    have h₂ := isMIntegralCurve_flow ξ (flow ξ s y) 0
    have h₃ := DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) (1 : ℝ)
    change mfderiv I I (flow ξ s) (flow ξ 0 y) ((1 : ℝ) • field ξ (flow ξ 0 y)) =
      (1 : ℝ) • field ξ (flow ξ 0 (flow ξ s y)) at h₃
    rw [one_smul, one_smul, flow_zero, flow_zero] at h₃
    exact h₃
  set β : ℝ → c.total := fun t => flow ξ (-H t) (α t) with hβ
  have hzero : IsSmoothField (c := c) fun x => (0 : TangentSpace I x) := by
    have := isSmoothField_scaled ξ (h := fun _ => 0) contMDiff_const
    have e : (scaled ξ fun _ => (0 : ℝ)) = fun x => (0 : TangentSpace I x) :=
      funext fun x => zero_smul ℝ (ξ.toFun x)
    rwa [e] at this
  have hzt : IsBoundaryTangent (c := c) fun x => (0 : TangentSpace I x) := by
    have := isBoundaryTangent_scaled ξ (h := fun _ => 0) (fun _ _ => rfl)
    have e : (scaled ξ fun _ => (0 : ℝ)) = fun x => (0 : TangentSpace I x) :=
      funext fun x => zero_smul ℝ (ξ.toFun x)
    rwa [e] at this
  have hβd : IsMIntegralCurveOn β (fun x => (0 : TangentSpace I x)) (Icc 0 a) := by
    intro t ht
    have h₁ : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun t => -H t) (Icc 0 a) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-h t)) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr (hHd t).neg.hasFDerivAt.hasFDerivWithinAt
    have hu : MDifferentiableAt (𝓘(ℝ).prod I) I (uncurry (flow ξ)) (-H t, α t) :=
      (contMDiff_flow ξ _).mdifferentiableAt (by simp)
    have h₂ := hu.hasMFDerivAt.comp_hasMFDerivWithinAt t (h₁.prodMk (hα t ht))
    refine h₂.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv (𝓘(ℝ).prod I) I (uncurry (flow ξ)) (-H t, α t)
      (((1 : ℝ) • (-h t), (1 : ℝ) • (h t • field ξ (α t)))) =
      (1 : ℝ) • (0 : TangentSpace I (β t))
    rw [one_smul, one_smul, smul_zero]
    refine (mfderiv_prod_eq_add_apply hu).trans ?_
    have e₁ : mfderiv 𝓘(ℝ) I (fun s => uncurry (flow ξ) (s, α t)) (-H t) (-h t : ℝ) =
        (-h t : ℝ) • field ξ (β t) := by
      change mfderiv 𝓘(ℝ) I (fun s => flow ξ s (α t)) (-H t) (-h t : ℝ) = _
      rw [(isMIntegralCurve_flow ξ (α t) (-H t)).mfderiv]
      rfl
    have e₂ : mfderiv I I (fun y => uncurry (flow ξ) (-H t, y)) (α t)
        (h t • field ξ (α t)) = h t • field ξ (β t) := by
      change mfderiv I I (flow ξ (-H t)) (α t) (h t • field ξ (α t)) = _
      rw [map_smul, hflowd]
    change (show cobordismSpace (k + 1) from
      mfderiv 𝓘(ℝ) I (fun s => uncurry (flow ξ) (s, α t)) (-H t) (-h t : ℝ)) +
      (show cobordismSpace (k + 1) from
        mfderiv I I (fun y => uncurry (flow ξ) (-H t, y)) (α t) (h t • field ξ (α t))) =
      (0 : cobordismSpace (k + 1))
    rw [e₁, e₂]
    change (-h t) • (show cobordismSpace (k + 1) from field ξ (β t)) +
      h t • (show cobordismSpace (k + 1) from field ξ (β t)) = 0
    rw [← add_smul, neg_add_cancel, zero_smul]
  have hconst : IsMIntegralCurve (fun _ : ℝ => β 0) fun x => (0 : TangentSpace I x) :=
    isMIntegralCurve_const rfl
  have e := eqOn_Icc_of_isMIntegralCurveOn hzero hzt ha hβd hconst rfl ⟨ha, le_rfl⟩
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  change flow ξ (-H a) (α a) = flow ξ (-H 0) (α 0) at e
  rw [hH0, neg_zero, flow_zero] at e
  change α a = flow ξ (H a) (α 0)
  rw [← e, flow_flow_neg]

theorem tendsto_criticalPoint_or_tendsto_one {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1) :
    (∃ p ∈ f.criticalPoints, Tendsto (fun t => flow ξ t x) atTop (𝓝 p)) ∨
      Tendsto (fun t => f (flow ξ t x)) atTop (𝓝 1) := by
  have hbdd : BddAbove (range fun t => f (flow ξ t x)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (f.mem_Icc _).2⟩
  set l := ⨆ t, f (flow ξ t x)
  have hl : Tendsto (fun t => f (flow ξ t x)) atTop (𝓝 l) :=
    tendsto_atTop_ciSup (monotone_value_flow ξ x) hbdd
  have hl1 : l ≤ 1 := ciSup_le fun t => (f.mem_Icc _).2
  have hl0 : 0 < l := by
    refine lt_of_lt_of_le hx.1 ?_
    have := le_ciSup hbdd (0 : ℝ)
    rwa [flow_zero] at this
  rcases hl1.eq_or_lt with h | h
  · exact Or.inr (h ▸ hl)
  left
  have cluster : ∀ y, MapClusterPt y atTop (fun t => flow ξ t x) →
      y ∈ f.criticalPoints := by
    intro y hy
    have hval : ∀ s : ℝ, f (flow ξ s y) = l := by
      intro s
      have h₀ : MapClusterPt (flow ξ s y) atTop (fun t => flow ξ s (flow ξ t x)) :=
        hy.continuousAt_comp (continuous_flow_point ξ s).continuousAt
      have h₁ : MapClusterPt (f (flow ξ s y)) atTop
          (fun t => f (flow ξ s (flow ξ t x))) :=
        h₀.continuousAt_comp f.contMDiff.continuous.continuousAt
      have h₂ : Tendsto (fun t => f (flow ξ s (flow ξ t x))) atTop (𝓝 l) := by
        have h₃ : Tendsto (fun t : ℝ => s + t) atTop atTop := tendsto_atTop_add_const_left _ _
          tendsto_id
        refine (hl.comp h₃).congr fun t => ?_
        rw [comp_apply, flow_flow]
      have : ClusterPt (f (flow ξ s y)) (𝓝 l) := ClusterPt.mono h₁ h₂
      exact eq_of_nhds_neBot this
    have hd := hasDerivAt_value_flow ξ y 0
    have hc : (fun s => f (flow ξ s y)) = fun _ => l := funext hval
    rw [hc] at hd
    have h0 := hd.unique (hasDerivAt_const (0 : ℝ) l)
    rw [flow_zero] at h0
    have hy' : f y = l := by
      have := hval 0
      rwa [flow_zero] at this
    by_contra hcrit
    exact (mul_pos (speed_pos (hy' ▸ ⟨hl0, h⟩)) (rate_pos ξ hcrit)).ne' h0
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  have ev : ∀ᶠ t in atTop, flow ξ t x ∈ ⋃ p ∈ f.criticalPoints, U p := by
    by_contra hc
    have hK : IsCompact (⋃ p ∈ f.criticalPoints, U p)ᶜ :=
      (isOpen_biUnion fun p _ => (hU p).2).isClosed_compl.isCompact
    have hfr : ∃ᶠ t in atTop, flow ξ t x ∈ (⋃ p ∈ f.criticalPoints, U p)ᶜ :=
      not_eventually.mp hc
    obtain ⟨y, hy, hcl⟩ := hK.exists_mapClusterPt_of_frequently hfr
    exact hy (mem_biUnion (cluster y hcl) (hU y).1)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ev
  obtain ⟨p, hp, hpT⟩ := mem_iUnion₂.mp (hT T le_rfl)
  have hstay : ∀ t ∈ Ici T, flow ξ t x ∈ U p := by
    have hconn : IsPreconnected ((fun t => flow ξ t x) '' Ici T) :=
      isPreconnected_Ici.image _ (continuous_flow_time ξ x).continuousOn
    have hsub : (fun t => flow ξ t x) '' Ici T ⊆ U p := by
      refine hconn.subset_left_of_subset_union (hU p).2
        (isOpen_biUnion (s := f.criticalPoints \ {p}) fun q _ => (hU q).2) ?_ ?_
        ⟨_, mem_image_of_mem _ self_mem_Ici, hpT⟩
      · refine disjoint_iUnion₂_right.mpr fun q hq => ?_
        exact hUd hp hq.1 fun e => hq.2 e.symm
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨q, hq, hqt⟩ := mem_iUnion₂.mp (hT t ht)
        by_cases e : q = p
        · exact Or.inl (e ▸ hqt)
        · exact Or.inr (mem_biUnion ⟨hq, e⟩ hqt)
    exact fun t ht => hsub (mem_image_of_mem _ ht)
  refine ⟨p, hp, isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => ?_⟩
  have hyc := cluster y hy
  by_contra hne
  have hfreq : ∃ᶠ t in atTop, flow ξ t x ∈ U y :=
    hy.frequently ((hU y).2.mem_nhds (hU y).1)
  obtain ⟨t, ht, htT⟩ := (hfreq.and_eventually (eventually_ge_atTop T)).exists
  exact (hUd hyc hp hne).le_bot ⟨ht, hstay t htT⟩

theorem tendsto_flow_of_mem_leftHandSet {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) (h : x ∈ ξ.leftHandSet p) :
    Tendsto (fun t => flow ξ t x) atTop (𝓝 p) := by
  set I := cobordismModel (k + 1)
  obtain ⟨γ, h0, hγ, hlim⟩ := h
  have hfp := mem_Ioo_of_mem_criticalPoints hp
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => f (γ s)) (rate ξ (γ s)) (Ici 0) s := by
    intro s hs
    have hf : MDifferentiableAt I 𝓘(ℝ) f (γ s) := (f.contMDiff _).mdifferentiableAt (by simp)
    have hc := hf.hasMFDerivAt.comp_hasMFDerivWithinAt s (hγ s hs)
    have hc' : HasFDerivWithinAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from f (γ s)))
        (show ℝ →L[ℝ] ℝ from (mfderiv I 𝓘(ℝ) f (γ s)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (γ s)))) (Ici 0) s :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
    refine hc'.hasDerivWithinAt.congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (γ s) ((1 : ℝ) • ξ.toFun (γ s))) = _
    rw [one_smul]
    rfl
  have hmono : MonotoneOn (fun s => f (γ s)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => rate ξ (γ s)) (convex_Ici 0)
      (fun s hs => (hd s hs).continuousWithinAt) (fun s hs => ?_) fun s _ => rate_nonneg ξ _
    exact (hd s (interior_subset hs)).mono interior_subset
  have hflim : Tendsto (fun s => f (γ s)) atTop (𝓝 (f p)) :=
    (f.contMDiff.continuous.tendsto p).comp hlim
  have hmem : ∀ s ∈ Ici (0 : ℝ), f (γ s) ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    refine ⟨?_, lt_of_le_of_lt ?_ hfp.2⟩
    · refine lt_of_lt_of_le hx.1 ?_
      have h := hmono self_mem_Ici hs hs
      simpa only [h0] using h
    · refine ge_of_tendsto hflim ?_
      filter_upwards [eventually_ge_atTop s] with r hr
      exact hmono hs (le_trans (show (0 : ℝ) ≤ s from hs) hr) hr
  set w : ℝ → ℝ := fun s => (speed (f (γ (max s 0))))⁻¹ with hw
  have hγc : Continuous fun s => γ (max s 0) :=
    ContinuousOn.comp_continuous (s := Ici 0) (fun s hs => (hγ s hs).1)
      (continuous_id.max continuous_const) fun s => le_max_right s 0
  have hwc : Continuous w :=
    (continuous_speed.comp (f.contMDiff.continuous.comp hγc)).inv₀
      fun s => (speed_pos (hmem _ (le_max_right s 0))).ne'
  have hw1 : ∀ s, 1 ≤ w s := by
    intro s
    have hm := hmem _ (show (0 : ℝ) ≤ max s 0 from le_max_right s 0)
    exact (one_le_inv₀ (speed_pos hm)).mpr (speed_le_one ⟨hm.1.le, hm.2.le⟩)
  set τ : ℝ → ℝ := fun S => ∫ s in (0 : ℝ)..S, w s with hτ
  have hτγ : ∀ S, 0 ≤ S → γ S = flow ξ (τ S) x := by
    intro S hS
    rw [← h0]
    refine flow_eq_of_isMIntegralCurveOn_smul ξ hwc hS fun t ht => ?_
    have e : w t • field ξ (γ t) = ξ.toFun (γ t) := by
      have hm := hmem t ht.1
      change (speed (f (γ (max t 0))))⁻¹ • (speed (f (γ t)) • ξ.toFun (γ t)) = ξ.toFun (γ t)
      rw [max_eq_left ht.1, smul_smul, inv_mul_cancel₀ (speed_pos hm).ne', one_smul]
    rw [e]
    exact (hγ t ht.1).mono Icc_subset_Ici_self
  have hτc : Continuous τ :=
    intervalIntegral.continuous_primitive (fun _ _ => hwc.intervalIntegrable _ _) 0
  have hτge : ∀ S, 0 ≤ S → S ≤ τ S := by
    intro S hS
    have h := intervalIntegral.integral_mono_on (μ := volume) hS intervalIntegrable_const
      (hwc.intervalIntegrable 0 S) (fun s _ => hw1 s)
    simpa using h
  refine fun N hN => ?_
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hlim hN)
  set S₁ := max S₀ 0
  have hS₁ : 0 ≤ S₁ := le_max_right _ _
  refine mem_map.mpr (mem_of_superset (Ici_mem_atTop (τ S₁)) fun t (ht : τ S₁ ≤ t) => ?_)
  have htt : S₁ ≤ max t S₁ := le_max_right _ _
  have hle : t ≤ τ (max t S₁) := (le_max_left t S₁).trans (hτge _ (hS₁.trans htt))
  obtain ⟨S, hS, rfl⟩ := intermediate_value_Icc htt hτc.continuousOn ⟨ht, hle⟩
  change flow ξ (τ S) x ∈ N
  rw [← hτγ S (hS₁.trans hS.1)]
  exact hS₀ S ((le_max_left _ _).trans hS.1)

theorem mem_leftHandSet_of_tendsto_flow {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) (h : Tendsto (fun t => flow ξ t x) atTop (𝓝 p)) :
    x ∈ ξ.leftHandSet p := by
  set I := cobordismModel (k + 1)
  have hfp := mem_Ioo_of_mem_criticalPoints hp
  set w : ℝ → ℝ := fun t => speed (f (flow ξ t x))
  have hwc : Continuous w :=
    continuous_speed.comp (f.contMDiff.continuous.comp (continuous_flow_time ξ x))
  have hwp : ∀ t, 0 < w t := fun t => speed_pos (value_flow_mem_Ioo ξ hx t)
  set τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s with hτ
  have hτd : ∀ t, HasDerivAt τ (w t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable _ _)
      (hwc.stronglyMeasurableAtFilter volume (𝓝 t)) hwc.continuousAt
  have hτm : StrictMono τ := strictMono_of_hasDerivAt_pos hτd hwp
  have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun t => (hτd t).continuousAt
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτtop : Tendsto τ atTop atTop := by
    set m := speed (f p) / 2
    have hm : 0 < m := half_pos (speed_pos hfp)
    have hev : ∀ᶠ t in atTop, m ≤ w t := by
      have hl : Tendsto w atTop (𝓝 (speed (f p))) :=
        ((continuous_speed.comp f.contMDiff.continuous).tendsto p).comp h
      filter_upwards [hl.eventually_const_lt (half_lt_self (speed_pos hfp))] with t ht using ht.le
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    have hbound : ∀ t ≥ T, τ T + m * (t - T) ≤ τ t := by
      intro t ht
      have h₁ := intervalIntegral.integral_mono_on (μ := volume) ht intervalIntegrable_const
        (hwc.intervalIntegrable T t) (fun s hs => hT s hs.1)
      have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hwc.intervalIntegrable 0 T) (hwc.intervalIntegrable T t)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h₁
      change τ T + _ = τ t at h₂
      linarith
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨T, hbound⟩) ?_
    exact tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hm
      (tendsto_atTop_add_const_right _ (-T) tendsto_id))
  set J := range τ
  set σ : ℝ → ℝ := invFun τ
  have hστ : ∀ t, σ (τ t) = t := leftInverse_invFun hτm.injective
  have hτσ : ∀ s ∈ J, τ (σ s) = s := fun s hs => invFun_eq hs
  have hJ : ∀ s, 0 ≤ s → J ∈ 𝓝 s := by
    intro s hs
    obtain ⟨T, hT⟩ := (hτtop.eventually_gt_atTop s).exists
    have hneg : τ (-1) < s := lt_of_lt_of_le (hτ0 ▸ hτm (by norm_num : (-1 : ℝ) < 0)) hs
    have hle : -1 ≤ T := (hτm.lt_iff_lt.mp (hneg.trans hT)).le
    refine mem_of_superset (Ioo_mem_nhds hneg hT) fun y hy => ?_
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc hle hτc.continuousOn ⟨hy.1.le, hy.2.le⟩
    exact ⟨z, hz⟩
  have hσm : StrictMonoOn σ J := by
    intro a ha b hb hab
    refine hτm.lt_iff_lt.mp ?_
    rwa [hτσ a ha, hτσ b hb]
  have hσd : ∀ s, 0 ≤ s → HasDerivAt σ (w (σ s))⁻¹ s := by
    intro s hs
    have hc : ContinuousAt σ s := by
      refine hσm.continuousAt_of_image_mem_nhds (hJ s hs) (mem_of_superset univ_mem fun t _ => ?_)
      exact ⟨τ t, mem_range_self t, hστ t⟩
    refine HasDerivAt.of_local_left_inverse hc (hτd _) (hwp _).ne' ?_
    filter_upwards [hJ s hs] with y hy using hτσ y hy
  have hσ0 : σ 0 = 0 := by
    have := hστ 0
    rwa [hτ0] at this
  refine ⟨fun s => flow ξ (σ s) x, ?_, fun s hs => ?_, ?_⟩
  · change flow ξ (σ 0) x = x
    rw [hσ0, flow_zero]
  · have h₁ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) σ s ((1 : ℝ →L[ℝ] ℝ).smulRight ((w (σ s))⁻¹ : ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (hσd s hs).hasFDerivAt
    have h₂ := (isMIntegralCurve_flow ξ x (σ s)).comp s h₁
    refine (h₂.congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    change ((1 : ℝ) • (w (σ s))⁻¹) • field ξ (flow ξ (σ s) x) =
      (1 : ℝ) • ξ.toFun (flow ξ (σ s) x)
    rw [one_smul, one_smul]
    change (w (σ s))⁻¹ • (w (σ s) • ξ.toFun (flow ξ (σ s) x)) = _
    rw [smul_smul, inv_mul_cancel₀ (hwp _).ne', one_smul]
  · refine h.comp (tendsto_atTop.mpr fun T => ?_)
    filter_upwards [eventually_ge_atTop (max (τ T) 0)] with s hs
    have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
    have hsJ : s ∈ J := mem_of_mem_nhds (hJ s hs0)
    refine hτm.le_iff_le.mp ?_
    rw [hτσ s hsJ]
    exact (le_max_left _ _).trans hs

theorem mem_leftHandSet_iff {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) :
    x ∈ ξ.leftHandSet p ↔ Tendsto (fun t => flow ξ t x) atTop (𝓝 p) :=
  ⟨tendsto_flow_of_mem_leftHandSet ξ hx hp, mem_leftHandSet_of_tendsto_flow ξ hx hp⟩

theorem flow_reverse (t : ℝ) (x : c.total) : flow ξ.reverse t x = flow ξ (-t) x := by
  set I := cobordismModel (k + 1)
  have hfield : ∀ y : c.total, field ξ.reverse y = -field ξ y := by
    intro y
    change speed (1 - f y) • (-ξ.toFun y) = -(speed (f y) • ξ.toFun y)
    have e : speed (1 - f y) = speed (f y) := by
      rw [speed, speed]
      ring
    rw [e, smul_neg]
  have h₁ : IsMIntegralCurve (fun t => flow ξ t x) (field ξ) :=
    isMIntegralCurve_flow ξ x
  have h₂ := h₁.comp_mul (-1)
  have e : ((-1 : ℝ) • field ξ) = fun y => field ξ.reverse y := by
    funext y
    rw [Pi.smul_apply, neg_one_smul, hfield]
  have h₃ : IsMIntegralCurve (fun t => flow ξ (-t) x) fun y => field ξ.reverse y := by
    have e' : ((fun t => flow ξ t x) ∘ fun t => t * -1) = fun t => flow ξ (-t) x := by
      funext t
      simp
    rw [← e', ← e]
    exact h₂
  have h := eq_of_isMIntegralCurve (isSmoothField_field ξ.reverse)
    (isMIntegralCurve_flow ξ.reverse x) h₃ (by simp)
  exact congrFun h t

theorem mem_rightHandSet_iff {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) :
    x ∈ ξ.rightHandSet p ↔ Tendsto (fun t => flow ξ t x) atBot (𝓝 p) := by
  have hx' : f.reverse x ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  have hp' : p ∈ f.reverse.criticalPoints := by rwa [criticalPoints_reverse]
  have h := mem_leftHandSet_iff ξ.reverse hx' hp'
  rw [ξ.leftHandSet_reverse] at h
  rw [h]
  have e : (fun t => flow ξ.reverse t x) = (fun t => flow ξ t x) ∘ Neg.neg :=
    funext fun t => flow_reverse ξ t x
  rw [e, ← tendsto_map'_iff, map_neg_atTop]

theorem tendsto_criticalPoint_or_tendsto_zero {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1) :
    (∃ p ∈ f.criticalPoints, Tendsto (fun t => flow ξ t x) atBot (𝓝 p)) ∨
      Tendsto (fun t => f (flow ξ t x)) atBot (𝓝 0) := by
  have hx' : f.reverse x ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  rcases tendsto_criticalPoint_or_tendsto_one ξ.reverse hx' with ⟨p, hp, h⟩ | h
  · rw [criticalPoints_reverse] at hp
    refine Or.inl ⟨p, hp, ?_⟩
    have h' := h.comp tendsto_neg_atBot_atTop
    refine h'.congr fun t => ?_
    rw [comp_apply, flow_reverse, neg_neg]
  · refine Or.inr ?_
    have h' := (h.comp tendsto_neg_atBot_atTop).const_sub (1 : ℝ)
    rw [sub_self] at h'
    refine h'.congr fun t => ?_
    have e : flow ξ.reverse (-t) x = flow ξ t x :=
      (flow_reverse ξ (-t) x).trans (congrArg (fun r => flow ξ r x) (neg_neg t))
    exact (sub_sub_cancel (1 : ℝ) _).trans (congrArg f.toFun e)

theorem flow_side (b : B) (t : unitInterval) (s : ℝ) :
    flow ξ s (c.side (b, t)) ∈ range c.side := by
  set I := cobordismModel (k + 1)
  set t₀ : ℝ := (t : ℝ) with ht₀
  have ht : t₀ ∈ Icc (0 : ℝ) 1 := t.2
  set d : ℝ → ℝ := fun s => 1 - t₀ + t₀ * Real.exp s with hdd
  have hd : ∀ s, 0 < d s := by
    intro s
    have he := Real.exp_pos s
    rcases ht.2.eq_or_lt with h | h
    · simp [hdd, show t₀ = 1 from h, he]
    · have : 0 ≤ t₀ * Real.exp s := mul_nonneg ht.1 he.le
      simp only [hdd]
      linarith [show t₀ < 1 from h]
  set h : ℝ → ℝ := fun s => t₀ * Real.exp s / d s with hhd
  have hmem : ∀ s, h s ∈ Icc (0 : ℝ) 1 := by
    intro s
    have hn : 0 ≤ t₀ * Real.exp s := mul_nonneg ht.1 (Real.exp_pos s).le
    refine ⟨div_nonneg hn (hd s).le, (div_le_one (hd s)).mpr ?_⟩
    simp only [hdd]
    linarith [show t₀ ≤ 1 from ht.2]
  have hder : ∀ s, HasDerivAt h (speed (h s)) s := by
    intro s
    have he := (Real.hasDerivAt_exp s).const_mul t₀
    have hq := HasDerivAt.div he (he.const_add (1 - t₀)) (hd s).ne'
    refine hq.congr_deriv ?_
    have hds := (hd s).ne'
    simp only [speed, hhd, hdd] at hds ⊢
    field_simp
  set P : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  have hα : IsMIntegralCurve (fun s => c.side (b, P (h s))) (field ξ) := by
    intro s
    set q : unitInterval := P (h s) with hq
    have hqv : (q : ℝ) = h s := by rw [hq]; exact congrArg Subtype.val (projIcc_of_mem _ (hmem s))
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have hP : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (h s) :=
      (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) _ (hmem s)).mdifferentiableWithinAt
        one_ne_zero
    obtain ⟨v, hv1, hfield⟩ := ξ.side b q
    have hw : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (h s) (1 : ℝ) =
        (show EuclideanSpace ℝ (Fin 1) from v) := by
      have := UnitField.mfderivWithin_projIcc_one q v hv1
      rwa [hqv] at this
    set J := (closedModel k).prod (𝓡∂ 1)
    set ι : unitInterval → B × unitInterval := fun r => (b, r)
    have hι : HasMFDerivAt (𝓡∂ 1) J ι q (mfderiv (𝓡∂ 1) J ι q) :=
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id).hasMFDerivAt
    have hside : HasMFDerivAt J I c.side (b, q) (mfderiv J I c.side (b, q)) :=
      ((c.side_isSmoothEmbedding.isImmersion.contMDiff (b, q)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have hh : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) h s ((1 : ℝ →L[ℝ] ℝ).smulRight (speed (h s))) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (hder s).hasFDerivAt
    have hPh : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 1) (P ∘ h) s
        ((mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (h s)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (speed (h s)))) := by
      have h₁ := hP.hasMFDerivWithinAt.comp s (hh.hasMFDerivWithinAt (s := univ))
        (fun r _ => hmem r)
      exact hasMFDerivWithinAt_univ.mp h₁
    have hc := (hside.comp q hι).comp s hPh
    refine hc.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv J I c.side (b, q) (mfderiv (𝓡∂ 1) J ι q
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (h s) ((1 : ℝ) • speed (h s)))) =
      (1 : ℝ) • (speed (f (c.side (b, q))) • ξ.toFun (c.side (b, q)))
    have e₁ : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (h s) (speed (h s)) =
        speed (h s) • (show EuclideanSpace ℝ (Fin 1) from v) := by
      rw [← hw]
      have e := (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (h s)).map_smul (speed (h s)) (1 : ℝ)
      exact (congrArg _ (mul_one (speed (h s))).symm).trans e
    have hιv : mfderiv (𝓡∂ 1) J ι q (show EuclideanSpace ℝ (Fin 1) from v) =
        (show TangentSpace J (b, q) from ((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1))) := by
      have e := mfderiv_prod_right (I := closedModel k) (I' := 𝓡∂ 1) (x₀ := b) (y₀ := q)
      exact DFunLike.congr_fun e (show EuclideanSpace ℝ (Fin 1) from v)
    rw [one_smul, e₁, f.apply_side, hqv]
    refine (congrArg _ (map_smul _ _ _)).trans ((map_smul _ _ _).trans ?_)
    rw [hιv, ← hfield]
    exact (one_smul ℝ _).symm
  have h0 : c.side (b, P (h 0)) = c.side (b, t) := by
    have e : h 0 = t₀ := by
      simp [hhd, hdd]
    rw [e]
    exact congrArg (fun r => c.side (b, r)) (projIcc_val zero_le_one t)
  have e := eq_of_isMIntegralCurve (isSmoothField_field ξ)
    (isMIntegralCurve_flow ξ (c.side (b, t))) hα (by rw [flow_zero, h0])
  exact ⟨(b, P (h s)), (congrFun e s).symm⟩

theorem exists_hit_at {x : c.total} {s₀ : ℝ} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hc : flow ξ s₀ x ∉ f.criticalPoints) :
    ∃ τ : c.total → ℝ, τ x = s₀ ∧ ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ τ x ∧
      ∀ᶠ y in 𝓝 x, f (flow ξ (τ y) y) = f (flow ξ s₀ x) := by
  set I := cobordismModel (k + 1)
  set E := cobordismSpace (k + 1)
  set φ := extChartAt I x with hφ
  set z₀ := φ x
  set b := f (flow ξ s₀ x)
  set G : E × ℝ → ℝ := fun w => f (flow ξ w.2 (φ.symm w.1))
  have hrange : range I = {w | 0 ≤ faceCoordinate k 0 w ∧ 0 ≤ faceCoordinate k 1 w} := by
    rw [range_cobordismModel]
    exact Set.ext fun w => Fin.forall_fin_two
  obtain ⟨r, hr, hgood⟩ : ∃ r > 0, ∀ w ∈ ball z₀ r, w ∈ range I → w ∈ φ.target := by
    have h : ∀ᶠ w in 𝓝[range I] z₀, w ∈ φ.target := extChartAt_target_mem_nhdsWithin x
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp h
    exact ⟨r, hr, fun w hw hwr => h ⟨hw, hwr⟩⟩
  have hG : ContDiffOn ℝ ∞ G (φ.target ×ˢ univ) := by
    have h₁ : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓘(ℝ).prod I) ∞
        (fun w : E × ℝ => (w.2, φ.symm w.1)) (φ.target ×ˢ univ) := by
      refine ContMDiffOn.prodMk contDiff_snd.contMDiff.contMDiffOn ?_
      exact (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).comp
        contDiff_fst.contMDiff.contMDiffOn fun w hw => hw.1
    have h₂ := (f.contMDiff.comp (contMDiff_flow ξ)).comp_contMDiffOn h₁
    exact contMDiffOn_iff_contDiffOn.mp h₂
  set χ : ContDiffBump ((z₀, s₀) : E × ℝ) := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hχ
  set H : E × ℝ → ℝ := fun w => χ w * G w
  have hfst : ∀ w ∈ ball ((z₀, s₀) : E × ℝ) r, w.1 ∈ ball z₀ r := by
    intro w hw
    rw [mem_ball] at hw ⊢
    exact lt_of_le_of_lt (le_max_left _ _) hw
  have hout : ∀ w ∉ closedBall ((z₀, s₀) : E × ℝ) (r / 2), H w = 0 := by
    intro w hw
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hw))
    simp [H, this]
  set ℓ : Fin 2 → E × ℝ →L[ℝ] ℝ := fun i => (faceCoordinate k i).comp (ContinuousLinearMap.fst ℝ E ℝ)
  set ν : Fin 2 → E × ℝ := fun i => (faceVector k i, 0)
  have hH : ContDiffOn ℝ ∞ H {w | 0 ≤ ℓ 0 w ∧ 0 ≤ ℓ 1 w} := by
    intro w hw
    have hw1 : w.1 ∈ range I := by
      rw [hrange]
      exact hw
    by_cases hwb : w ∈ ball ((z₀, s₀) : E × ℝ) r
    · have ht : φ.target ×ˢ univ ∈ 𝓝[{w | 0 ≤ ℓ 0 w ∧ 0 ≤ ℓ 1 w}] w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hwb),
          self_mem_nhdsWithin] with y hy hyr
        refine ⟨hgood y.1 (hfst y hy) ?_, mem_univ _⟩
        rw [hrange]
        exact hyr
      exact χ.contDiff.contDiffWithinAt.mul
        ((hG w ⟨hgood w.1 (hfst w hwb) hw1, mem_univ _⟩).mono_of_mem_nhdsWithin ht)
    · have hw' : w ∉ closedBall ((z₀, s₀) : E × ℝ) (r / 2) := fun hc =>
        hwb (closedBall_subset_ball (by linarith) hc)
      have he : H =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with y hy using hout y hy
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨g, hg, heq⟩ := exists_contDiff_quadrant_extension (ℓ 0) (ℓ 1) (ν 0) (ν 1)
    (by simp [ℓ, ν, faceCoordinate_faceVector]) (by simp [ℓ, ν, faceCoordinate_faceVector])
    (by simp [ℓ, ν, faceCoordinate_faceVector]) H hH (isCompact_closedBall _ (r / 2)) hout
  have hgG : ∀ w : E × ℝ, w.1 ∈ range I → w ∈ closedBall ((z₀, s₀) : E × ℝ) (r / 4) →
      g w = G w := by
    intro w hw hwb
    have h₁ : g w = H w := heq (by
      change w.1 ∈ {v | 0 ≤ faceCoordinate k 0 v ∧ 0 ≤ faceCoordinate k 1 v}
      rwa [← hrange])
    rw [h₁]
    change χ w * G w = G w
    rw [χ.one_of_mem_closedBall hwb, one_mul]
  have hz₀r : z₀ ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hxz : φ.symm z₀ = x := extChartAt_to_inv x
  set u : E × ℝ := (z₀, s₀)
  set d := speed (f (flow ξ s₀ x)) * rate ξ (flow ξ s₀ x)
  have hd : 0 < d := mul_pos (speed_pos (value_flow_mem_Ioo ξ hx s₀)) (rate_pos ξ hc)
  have hgd : HasFDerivAt g (fderiv ℝ g u) u := (hg.differentiable (by simp) u).hasFDerivAt
  have hpartial : fderiv ℝ g u ((0 : E), (1 : ℝ)) = d := by
    have h₁ : HasDerivAt (fun s => g (z₀, s)) (fderiv ℝ g u ((0 : E), (1 : ℝ))) s₀ :=
      hgd.comp_hasDerivAt s₀ ((hasDerivAt_const s₀ z₀).prodMk (hasDerivAt_id s₀))
    have h₂ : HasDerivAt (fun s => g (z₀, s)) d s₀ := by
      refine (hasDerivAt_value_flow ξ x s₀).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds s₀ (by linarith : (0 : ℝ) < r / 4)] with s hs
      rw [hgG (z₀, s) hz₀r (by
        rw [mem_closedBall, Prod.dist_eq]
        exact max_le (by rw [dist_self]; positivity) hs)]
      change f (flow ξ s (φ.symm z₀)) = f (flow ξ s x)
      rw [hxz]
    exact h₁.unique h₂
  have hinv : (fderiv ℝ g u ∘L .inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 d hd.ne'), ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    change d • (1 : ℝ) = fderiv ℝ g u ((0 : E), (1 : ℝ))
    rw [hpartial, smul_eq_mul, mul_one]
  have hgs : ContDiffAt ℝ ∞ g u := hg.contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set ψ := hgs.implicitFunction hn hinv
  have hψ0 : ψ z₀ = s₀ := hgs.implicitFunction_apply_self hn hinv
  have hψs : ContDiffAt ℝ ∞ ψ z₀ := hgs.contDiffAt_implicitFunction hn hinv
  have hψe : ∀ᶠ z in 𝓝 z₀, g (z, ψ z) = g u := hgs.eventually_apply_implicitFunction hn hinv
  have hgu : g u = b := by
    rw [hgG u hz₀r (mem_closedBall_self (by linarith))]
    change f (flow ξ s₀ (φ.symm z₀)) = b
    rw [hxz]
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hφc : ContinuousAt φ x := continuousAt_extChartAt x
  refine ⟨fun y => ψ (φ y), hψ0, ?_, ?_⟩
  · exact (contMDiffAt_iff_contDiffAt.mpr hψs).comp x
      (contMDiffAt_extChartAt (I := I) (n := ∞) (x := x))
  · have h₁ : ∀ᶠ y in 𝓝 x, g (φ y, ψ (φ y)) = g u := hφc.eventually hψe
    have h₂ : ∀ᶠ y in 𝓝 x, (φ y, ψ (φ y)) ∈ closedBall u (r / 4) := by
      have hψc : ContinuousAt ψ (φ x) := hψs.continuousAt
      have hψφ : ContinuousAt (fun y => ψ (φ y)) x := ContinuousAt.comp (g := ψ) hψc hφc
      have hc₁ : ContinuousAt (fun y => (φ y, ψ (φ y))) x := hφc.prodMk hψφ
      refine hc₁.preimage_mem_nhds ?_
      change closedBall u (r / 4) ∈ 𝓝 (z₀, ψ z₀)
      rw [hψ0]
      exact closedBall_mem_nhds _ (by linarith)
    filter_upwards [h₁, h₂, extChartAt_source_mem_nhds (I := I) x] with y hy hyb hys
    have hyr : φ y ∈ range I := extChartAt_target_subset_range x (φ.map_source hys)
    rw [hgG _ hyr hyb, hgu] at hy
    change f (flow ξ (ψ (φ y)) (φ.symm (φ y))) = b at hy
    rwa [φ.left_inv hys] at hy

theorem exists_hit {x : c.total} {s₀ : ℝ} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hc : flow ξ s₀ x ∉ f.criticalPoints) :
    ∃ U : Set c.total, IsOpen U ∧ x ∈ U ∧ ∃ τ : c.total → ℝ, τ x = s₀ ∧
      ContMDiffOn (cobordismModel (k + 1)) 𝓘(ℝ) ∞ τ U ∧
      ∀ y ∈ U, f (flow ξ (τ y) y) = f (flow ξ s₀ x) := by
  obtain ⟨τ, hτ0, hτs, hτe⟩ := exists_hit_at ξ hx hc
  have hfc : Continuous f := f.contMDiff.continuous
  have h₁ : ∀ᶠ y in 𝓝 x, f y ∈ Ioo (0 : ℝ) 1 :=
    hfc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)
  have h₂ : ∀ᶠ y in 𝓝 x, flow ξ (τ y) y ∉ f.criticalPoints := by
    have hcont : ContinuousAt (fun y => flow ξ (τ y) y) x :=
      (continuous_flow ξ).continuousAt.comp (hτs.continuousAt.prodMk continuousAt_id)
    refine hcont.preimage_mem_nhds (ξ.isClosed_criticalPoints.isOpen_compl.mem_nhds ?_)
    change flow ξ (τ x) x ∉ f.criticalPoints
    rwa [hτ0]
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp (h₁.and (h₂.and hτe))
  refine ⟨U, hUo, hxU, τ, hτ0, fun y hy => ?_, fun y hy => (hUs hy).2.2⟩
  obtain ⟨hy1, hyc, hye⟩ := hUs hy
  obtain ⟨σ, hσ0, hσs, hσe⟩ := exists_hit_at ξ hy1 hyc
  refine (hσs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hσe, hUo.mem_nhds hy] with z hz hzU
  obtain ⟨hz1, hzc, hze⟩ := hUs hzU
  have hzn : z ∉ f.criticalPoints := fun h => hzc (by rwa [flow_criticalPoint ξ h])
  refine (strictMono_value_flow ξ hz1 hzn).injective ?_
  rw [hze, hz, hye]

end Novikov.SmoothCobordism.Rearrange
