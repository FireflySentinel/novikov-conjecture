module

public import Novikov.SmoothCobordism.Morse
import Novikov.SmoothCobordism.Extension
import Novikov.SmoothCobordism.Invariance
import OAI.Analysis.ODE.SmoothFlow.Flow
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Bundle
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

abbrev cobordismSpace (n : ℕ) := (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)

def faceCoordinate (k : ℕ) : Fin 2 → cobordismSpace (k + 1) →L[ℝ] ℝ :=
  ![(ContinuousLinearMap.proj (0 : Fin (k + 1))).comp (ContinuousLinearMap.fst ℝ _ _),
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)]

def faceVector (k : ℕ) : Fin 2 → cobordismSpace (k + 1) :=
  ![(Pi.single 0 1, 0), (0, EuclideanSpace.single 0 1)]

theorem faceCoordinate_faceVector (k : ℕ) (i j : Fin 2) :
    faceCoordinate k i (faceVector k j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [faceCoordinate, faceVector]

theorem range_cobordismModel (k : ℕ) :
    range (cobordismModel (k + 1)) = {z | ∀ i, 0 ≤ faceCoordinate k i z} := by
  have h₁ : range (manifoldModel (k + 1)) = {v : Fin (k + 1) → ℝ | 0 ≤ v 0} := by
    change range (Subtype.val : ManifoldHalfSpace (k + 1) → Fin (k + 1) → ℝ) = _
    rw [Subtype.range_coe_subtype]
    ext v
    exact ⟨fun h => h 0 rfl, fun h i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact h⟩
  have h₂ : range (cobordismModel (k + 1)) = range (manifoldModel (k + 1)) ×ˢ range (𝓡∂ 1) := by
    rw [← range_prodMap]
    rfl
  rw [h₂, h₁, range_modelWithCornersEuclideanHalfSpace]
  ext z
  simp [faceCoordinate, Fin.forall_fin_two]

structure UnitField {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) where
  toFun : c.total → ℝ
  contMDiff : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ toFun
  field : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x
  contMDiff_field : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (cobordismModel (k + 1)) c.total)
  unit : ∀ x,
    (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) toFun x (field x)) = 1
  mem_Icc : ∀ x, toFun x ∈ Icc (0 : ℝ) 1
  eq_zero_iff : ∀ x, toFun x = 0 ↔ x ∈ range c.lower
  eq_one_iff : ∀ x, toFun x = 1 ↔ x ∈ range c.upper
  apply_side : ∀ b t, toFun (c.side (b, t)) = t
  side : ∀ b (t : unitInterval), ∃ v : TangentSpace (𝓡∂ 1) t,
    (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t v) = 1 ∧
      field (c.side (b, t)) =
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t)
          (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, t) from
            ((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)))

namespace UnitField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} (F : UnitField c)

def chartField (p : c.total) (z : cobordismSpace (k + 1)) : cobordismSpace (k + 1) :=
  show cobordismSpace (k + 1) from
    mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, cobordismSpace (k + 1))
      (extChartAt (cobordismModel (k + 1)) p)
      ((extChartAt (cobordismModel (k + 1)) p).symm z)
      (F.field ((extChartAt (cobordismModel (k + 1)) p).symm z))

theorem contDiffOn_chartField (p : c.total) :
    ContDiffOn ℝ ∞ (F.chartField p) (extChartAt (cobordismModel (k + 1)) p).target := by
  set I := cobordismModel (k + 1)
  set e := trivializationAt (cobordismSpace (k + 1)) (TangentSpace I : c.total → Type _) p
  have hbase : e.baseSet = (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) p).source := rfl
  have h₁ : ContMDiffOn I 𝓘(ℝ, cobordismSpace (k + 1)) ∞
      (fun x => (e ⟨x, F.field x⟩).2) e.baseSet :=
    e.contMDiffOn_section_baseSet_iff.mp F.contMDiff_field.contMDiffOn
  have h₂ := h₁.comp (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p) (fun z hz => by
    rw [mem_preimage, hbase, ← extChartAt_source I]
    exact (extChartAt I p).map_target hz)
  refine (contMDiffOn_iff_contDiffOn.mp h₂).congr fun z hz => ?_
  have hx : (extChartAt I p).symm z ∈ e.baseSet := by
    rw [hbase, ← extChartAt_source I]
    exact (extChartAt I p).map_target hz
  have h := TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I)
    (x₀ := p) (x := (extChartAt I p).symm z) (hbase ▸ hx)
  change (show cobordismSpace (k + 1) from mfderiv I 𝓘(ℝ, cobordismSpace (k + 1))
    (extChartAt I p) ((extChartAt I p).symm z) (F.field _)) = (e ⟨_, F.field _⟩).2
  refine (DFunLike.congr_fun h (F.field _)).symm.trans ?_
  change e.linearMapAt ℝ ((extChartAt I p).symm z) (F.field _) = _
  rw [e.coe_linearMapAt_of_mem hx]

theorem mfderivWithin_symm_chartField (p : c.total) {z : cobordismSpace (k + 1)}
    (hz : z ∈ (extChartAt (cobordismModel (k + 1)) p).target) :
    mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) (cobordismModel (k + 1))
        (extChartAt (cobordismModel (k + 1)) p).symm (range (cobordismModel (k + 1))) z
        (F.chartField p z) =
      F.field ((extChartAt (cobordismModel (k + 1)) p).symm z) :=
  DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz)
    (F.field ((extChartAt (cobordismModel (k + 1)) p).symm z))

theorem contDiffOn_value (p : c.total) :
    ContDiffOn ℝ ∞ (F.toFun ∘ (extChartAt (cobordismModel (k + 1)) p).symm)
      (extChartAt (cobordismModel (k + 1)) p).target :=
  contMDiffOn_iff_contDiffOn.mp (F.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))

theorem fderivWithin_value_chartField (p : c.total) {z : cobordismSpace (k + 1)}
    (hz : z ∈ (extChartAt (cobordismModel (k + 1)) p).target) :
    fderivWithin ℝ (F.toFun ∘ (extChartAt (cobordismModel (k + 1)) p).symm)
      (range (cobordismModel (k + 1))) z (F.chartField p z) = 1 := by
  set I := cobordismModel (k + 1)
  set x := (extChartAt I p).symm z with hx
  have h₁ := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
  have h₂ : MDifferentiableAt I 𝓘(ℝ) F.toFun x :=
    (F.contMDiff x).mdifferentiableAt (by simp)
  have h := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, cobordismSpace (k + 1))) (I' := I)
    (I'' := 𝓘(ℝ)) z h₂ h₁ (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
      (I.uniqueDiffOn z (extChartAt_target_subset_range p hz)))
  rw [mfderivWithin_eq_fderivWithin] at h
  have h' := DFunLike.congr_fun h (F.chartField p z)
  refine h'.trans ?_
  change (show ℝ from mfderiv I 𝓘(ℝ) F.toFun x
    (mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) I (extChartAt I p).symm (range I) z
      (F.chartField p z))) = 1
  rw [F.mfderivWithin_symm_chartField p hz]
  exact F.unit x

omit F in
theorem mfderivWithin_projIcc_one (t : unitInterval) (v : TangentSpace (𝓡∂ 1) t)
    (hv1 : (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t v) = 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ) (1 : ℝ) =
      (show EuclideanSpace ℝ (Fin 1) from v) := by
  set P : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hPt : P t = t := projIcc_val zero_le_one t
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc one_pos t t.2)
  have hP : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) t :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) t t.2).mdifferentiableWithinAt
      one_ne_zero
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1) t).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ)) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ))
    (g := (Subtype.val : unitInterval → ℝ)) (f := P) (s := Icc 0 1) (t : ℝ)
    (hPt.symm ▸ hv) hP hu
  have hid : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (Subtype.val ∘ P) (Icc 0 1) (t : ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderivWithin_eq_fderivWithin]
    have heq : EqOn (Subtype.val ∘ P) id (Icc (0 : ℝ) 1) := fun r hr =>
      congrArg Subtype.val (projIcc_of_mem zero_le_one hr)
    rw [fderivWithin_congr heq (heq t.2)]
    exact fderivWithin_id (uniqueDiffOn_Icc one_pos t t.2)
  rw [hid, hPt] at hcomp
  set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t
  set a : EuclideanSpace ℝ (Fin 1) :=
    mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (t : ℝ) (1 : ℝ)
  set v' : EuclideanSpace ℝ (Fin 1) := v
  have ha : D a = 1 := (DFunLike.congr_fun hcomp (1 : ℝ)).symm
  have hb : D v' = 1 := hv1
  have hsurj : Function.Surjective (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ) := fun r =>
    ⟨r • v', by simp [hb]⟩
  have hinj : Function.Injective (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mpr hsurj
  exact hinj (ha.trans hb.symm)

theorem hasDerivWithinAt_side (p : c.total) (b : B) (t : unitInterval)
    (h : c.side (b, t) ∈ (extChartAt (cobordismModel (k + 1)) p).source) :
    HasDerivWithinAt
      (fun r : ℝ => extChartAt (cobordismModel (k + 1)) p
        (c.side (b, projIcc (0 : ℝ) 1 zero_le_one r)))
      (F.chartField p (extChartAt (cobordismModel (k + 1)) p (c.side (b, t)))) (Icc 0 1) t := by
  set I := cobordismModel (k + 1)
  set P : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hPt : P t = t := projIcc_val zero_le_one t
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc one_pos t t.2)
  have hP : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) t :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) t t.2).mdifferentiableWithinAt
      one_ne_zero
  obtain ⟨v, hv1, hfield⟩ := F.side b t
  have hw : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) (t : ℝ) (1 : ℝ) =
      (show EuclideanSpace ℝ (Fin 1) from v) := mfderivWithin_projIcc_one t v hv1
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
  unfold chartField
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
          (F.field (c.side (b, t)))) := by
    rintro s rfl
    rw [hfield]
  exact key (P t) hPt

theorem face_nonneg (p : c.total) {z : cobordismSpace (k + 1)}
    (hz : z ∈ (extChartAt (cobordismModel (k + 1)) p).target) {σ : ℝ}
    (hσ : σ = 1 ∧ F.toFun ((extChartAt (cobordismModel (k + 1)) p).symm z) < 1 ∨
      σ = -1 ∧ 0 < F.toFun ((extChartAt (cobordismModel (k + 1)) p).symm z))
    {i : Fin 2} (hi : faceCoordinate k i z = 0) :
    0 ≤ σ * faceCoordinate k i (F.chartField p z) := by
  set I := cobordismModel (k + 1) with hI
  set φ := extChartAt I p with hφ
  set x := φ.symm z with hx
  set ℓ := faceCoordinate k
  set ν := faceVector k
  have hrange : range I = {w | ∀ j, 0 ≤ ℓ j w} := range_cobordismModel k
  have hzr : z ∈ range I := extChartAt_target_subset_range p hz
  have hz0 : ∀ j, 0 ≤ ℓ j z := by
    rw [hrange] at hzr
    exact hzr
  have hxs : x ∈ φ.source := φ.map_target hz
  have hxz : φ x = z := φ.right_inv hz
  have out : ∀ j, ∀ w, ℓ j w = 0 → w ∈ range I → w ∈ frontier (range I) := by
    intro j w hw hwr
    refine ⟨subset_closure hwr, fun hint => ?_⟩
    have hc : Continuous fun s : ℝ => w + s • ν j := by fun_prop
    have hn : {s : ℝ | w + s • ν j ∈ interior (range I)} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_interior.preimage hc).mem_nhds (by simpa using hint)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
    have hm : -(δ / 2) ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith
    have h₁ : w + (-(δ / 2)) • ν j ∈ range I := interior_subset (hball hm)
    rw [hrange] at h₁
    have h₂ := h₁ j
    rw [map_add, map_smul, hw, faceCoordinate_faceVector, ite_eq_left rfl, smul_eq_mul,
      mul_one, zero_add] at h₂
    linarith
  have boundary : ∀ w ∈ φ.target, ∀ j, ℓ j w = 0 → φ.symm w ∈ I.boundary c.total := by
    intro w hw j hj
    have hs : φ.symm w ∈ (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
        (EuclideanHalfSpace 1)) p).source := by
      rw [← extChartAt_source I]
      exact φ.map_target hw
    refine (I.isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ p) hs).mpr ?_
    change φ (φ.symm w) ∈ frontier φ.target
    rw [φ.right_inv hw]
    refine ⟨subset_closure hw, fun hint => (out j w hj (extChartAt_target_subset_range p hw)).2
      (interior_mono (extChartAt_target_subset_range p) hint)⟩
  have hxb : x ∈ range c.lower ∪ range c.side ∪ range c.upper := by
    rw [← c.boundary_total]
    exact boundary z hz i hi
  have hσ0 : σ = 1 ∨ σ = -1 := hσ.imp And.left And.left
  by_cases hside : x ∈ range c.side
  · obtain ⟨⟨b, t⟩, hbt⟩ := hside
    have hfx : F.toFun x = t := hbt ▸ F.apply_side b t
    have hxs' : c.side (b, t) ∈ φ.source := hbt.symm ▸ hxs
    have hd := F.hasDerivWithinAt_side p b t hxs'
    rw [hbt, ← hφ, hxz] at hd
    have hd' := (ℓ i).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hd
    set γ : ℝ → cobordismSpace (k + 1) := fun r =>
      φ (c.side (b, projIcc (0 : ℝ) 1 zero_le_one r))
    have hγt : γ t = z := by
      change φ (c.side (b, projIcc (0 : ℝ) 1 zero_le_one t)) = z
      rw [projIcc_val, hbt, hxz]
    have hev : ∀ᶠ r in 𝓝 (t : ℝ), 0 ≤ ℓ i (γ r) := by
      have hc : Continuous fun r => c.side (b, projIcc (0 : ℝ) 1 zero_le_one r) :=
        c.side_isSmoothEmbedding.isEmbedding.continuous.comp
          (continuous_const.prodMk continuous_projIcc)
      have hn : ∀ᶠ r in 𝓝 (t : ℝ), c.side (b, projIcc (0 : ℝ) 1 zero_le_one r) ∈ φ.source := by
        refine hc.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds ?_)
        rw [projIcc_val]
        exact hxs'
      filter_upwards [hn] with r hr
      have h₁ : γ r ∈ range I := extChartAt_target_subset_range p (φ.map_source hr)
      rw [hrange] at h₁
      exact h₁ i
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd'
    have h0 : (ℓ i ∘ γ) t = 0 := by
      rw [comp_apply, hγt]
      exact hi
    rcases hσ with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
    · have ht1 : (t : ℝ) < 1 := hfx ▸ hlt
      have hsub : Ioc (t : ℝ) 1 ⊆ Icc (0 : ℝ) 1 \ {(t : ℝ)} := fun r hr =>
        ⟨⟨t.2.1.trans hr.1.le, hr.2⟩, ne_of_gt hr.1⟩
      have : (𝓝[Ioc (t : ℝ) 1] (t : ℝ)).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT ht1]
        infer_instance
      rw [one_mul]
      refine ge_of_tendsto (hslope.mono_left (nhdsWithin_mono _ hsub)) ?_
      filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with r hr hr0
      rw [slope_def_field, h0, sub_zero]
      exact div_nonneg hr0 (sub_nonneg.mpr hr.1.le)
    · have ht0 : (0 : ℝ) < t := hfx ▸ hgt
      have hsub : Ico (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 \ {(t : ℝ)} := fun r hr =>
        ⟨⟨hr.1, hr.2.le.trans t.2.2⟩, ne_of_lt hr.2⟩
      have : (𝓝[Ico (0 : ℝ) t] (t : ℝ)).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht0]
        infer_instance
      have h : ℓ i (F.chartField p z) ≤ 0 := by
        refine le_of_tendsto (hslope.mono_left (nhdsWithin_mono _ hsub)) ?_
        filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with r hr hr0
        rw [slope_def_field, h0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos hr0 (sub_nonpos.mpr hr.2.le)
      linarith
  obtain ⟨P, hPx, hPc, hPval, hPcover⟩ : ∃ P : Set c.total, x ∈ P ∧
      (∀ y ∈ P, F.toFun y = F.toFun x) ∧ (∀ y, 0 ≤ σ * (F.toFun y - F.toFun x)) ∧
      (∀ᶠ y in 𝓝 x, y ∈ I.boundary c.total → y ∈ P) := by
    have hncs : ∀ᶠ y in 𝓝 x, y ∉ range c.side := by
      have hc : IsClosed (range c.side) :=
        (isCompact_range c.side_isSmoothEmbedding.isEmbedding.continuous).isClosed
      exact hc.isOpen_compl.mem_nhds hside
    have hf : Continuous F.toFun := F.contMDiff.continuous
    rcases hσ with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
    · have hx0 : x ∈ range c.lower := by
        rcases hxb with (h | h) | h
        · exact h
        · exact (hside h).elim
        · exact absurd ((F.eq_one_iff x).mpr h) hlt.ne
      have h0 : F.toFun x = 0 := (F.eq_zero_iff x).mpr hx0
      refine ⟨range c.lower, hx0, fun y hy => ?_, fun y => ?_, ?_⟩
      · rw [h0]
        exact (F.eq_zero_iff y).mpr hy
      · rw [h0, sub_zero, one_mul]
        exact (F.mem_Icc y).1
      filter_upwards [hncs, hf.continuousAt.eventually_lt_const hlt] with y hy hy1 hyb
      rw [c.boundary_total] at hyb
      rcases hyb with (h | h) | h
      · exact h
      · exact (hy h).elim
      · exact absurd ((F.eq_one_iff y).mpr h) hy1.ne
    · have hx1 : x ∈ range c.upper := by
        rcases hxb with (h | h) | h
        · exact absurd ((F.eq_zero_iff x).mpr h) hgt.ne'
        · exact (hside h).elim
        · exact h
      have h1 : F.toFun x = 1 := (F.eq_one_iff x).mpr hx1
      refine ⟨range c.upper, hx1, fun y hy => ?_, fun y => ?_, ?_⟩
      · rw [h1]
        exact (F.eq_one_iff y).mpr hy
      · rw [h1]
        linarith [(F.mem_Icc y).2]
      filter_upwards [hncs, hf.continuousAt.eventually_const_lt hgt] with y hy hy0 hyb
      rw [c.boundary_total] at hyb
      rcases hyb with (h | h) | h
      · exact absurd ((F.eq_zero_iff y).mpr h) hy0.ne'
      · exact (hy h).elim
      · exact h
  set G := F.toFun ∘ φ.symm
  set D := fderivWithin ℝ G (range I) z
  have hG : HasFDerivWithinAt G D (range I) z := by
    have h := (F.contDiffOn_value p z hz).differentiableWithinAt (by simp)
    exact (h.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hz)).hasFDerivWithinAt
  have hGz : G z = F.toFun x := rfl
  have near : ∀ u : cobordismSpace (k + 1), (∀ j, ℓ j z = 0 → 0 ≤ ℓ j u) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), z + s • u ∈ φ.target := by
    intro u hu
    have hc : Tendsto (fun s : ℝ => z + s • u) (𝓝[>] 0) (𝓝 z) := by
      have h : Continuous fun s : ℝ => z + s • u := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), z + s • u ∈ range I := by
      have hj : ∀ j, ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ ℓ j (z + s • u) := by
        intro j
        rcases (hz0 j).eq_or_lt with h | h
        · filter_upwards [self_mem_nhdsWithin] with s hs
          rw [map_add, map_smul, ← h, zero_add, smul_eq_mul]
          exact mul_nonneg (le_of_lt hs) (hu j h.symm)
        · have hpos := ((ℓ j).continuous.tendsto z).comp hc
          filter_upwards [hpos.eventually_const_lt h] with s hs using hs.le
      filter_upwards [eventually_all.mpr hj] with s hs
      rw [hrange]
      exact hs
    have h := tendsto_nhdsWithin_iff.mpr ⟨hc, hr⟩
    exact h.eventually (extChartAt_target_mem_nhdsWithin_of_mem hz)
  have line : ∀ u : cobordismSpace (k + 1), (∀ j, ℓ j z = 0 → 0 ≤ ℓ j u) →
      Tendsto (fun s : ℝ => s⁻¹ • (G (z + s • u) - G z)) (𝓝[>] 0) (𝓝 (D u)) := by
    intro u hu
    have hm : MapsTo (fun s : ℝ => z + s • u) ((fun s : ℝ => z + s • u) ⁻¹' range I ∩ Ioi 0)
        (range I) := fun s hs => hs.1
    have hl : HasDerivWithinAt (fun s : ℝ => z + s • u) u
        ((fun s : ℝ => z + s • u) ⁻¹' range I ∩ Ioi 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z).hasDerivWithinAt
    have hG' : HasFDerivWithinAt G D (range I) (z + (0 : ℝ) • u) := by simpa using hG
    have hc := hG'.comp_hasDerivWithinAt (0 : ℝ) hl hm
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hc
    have hmem : (fun s : ℝ => z + s • u) ⁻¹' range I ∩ Ioi 0 ∈ 𝓝[>] (0 : ℝ) := by
      refine inter_mem ?_ self_mem_nhdsWithin
      filter_upwards [near u hu] with s hs using extChartAt_target_subset_range p hs
    have he : 𝓝[((fun s : ℝ => z + s • u) ⁻¹' range I ∩ Ioi 0) \ {0}] (0 : ℝ) = 𝓝[>] 0 := by
      rw [sdiff_singleton_eq_self (fun h => lt_irrefl (0 : ℝ) h.2)]
      exact le_antisymm (nhdsWithin_mono _ inter_subset_right) (nhdsWithin_le_of_mem hmem)
    rw [he] at hs
    refine hs.congr fun s => ?_
    simp [slope_def_module]
  have hnear : ∀ u : cobordismSpace (k + 1), (∀ j, ℓ j z = 0 → 0 ≤ ℓ j u) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), φ.symm (z + s • u) ∈ I.boundary c.total → G (z + s • u) = G z := by
    intro u hu
    have hc : Tendsto (fun s : ℝ => φ.symm (z + s • u)) (𝓝[>] 0) (𝓝 x) := by
      have h₁ : Tendsto (fun s : ℝ => z + s • u) (𝓝[>] 0) (𝓝[φ.target] z) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, near u hu⟩
        have h : Continuous fun s : ℝ => z + s • u := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (continuousOn_extChartAt_symm p z hz).tendsto.comp h₁
    filter_upwards [hc.eventually hPcover] with s hs hb
    exact (hPc _ (hs hb)).trans hGz.symm
  have flat : ∀ j, ℓ j z = 0 → ∀ u, ℓ j u = 0 → D u = 0 := by
    intro j hj
    have cone : ∀ u, ℓ j u = 0 → (∀ m, ℓ m z = 0 → 0 ≤ ℓ m u) → D u = 0 := by
      intro u huj hu
      have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (G (z + s • u) - G z) = 0 := by
        filter_upwards [hnear u hu, near u hu] with s hs ht
        have hb : φ.symm (z + s • u) ∈ I.boundary c.total := by
          refine boundary _ ht j ?_
          rw [map_add, map_smul, hj, huj, smul_zero, add_zero]
        rw [hs hb, sub_self, smul_zero]
      exact tendsto_nhds_unique (line u hu) (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
    intro u hu
    set e := ∑ m ∈ Finset.univ.erase j, ν m with he
    set M := ∑ m, |ℓ m u| with hM
    have hej : ℓ j e = 0 := by
      rw [he, map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [faceCoordinate_faceVector, ite_eq_right (Finset.ne_of_mem_erase hm).symm]
    have hem : ∀ m, m ≠ j → ℓ m e = 1 := by
      intro m hm
      rw [he, map_sum]
      simp [ℓ, ν, faceCoordinate_faceVector, hm]
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h₁ : D (u + M • e) = 0 := by
      refine cone _ (by rw [map_add, map_smul, hu, hej, smul_zero, add_zero]) fun m _ => ?_
      rcases eq_or_ne m j with rfl | hm
      · rw [map_add, map_smul, hu, hej, smul_zero, add_zero]
      rw [map_add, map_smul, hem m hm, smul_eq_mul, mul_one]
      have : |ℓ m u| ≤ M :=
        Finset.single_le_sum (f := fun m => |ℓ m u|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
      linarith [neg_abs_le (ℓ m u)]
    have h₂ : D (M • e) = 0 := by
      refine cone _ (by rw [map_smul, hej, smul_zero]) fun m _ => ?_
      rcases eq_or_ne m j with rfl | hm
      · rw [map_smul, hej, smul_zero]
      rw [map_smul, hem m hm, smul_eq_mul, mul_one]
      exact hM0
    have h := map_add D u (M • e)
    rw [h₁, h₂, add_zero] at h
    exact h.symm
  have hDX : D (F.chartField p z) = 1 := F.fderivWithin_value_chartField p hz
  have only : ∀ j, ℓ j z = 0 → j = i := by
    intro j hj
    by_contra hne
    have hD : D (F.chartField p z) = 0 := by
      set X := F.chartField p z
      have h₁ : ℓ i (X - ℓ i X • ν i) = 0 := by
        rw [map_sub, map_smul, faceCoordinate_faceVector, ite_eq_left rfl, smul_eq_mul, mul_one,
          sub_self]
      have h₂ : ℓ j (ℓ i X • ν i) = 0 := by
        rw [map_smul, faceCoordinate_faceVector, ite_eq_right hne, smul_zero]
      have h := map_add D (X - ℓ i X • ν i) (ℓ i X • ν i)
      rwa [sub_add_cancel, flat i hi _ h₁, flat j hj _ h₂, add_zero] at h
    exact one_ne_zero (hDX.symm.trans hD)
  have hDi : D (F.chartField p z) = ℓ i (F.chartField p z) * D (ν i) := by
    set X := F.chartField p z
    have h₁ : ℓ i (X - ℓ i X • ν i) = 0 := by
      rw [map_sub, map_smul, faceCoordinate_faceVector, ite_eq_left rfl, smul_eq_mul, mul_one,
        sub_self]
    have h := map_add D (X - ℓ i X • ν i) (ℓ i X • ν i)
    rwa [sub_add_cancel, flat i hi _ h₁, zero_add, map_smul, smul_eq_mul] at h
  have hpos : 0 ≤ σ * D (ν i) := by
    have hu : ∀ j, ℓ j z = 0 → 0 ≤ ℓ j (ν i) := by
      intro j _
      rw [faceCoordinate_faceVector]
      split_ifs <;> norm_num
    refine ge_of_tendsto ((line (ν i) hu).const_mul σ) ?_
    filter_upwards [self_mem_nhdsWithin, near (ν i) hu] with s hs ht
    have h := hPval (φ.symm (z + s • ν i))
    have hs' : 0 ≤ s⁻¹ := inv_nonneg.mpr (le_of_lt hs)
    have h' : 0 ≤ σ * (G (z + s • ν i) - G z) := h
    rw [smul_eq_mul, mul_left_comm]
    exact mul_nonneg hs' h'
  have h1 : ℓ i (F.chartField p z) * D (ν i) = 1 := hDi ▸ hDX
  have hσσ : σ * σ = 1 := by
    rcases hσ0 with rfl | rfl <;> norm_num
  have h2 : (σ * ℓ i (F.chartField p z)) * (σ * D (ν i)) = 1 := by
    linear_combination (ℓ i (F.chartField p z) * D (ν i)) * hσσ + h1
  by_contra h
  have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp h)) hpos
  linarith

theorem exists_local_flow (p : c.total) {σ : ℝ}
    (hσ : σ = 1 ∧ F.toFun p < 1 ∨ σ = -1 ∧ 0 < F.toFun p) :
    ∃ U : Set c.total, IsOpen U ∧ p ∈ U ∧ ∃ ε > (0 : ℝ), ∃ Φ : c.total → ℝ → c.total,
      ContMDiffOn ((cobordismModel (k + 1)).prod 𝓘(ℝ)) (cobordismModel (k + 1)) ∞
        (fun z => Φ z.1 z.2) (U ×ˢ Icc 0 ε) ∧
      (∀ x ∈ U, Φ x 0 = x) ∧
      (∀ x ∈ U, IsMIntegralCurveOn (Φ x) (fun y => σ • F.field y) (Icc 0 ε)) ∧
      ∀ x ∈ U, ∀ t ∈ Icc 0 ε, F.toFun (Φ x t) = F.toFun x + σ * t := by
  set I := cobordismModel (k + 1) with hI
  set φ := extChartAt I p with hφ
  set z₀ := φ p
  set X := F.chartField p
  set ℓ := faceCoordinate k
  set ν := faceVector k
  set G := F.toFun ∘ φ.symm
  have hrange : range I = {w | 0 ≤ ℓ 0 w ∧ 0 ≤ ℓ 1 w} := by
    rw [range_cobordismModel]
    exact Set.ext fun w => Fin.forall_fin_two
  have hz₀t : z₀ ∈ φ.target := mem_extChartAt_target p
  have hz₀r : z₀ ∈ range I := extChartAt_target_subset_range p hz₀t
  have hGp : G z₀ = F.toFun p := congrArg F.toFun (extChartAt_to_inv p)
  obtain ⟨r, hr, hgood⟩ : ∃ r > 0, ∀ w ∈ ball z₀ r, w ∈ range I →
      w ∈ φ.target ∧ (σ = 1 → G w < 1) ∧ (σ = -1 → 0 < G w) := by
    have hc : Tendsto G (𝓝[range I] z₀) (𝓝 (F.toFun p)) := by
      rw [← hGp]
      exact ((F.contDiffOn_value p z₀ hz₀t).continuousWithinAt.mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin p)).tendsto
    have h₁ : ∀ᶠ w in 𝓝[range I] z₀, w ∈ φ.target := extChartAt_target_mem_nhdsWithin p
    have h₂ : ∀ᶠ w in 𝓝[range I] z₀, (σ = 1 → G w < 1) ∧ (σ = -1 → 0 < G w) := by
      rcases hσ with ⟨h, hlt⟩ | ⟨h, hgt⟩
      · filter_upwards [hc.eventually_lt_const hlt] with w hw
        exact ⟨fun _ => hw, fun h' => by linarith⟩
      · filter_upwards [hc.eventually_const_lt hgt] with w hw
        exact ⟨fun h' => by linarith, fun _ => hw⟩
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp (h₁.and h₂)
    exact ⟨r, hr, fun w hw hwr => h ⟨hw, hwr⟩⟩
  set χ : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hχ
  set h : cobordismSpace (k + 1) → cobordismSpace (k + 1) := fun w => χ w • X w
  have hout : ∀ w ∉ closedBall z₀ (r / 2), h w = 0 := by
    intro w hw
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hw))
    simp [h, this]
  have hh : ContDiffOn ℝ ∞ h {w | 0 ≤ ℓ 0 w ∧ 0 ≤ ℓ 1 w} := by
    rw [← hrange]
    intro w hw
    by_cases hwb : w ∈ ball z₀ r
    · have ht : φ.target ∈ 𝓝[range I] w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hwb),
          self_mem_nhdsWithin] with y hy hyr using (hgood y hy hyr).1
      exact χ.contDiff.contDiffWithinAt.smul
        ((F.contDiffOn_chartField p w (hgood w hwb hw).1).mono_of_mem_nhdsWithin ht)
    · have hw' : w ∉ closedBall z₀ (r / 2) := fun hc =>
        hwb (closedBall_subset_ball (by linarith) hc)
      have he : h =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with y hy using hout y hy
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨g, hg, heq⟩ := exists_contDiff_quadrant_extension (ℓ 0) (ℓ 1) (ν 0) (ν 1)
    (by simp [ℓ, ν, faceCoordinate_faceVector]) (by simp [ℓ, ν, faceCoordinate_faceVector])
    (by simp [ℓ, ν, faceCoordinate_faceVector]) h hh (isCompact_closedBall z₀ (r / 2)) hout
  set Xt : cobordismSpace (k + 1) → cobordismSpace (k + 1) := fun w => σ • (χ w • g w)
  have hXt : ContDiff ℝ ∞ Xt := (χ.contDiff.smul hg).const_smul σ
  have hXtc : HasCompactSupport Xt := by
    refine HasCompactSupport.intro (isCompact_closedBall z₀ (r / 2)) fun w hw => ?_
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hw))
    simp [Xt, this]
  obtain ⟨L, hL⟩ := hXt.lipschitzWith_of_hasCompactSupport hXtc (by simp)
  have hXtX : ∀ w ∈ closedBall z₀ (r / 4), w ∈ range I → Xt w = σ • X w := by
    intro w hw hwr
    have h1 : χ w = 1 := χ.one_of_mem_closedBall hw
    have h2 : g w = h w := heq (hrange ▸ hwr)
    simp [Xt, h, h1, h2]
  obtain ⟨ε, hε, W, Ψ, hWo, hz₀W, -, hΨ, hΨ0, hΨm, hΨd⟩ :=
    OAI.Analysis.ODE.SmoothFlow.exists_smooth_local_flow_global Xt hXt z₀
      (show (0 : ℝ) < r / 8 by linarith)
  set U := φ.source ∩ φ ⁻¹' W
  have hUo : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hWo
  have hTI : Icc (0 : ℝ) (ε / 2) ⊆ Ioo (-ε) ε := fun t ht =>
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hε) ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  have inv : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) (ε / 2), Ψ (φ x, t) ∈ range I := by
    intro x hx t ht
    have hxr : φ x ∈ range I := extChartAt_target_subset_range p (φ.map_source hx.1)
    have hmem : ∀ i, 0 ≤ ℓ i (Ψ (φ x, t)) := by
      refine mem_orthant_of_hasDerivWithinAt (ℓ := ℓ) (ν := ν) hL
        (γ := fun s => Ψ (φ x, s)) (T := ε / 2)
        (fun s hs => (hΨd _ hx.2 s (hTI hs)).hasDerivWithinAt) (fun i => ?_)
        (fun s hs i hi => ?_) t ht
      · change 0 ≤ ℓ i (Ψ (φ x, 0))
        rw [hΨ0 _ hx.2]
        rw [range_cobordismModel] at hxr
        exact hxr i
      set w := Ψ (φ x, s)
      set w' := w - ∑ j, min 0 (ℓ j w) • ν j
      have hℓ : ∀ j, ℓ j w' = ℓ j w - min 0 (ℓ j w) := by
        intro j
        simp only [w', map_sub, map_sum, map_smul, smul_eq_mul, ℓ, ν,
          faceCoordinate_faceVector, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      have hw'r : w' ∈ range I := by
        rw [range_cobordismModel]
        intro j
        change 0 ≤ ℓ j w'
        rw [hℓ]
        exact sub_nonneg.mpr (min_le_right _ _)
      have hwz : ‖w - z₀‖ < r / 8 := by
        have := hΨm (show (φ x, s) ∈ W ×ˢ Ioo (-ε) ε from ⟨hx.2, hTI hs⟩)
        rwa [mem_ball, dist_eq_norm] at this
      have hz0 : ∀ j, 0 ≤ ℓ j z₀ := by
        have h := hz₀r
        rw [range_cobordismModel] at h
        exact h
      have clip : ∀ a b : ℝ, 0 ≤ b → ‖a - min 0 a - b‖ ≤ ‖a - b‖ := by
        intro a b hb
        rcases le_total 0 a with ha | ha
        · rw [min_eq_left ha, sub_zero]
        · rw [min_eq_right ha, sub_self, zero_sub, norm_neg, Real.norm_of_nonneg hb,
            Real.norm_of_nonpos (by linarith)]
          linarith
      have hw'z : ‖w' - z₀‖ ≤ ‖w - z₀‖ := by
        have h₁ : ‖w'.1 - z₀.1‖ ≤ ‖w.1 - z₀.1‖ := by
          refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
          refine le_trans ?_ (norm_le_pi_norm (w.1 - z₀.1) j)
          by_cases hj : j = 0
          · subst hj
            have e : w'.1 0 = w.1 0 - min 0 (w.1 0) := hℓ 0
            rw [Pi.sub_apply, Pi.sub_apply, e]
            exact clip _ _ (hz0 0)
          · have e : w'.1 j = w.1 j := by
              simp [w', ν, faceVector, Fin.sum_univ_two, Prod.fst_sub, hj]
            rw [Pi.sub_apply, Pi.sub_apply, e]
        have h₂ : ‖w'.2 - z₀.2‖ ≤ ‖w.2 - z₀.2‖ := by
          have n : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = ‖y 0‖ := by
            intro y
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
          have e : w'.2 0 = w.2 0 - min 0 (w.2 0) := hℓ 1
          rw [n, n, PiLp.sub_apply, PiLp.sub_apply, e]
          exact clip _ _ (hz0 1)
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le_max h₁ h₂
      have hw'b : w' ∈ closedBall z₀ (r / 4) := by
        rw [mem_closedBall, dist_eq_norm]
        linarith
      have hw'g := hgood w' (closedBall_subset_ball (by linarith) hw'b) hw'r
      have hw'i : ℓ i w' = 0 := by
        rw [hℓ, min_eq_right (le_of_lt hi), sub_self]
      have hf := F.face_nonneg p hw'g.1 (σ := σ)
        (hσ.imp (fun h => ⟨h.1, hw'g.2.1 h.1⟩) fun h => ⟨h.1, hw'g.2.2 h.1⟩) hw'i
      change 0 ≤ ℓ i (Xt w')
      rw [hXtX w' hw'b hw'r, map_smul, smul_eq_mul]
      exact hf
    rw [range_cobordismModel]
    exact hmem
  have tgt : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) (ε / 2),
      Ψ (φ x, t) ∈ φ.target ∧ Ψ (φ x, t) ∈ closedBall z₀ (r / 4) := by
    intro x hx t ht
    have hb := hΨm (show (φ x, t) ∈ W ×ˢ Ioo (-ε) ε from ⟨hx.2, hTI ht⟩)
    exact ⟨(hgood _ (ball_subset_ball (by linarith) hb) (inv x hx t ht)).1,
      ball_subset_closedBall (ball_subset_ball (by linarith) hb)⟩
  set Φ : c.total → ℝ → c.total := fun x t => φ.symm (Ψ (φ x, t))
  have h0 : ∀ x ∈ U, Φ x 0 = x := by
    intro x hx
    change φ.symm (Ψ (φ x, 0)) = x
    rw [hΨ0 _ hx.2]
    exact φ.left_inv hx.1
  have hcurve : ∀ x ∈ U, IsMIntegralCurveOn (Φ x) (fun y => σ • F.field y)
      (Icc 0 (ε / 2)) := by
    intro x hx t ht
    set w := Ψ (φ x, t)
    have hwt := (tgt x hx t ht).1
    have hγ : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, cobordismSpace (k + 1)) (fun s => Ψ (φ x, s))
        (Icc 0 (ε / 2)) t (ContinuousLinearMap.toSpanSingleton ℝ (Xt w)) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr
        (hΨd _ hx.2 t (hTI ht)).hasDerivWithinAt.hasFDerivWithinAt
    have hsymm := (mdifferentiableWithinAt_extChartAt_symm (I := I) hwt).hasMFDerivWithinAt
    have hcomp := hsymm.comp t hγ
      (fun s hs => show s ∈ (fun s => Ψ (φ x, s)) ⁻¹' range I from inv x hx s hs)
    refine hcomp.congr_mfderiv ?_
    have hXw : Xt w = σ • X w := hXtX w (tgt x hx t ht).2 (inv x hx t ht)
    refine ContinuousLinearMap.ext_ring ?_
    change mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) I φ.symm (range I) w
      ((1 : ℝ) • Xt w) = (1 : ℝ) • (σ • F.field (φ.symm w))
    rw [one_smul, one_smul, hXw]
    exact ((mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) I φ.symm (range I) w).map_smul σ
      (X w)).trans (congrArg (σ • ·) (F.mfderivWithin_symm_chartField p hwt))
  refine ⟨U, hUo, ⟨mem_extChartAt_source p, hz₀W⟩, ε / 2, half_pos hε, Φ, ?_, h0, hcurve,
    fun x hx t ht => ?_⟩
  · have h₁ : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, cobordismSpace (k + 1) × ℝ) ∞
        (fun z : c.total × ℝ => (φ z.1, z.2)) (U ×ˢ Icc 0 (ε / 2)) := by
      have ha : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, cobordismSpace (k + 1)) ∞
          (fun z : c.total × ℝ => φ z.1) (U ×ˢ Icc 0 (ε / 2)) :=
        (contMDiffOn_extChartAt (I := I) (x := p)).comp contMDiffOn_fst fun z hz => by
          rw [mem_preimage, ← extChartAt_source I]
          exact hz.1.1
      exact ha.prodMk_space contMDiffOn_snd
    have h₂ := (contMDiffOn_iff_contDiffOn.mpr hΨ).comp h₁ fun z hz =>
      show (φ z.1, z.2) ∈ W ×ˢ Ioo (-ε) ε from ⟨hz.1.2, hTI hz.2⟩
    exact (contMDiffOn_extChartAt_symm p).comp h₂ fun z hz => (tgt z.1 hz.1 z.2 hz.2).1
  · have hd : ∀ s ∈ Icc (0 : ℝ) (ε / 2),
        HasDerivWithinAt (fun s => F.toFun (Φ x s) - σ * s) 0 (Icc 0 (ε / 2)) s := by
      intro s hs
      have hf : MDifferentiableAt I 𝓘(ℝ) F.toFun (Φ x s) :=
        (F.contMDiff _).mdifferentiableAt (by simp)
      have hc := hf.hasMFDerivAt.comp_hasMFDerivWithinAt s (hcurve x hx s hs)
      have hc' : HasFDerivWithinAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from F.toFun (Φ x s)))
          (show ℝ →L[ℝ] ℝ from (mfderiv I 𝓘(ℝ) F.toFun (Φ x s)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (σ • F.field (Φ x s)))) (Icc 0 (ε / 2)) s :=
        hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
      have h1 : (mfderiv I 𝓘(ℝ) F.toFun (Φ x s)) ((1 : ℝ) • (σ • F.field (Φ x s))) =
          (show ℝ from σ) := by
        rw [one_smul, map_smul]
        change σ * (show ℝ from mfderiv I 𝓘(ℝ) F.toFun (Φ x s) (F.field (Φ x s))) = σ
        rw [F.unit, mul_one]
      have h2 := (hc'.hasDerivWithinAt.congr_deriv h1).sub
        ((hasDerivWithinAt_id s (Icc 0 (ε / 2))).const_mul σ)
      rwa [mul_one, sub_self] at h2
    have h := (convex_Icc (0 : ℝ) (ε / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (C := 0) (fun _ _ => by simp) ⟨le_rfl, by linarith⟩ ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    rw [h0 x hx, mul_zero, sub_zero] at h
    linarith

theorem exists_local_representation (p : c.total) :
    ∃ U : Set c.total, IsOpen U ∧ p ∈ U ∧
      U ⊆ (extChartAt (cobordismModel (k + 1)) p).source ∧
      ∃ ε > (0 : ℝ), ∃ W : Set (cobordismSpace (k + 1)), IsOpen W ∧
      ∃ Ψ : cobordismSpace (k + 1) × ℝ → cobordismSpace (k + 1),
        ContDiffOn ℝ ∞ Ψ (W ×ˢ Ioo (-ε) ε) ∧
        MapsTo (extChartAt (cobordismModel (k + 1)) p) U W ∧
        ∀ γ : ℝ → c.total, ∀ a b : ℝ, -ε < a → a ≤ 0 → 0 ≤ b → b < ε →
          IsMIntegralCurveOn γ F.field (Icc a b) → γ 0 ∈ U → ∀ t ∈ Icc a b,
            γ t ∈ (extChartAt (cobordismModel (k + 1)) p).source ∧
              extChartAt (cobordismModel (k + 1)) p (γ t) =
                Ψ (extChartAt (cobordismModel (k + 1)) p (γ 0), t) := by
  set I := cobordismModel (k + 1) with hI
  set φ := extChartAt I p with hφ
  set z₀ := φ p
  set X := F.chartField p
  set ℓ := faceCoordinate k
  set ν := faceVector k
  have hrange : range I = {w | 0 ≤ ℓ 0 w ∧ 0 ≤ ℓ 1 w} := by
    rw [range_cobordismModel]
    exact Set.ext fun w => Fin.forall_fin_two
  have hz₀t : z₀ ∈ φ.target := mem_extChartAt_target p
  obtain ⟨r, hr, hgood⟩ : ∃ r > 0, ∀ w ∈ ball z₀ r, w ∈ range I → w ∈ φ.target := by
    have h : ∀ᶠ w in 𝓝[range I] z₀, w ∈ φ.target := extChartAt_target_mem_nhdsWithin p
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp h
    exact ⟨r, hr, fun w hw hwr => h ⟨hw, hwr⟩⟩
  set χ : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hχ
  set h : cobordismSpace (k + 1) → cobordismSpace (k + 1) := fun w => χ w • X w
  have hout : ∀ w ∉ closedBall z₀ (r / 2), h w = 0 := by
    intro w hw
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hw))
    simp [h, this]
  have hh : ContDiffOn ℝ ∞ h {w | 0 ≤ ℓ 0 w ∧ 0 ≤ ℓ 1 w} := by
    rw [← hrange]
    intro w hw
    by_cases hwb : w ∈ ball z₀ r
    · have ht : φ.target ∈ 𝓝[range I] w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hwb),
          self_mem_nhdsWithin] with y hy hyr using hgood y hy hyr
      exact χ.contDiff.contDiffWithinAt.smul
        ((F.contDiffOn_chartField p w (hgood w hwb hw)).mono_of_mem_nhdsWithin ht)
    · have hw' : w ∉ closedBall z₀ (r / 2) := fun hc =>
        hwb (closedBall_subset_ball (by linarith) hc)
      have he : h =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with y hy using hout y hy
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨g, hg, heq⟩ := exists_contDiff_quadrant_extension (ℓ 0) (ℓ 1) (ν 0) (ν 1)
    (by simp [ℓ, ν, faceCoordinate_faceVector]) (by simp [ℓ, ν, faceCoordinate_faceVector])
    (by simp [ℓ, ν, faceCoordinate_faceVector]) h hh (isCompact_closedBall z₀ (r / 2)) hout
  set Xt : cobordismSpace (k + 1) → cobordismSpace (k + 1) := fun w => χ w • g w
  have hXt : ContDiff ℝ ∞ Xt := χ.contDiff.smul hg
  have hXtc : HasCompactSupport Xt := by
    refine HasCompactSupport.intro (isCompact_closedBall z₀ (r / 2)) fun w hw => ?_
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hw))
    simp [Xt, this]
  obtain ⟨L, hL⟩ := hXt.lipschitzWith_of_hasCompactSupport hXtc (by simp)
  obtain ⟨M, hM⟩ := hXtc.exists_bound_of_continuous hXt.continuous
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM z₀)
  have hXtX : ∀ w ∈ closedBall z₀ (r / 4), w ∈ range I → Xt w = X w := by
    intro w hw hwr
    have h1 : χ w = 1 := χ.one_of_mem_closedBall hw
    have h2 : g w = h w := heq (hrange ▸ hwr)
    simp [Xt, h, h1, h2]
  obtain ⟨ε₀, hε₀, W, Ψ, hWo, hz₀W, -, hΨ, hΨ0, -, hΨd⟩ :=
    OAI.Analysis.ODE.SmoothFlow.exists_smooth_local_flow_global Xt hXt z₀
      (show (0 : ℝ) < r / 8 by linarith)
  set W' := W ∩ ball z₀ (r / 16)
  set U := φ.source ∩ φ ⁻¹' W'
  have hUo : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      (hWo.inter isOpen_ball)
  set ε := min ε₀ (r / (64 * (M + 1)))
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hMε : M * ε ≤ r / 64 := by
    have h₁ : ε ≤ r / (64 * (M + 1)) := min_le_right _ _
    have h₂ : (M + 1) * (r / (64 * (M + 1))) = r / 64 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ M + 1 by linarith)]
  refine ⟨U, hUo, ⟨mem_extChartAt_source p, hz₀W, mem_ball_self (by linarith)⟩,
    inter_subset_left, ε, hε, W', hWo.inter isOpen_ball, Ψ,
    hΨ.mono (prod_mono inter_subset_left
      (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))),
    fun x hx => hx.2, ?_⟩
  set K := φ.symm '' (closedBall z₀ (r / 8) ∩ range I)
  have hKt : closedBall z₀ (r / 8) ∩ range I ⊆ φ.target := fun w hw =>
    hgood w (closedBall_subset_ball (by linarith) hw.1) hw.2
  have hKc : IsCompact K := by
    refine ((isCompact_closedBall _ _).inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono hKt)
  have hK : ∀ y, y ∈ K ↔ y ∈ φ.source ∧ φ y ∈ closedBall z₀ (r / 8) := by
    intro y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨φ.map_target (hKt hw), by rw [φ.right_inv (hKt hw)]; exact hw.1⟩
    · rintro ⟨hy, hyb⟩
      exact ⟨φ y, ⟨hyb, extChartAt_target_subset_range p (φ.map_source hy)⟩, φ.left_inv hy⟩
  have key : ∀ (σ : ℝ), |σ| = 1 → ∀ γ : ℝ → c.total, ∀ b : ℝ, 0 ≤ b → b < ε →
      IsMIntegralCurveOn γ (fun y => σ • F.field y) (Icc 0 b) → γ 0 ∈ U → ∀ t ∈ Icc 0 b,
        γ t ∈ φ.source ∧ φ (γ t) ∈ range I ∧ φ (γ t) ∈ closedBall z₀ (r / 4) ∧
          HasDerivWithinAt (fun s => (show cobordismSpace (k + 1) from φ (γ s)))
            (σ • Xt (φ (γ t))) (Icc 0 b) t := by
    intro σ hσ γ b hb0 hbε hγ hγU
    have hγc : ContinuousOn γ (Icc 0 b) := fun t ht => (hγ t ht).1
    have deriv : ∀ T ≤ b, (∀ s ∈ Icc 0 T, γ s ∈ K) → ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun s => (show cobordismSpace (k + 1) from φ (γ s)))
          (σ • Xt (φ (γ t))) (Icc 0 T) t := by
      intro T hT hgood' t ht
      have htK := (hK _).mp (hgood' t ht)
      have hsub : Icc (0 : ℝ) T ⊆ Icc 0 b := Icc_subset_Icc_right hT
      have hcur := (hγ t (hsub ht)).mono hsub
      have hchart : MDifferentiableAt I 𝓘(ℝ, cobordismSpace (k + 1)) φ (γ t) := by
        refine mdifferentiableAt_extChartAt ?_
        rw [← extChartAt_source I]
        exact htK.1
      have hcomp := hchart.hasMFDerivAt.comp_hasMFDerivWithinAt t hcur
      have hfd : HasFDerivWithinAt (𝕜 := ℝ)
          (fun s : ℝ => (show cobordismSpace (k + 1) from φ (γ s)))
          (show ℝ →L[ℝ] cobordismSpace (k + 1) from
            (mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) φ (γ t)).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight (σ • F.field (γ t)))) (Icc 0 T) t :=
        hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hcomp
      refine hfd.hasDerivWithinAt.congr_deriv ?_
      have hXw : Xt (φ (γ t)) = X (φ (γ t)) :=
        hXtX _ (closedBall_subset_closedBall (by linarith) htK.2)
          (extChartAt_target_subset_range p (φ.map_source htK.1))
      have hX : X (φ (γ t)) = (show cobordismSpace (k + 1) from
          mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) φ (γ t) (F.field (γ t))) := by
        change F.chartField p (φ (γ t)) = _
        unfold chartField
        rw [← hφ, φ.left_inv htK.1]
      rw [hXw, hX]
      change mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) φ (γ t) ((1 : ℝ) • (σ • F.field (γ t))) = _
      rw [one_smul]
      exact (mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) φ (γ t)).map_smul σ (F.field (γ t))
    have small : ∀ T ∈ Icc 0 b, (∀ s ∈ Icc 0 T, γ s ∈ K) →
        ∀ t ∈ Icc 0 T, φ (γ t) ∈ ball z₀ (r / 8) ∧ φ (γ t) ∈ closedBall z₀ (r / 8) := by
      intro T hT hg t ht
      have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (deriv T hT.2 hg) (C := M)
        (fun s _ => by
          rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
          exact hM _)
        (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.1⟩) ht
      rw [sub_zero, Real.norm_of_nonneg ht.1] at h
      have h₁ : M * t ≤ r / 64 :=
        le_trans (mul_le_mul_of_nonneg_left
          (le_of_lt (lt_of_le_of_lt (ht.2.trans hT.2) hbε)) hM0) hMε
      have h₂ : dist (show cobordismSpace (k + 1) from φ (γ 0)) z₀ < r / 16 := hγU.2.2
      have h₃ : dist (show cobordismSpace (k + 1) from φ (γ t)) z₀ < r / 8 := by
        have h₄ := dist_triangle (show cobordismSpace (k + 1) from φ (γ t)) (φ (γ 0)) z₀
        have h₅ : dist (show cobordismSpace (k + 1) from φ (γ t)) (φ (γ 0)) ≤ r / 64 := by
          rw [dist_eq_norm]
          exact h.trans h₁
        linarith
      exact ⟨h₃, ball_subset_closedBall h₃⟩
    have h0K : γ 0 ∈ K := by
      refine (hK _).mpr ⟨hγU.1, ?_⟩
      exact ball_subset_closedBall (ball_subset_ball (by linarith) hγU.2.2)
    have all : Icc 0 b ⊆ {t | ∀ s ∈ Icc 0 t, γ s ∈ K} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (fun s hs => ?_) ?_
      · rw [inter_comm]
        refine isClosed_of_closure_subset fun t ht => ?_
        have htb : t ∈ Icc 0 b := closure_minimal inter_subset_left isClosed_Icc ht
        refine ⟨htb, fun s hs => ?_⟩
        have hcl : IsClosed (Icc 0 b ∩ γ ⁻¹' K) :=
          hγc.preimage_isClosed_of_isClosed isClosed_Icc hKc.isClosed
        rcases hs.2.eq_or_lt with rfl | hlt
        · have : s ∈ closure (Icc 0 b ∩ γ ⁻¹' K) := by
            refine closure_mono (fun u hu => ?_) ht
            exact ⟨hu.1, hu.2 u ⟨hu.1.1, le_rfl⟩⟩
          rw [hcl.closure_eq] at this
          exact this.2
        · obtain ⟨u, hu, hsu⟩ :=
            (mem_closure_iff_nhds.mp ht (Ioi s) (Ioi_mem_nhds hlt))
          exact hsu.2 s ⟨hs.1, le_of_lt hu⟩
      · rw [le_antisymm hs.2 hs.1]
        exact h0K
      · rintro t ⟨htg, ht0, htb⟩
        have htI : t ∈ Icc 0 b := ⟨ht0, htb.le⟩
        have htball := (small t htI htg t ⟨ht0, le_rfl⟩).1
        have htK := (hK _).mp (htg t ⟨ht0, le_rfl⟩)
        have hcont : ContinuousWithinAt γ (Icc t b) t :=
          (hγc t htI).mono (Icc_subset_Icc_left ht0)
        have hev : ∀ᶠ u in 𝓝[Icc t b] t, γ u ∈ K := by
          have h₁ : ∀ᶠ u in 𝓝[Icc t b] t, γ u ∈ φ.source :=
            hcont ((isOpen_extChartAt_source p).mem_nhds htK.1)
          have h₂ : Tendsto (fun u => (show cobordismSpace (k + 1) from φ (γ u)))
              (𝓝[Icc t b] t) (𝓝 (φ (γ t))) :=
            ((continuousAt_extChartAt' htK.1).comp_continuousWithinAt hcont).tendsto
          filter_upwards [h₁, h₂.eventually (isOpen_ball.mem_nhds htball)] with u hu hub
          exact (hK _).mpr ⟨hu, ball_subset_closedBall hub⟩
        rw [nhdsWithin_Icc_eq_nhdsGE htb] at hev
        obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hev
        refine mem_of_superset (Ioc_mem_nhdsGT hu) fun v hv s hs => ?_
        rcases le_total s t with h | h
        · exact htg s ⟨hs.1, h⟩
        · exact hsub ⟨h, hs.2.trans hv.2⟩
    have hgood' : ∀ s ∈ Icc 0 b, γ s ∈ K := fun s hs => all hs s ⟨hs.1, le_rfl⟩
    intro t ht
    have htK := (hK _).mp (hgood' t ht)
    exact ⟨htK.1, extChartAt_target_subset_range p (φ.map_source htK.1),
      closedBall_subset_closedBall (by linarith) htK.2, deriv b le_rfl hgood' t ht⟩
  intro γ a b ha ha0 hb0 hbε hγ hγU
  have side : ∀ (σ : ℝ), |σ| = 1 → ∀ δ : ℝ → c.total, ∀ b : ℝ, 0 ≤ b → b < ε →
      IsMIntegralCurveOn δ (fun y => σ • F.field y) (Icc 0 b) → δ 0 = γ 0 → ∀ t ∈ Icc 0 b,
        δ t ∈ φ.source ∧ φ (δ t) = Ψ (φ (γ 0), σ * t) := by
    intro σ hσ δ b hb0 hbε hδ hδ0 t ht
    have hk := key σ hσ δ b hb0 hbε hδ (hδ0 ▸ hγU)
    refine ⟨(hk t ht).1, ?_⟩
    have hbε₀ : b < ε₀ := lt_of_lt_of_le hbε (min_le_left _ _)
    have hmaps : ∀ s ∈ Icc (0 : ℝ) b, σ * s ∈ Ioo (-ε₀) ε₀ := by
      intro s hs
      have h : |σ * s| < ε₀ := by
        rw [abs_mul, hσ, one_mul, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt hs.2 hbε₀
      exact abs_lt.mp h
    have hΨs : ∀ s ∈ Icc (0 : ℝ) b, HasDerivAt (fun s => Ψ (φ (γ 0), σ * s))
        (σ • Xt (Ψ (φ (γ 0), σ * s))) s := by
      intro s hs
      have h₁ := hΨd (φ (γ 0)) hγU.2.1 (σ * s) (hmaps s hs)
      have h₂ : HasDerivAt (fun s : ℝ => σ * s) σ s := by
        simpa using (hasDerivAt_id s).const_mul σ
      exact HasDerivAt.scomp s h₁ h₂
    have hLσ : ∀ s ∈ Ico (0 : ℝ) b,
        LipschitzOnWith L (fun w => σ • Xt w) univ := by
      intro s _
      refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
      rw [dist_smul₀, Real.norm_eq_abs, hσ, one_mul]
      exact hL.dist_le_mul x y
    have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ w => σ • Xt w)
      (s := fun _ => univ) (K := L) (a := 0) (b := b)
      (f := fun s => (show cobordismSpace (k + 1) from φ (δ s)))
      (g := fun s => Ψ (φ (γ 0), σ * s)) hLσ
      (fun s hs => (hk s hs).2.2.2.continuousWithinAt)
      (fun s hs => (hk s ⟨hs.1, hs.2.le⟩).2.2.2.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _)
      (fun s hs => (hΨs s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hΨs s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (by
        change φ (δ 0) = Ψ (φ (γ 0), σ * 0)
        rw [mul_zero, hΨ0 _ hγU.2.1, hδ0])
    exact huniq ht
  intro t ht
  rcases le_total 0 t with h | h
  · have hc : IsMIntegralCurveOn γ (fun y => (1 : ℝ) • F.field y) (Icc 0 b) := by
      simp only [one_smul]
      exact hγ.mono (Icc_subset_Icc_left ha0)
    have := side 1 abs_one γ b hb0 hbε hc rfl t ⟨h, ht.2⟩
    rwa [one_mul] at this
  · have hc : IsMIntegralCurveOn (fun s => γ (-s)) (fun y => (-1 : ℝ) • F.field y)
        (Icc 0 (-a)) := by
      have h₁ := (hγ.mono (Icc_subset_Icc_right hb0)).comp_mul (-1)
      have h₂ : {t : ℝ | t * -1 ∈ Icc a 0} = Icc 0 (-a) := by
        ext t
        change t * -1 ∈ Icc a 0 ↔ t ∈ Icc 0 (-a)
        rw [mul_neg_one, Set.mem_Icc, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
      have h₃ : (γ ∘ fun t => t * -1) = fun s => γ (-s) := by
        funext s
        simp
      rw [h₂, h₃] at h₁
      exact h₁
    have := side (-1) (by simp) (fun s => γ (-s)) (-a) (by linarith) (by linarith) hc
      (by rw [neg_zero]) (-t) ⟨by linarith, by linarith [ht.1]⟩
    rw [neg_neg, neg_one_mul, neg_neg] at this
    exact this

omit F in
theorem isMIntegralCurveOn_neg {v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    {γ : ℝ → c.total} {a b : ℝ} (h : IsMIntegralCurveOn γ v (Icc a b)) :
    IsMIntegralCurveOn (fun s => γ (-s)) (fun y => (-1 : ℝ) • v y) (Icc (-b) (-a)) := by
  have h₁ := h.comp_mul (-1)
  have h₂ : {t : ℝ | t * -1 ∈ Icc a b} = Icc (-b) (-a) := by
    ext t
    change t * -1 ∈ Icc a b ↔ t ∈ Icc (-b) (-a)
    rw [mul_neg_one, Set.mem_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have h₃ : (γ ∘ fun t => t * -1) = fun s => γ (-s) := by
    funext s
    simp
  rw [h₂, h₃] at h₁
  exact h₁

omit F in
theorem isMIntegralCurveOn_shift {v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    {γ : ℝ → c.total} {a b : ℝ} (h : IsMIntegralCurveOn γ v (Icc a b)) (t : ℝ) :
    IsMIntegralCurveOn (fun s => γ (s + t)) v (Icc (a - t) (b - t)) := by
  have h₁ := h.comp_add t
  have h₂ : {s : ℝ | s + t ∈ Icc a b} = Icc (a - t) (b - t) := by
    ext s
    change s + t ∈ Icc a b ↔ s ∈ Icc (a - t) (b - t)
    rw [Set.mem_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  rw [h₂] at h₁
  exact h₁

theorem eqOn_of_isMIntegralCurveOn {γ₁ γ₂ : ℝ → c.total} {a b t₀ : ℝ}
    (h₁ : IsMIntegralCurveOn γ₁ F.field (Icc a b))
    (h₂ : IsMIntegralCurveOn γ₂ F.field (Icc a b)) (ht₀ : t₀ ∈ Icc a b) (h : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Icc a b) := by
  have c₁ : ContinuousOn γ₁ (Icc a b) := fun t ht => (h₁ t ht).1
  have c₂ : ContinuousOn γ₂ (Icc a b) := fun t ht => (h₂ t ht).1
  have opens : ∀ t ∈ Icc a b, γ₁ t = γ₂ t → ∀ᶠ u in 𝓝[Icc a b] t, γ₁ u = γ₂ u := by
    intro t ht heq
    obtain ⟨U, -, hpU, -, ε, hε, W, -, Ψ, -, -, hrep⟩ := F.exists_local_representation (γ₁ t)
    set a' := max (a - t) (-(ε / 2)) with ha'
    set b' := min (b - t) (ε / 2) with hb'
    have ha0 : a' ≤ 0 := max_le (by linarith [ht.1]) (by linarith)
    have hb0 : 0 ≤ b' := le_min (by linarith [ht.2]) (by linarith)
    have haε : -ε < a' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbε : b' < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hsub : Icc a' b' ⊆ Icc (a - t) (b - t) :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have r₁ := hrep (fun s => γ₁ (s + t)) a' b' haε ha0 hb0 hbε
      ((isMIntegralCurveOn_shift h₁ t).mono hsub) (by rw [zero_add]; exact hpU)
    have r₂ := hrep (fun s => γ₂ (s + t)) a' b' haε ha0 hb0 hbε
      ((isMIntegralCurveOn_shift h₂ t).mono hsub) (by rw [zero_add, ← heq]; exact hpU)
    have hn : Icc a b ∩ Ioo (t - ε / 2) (t + ε / 2) ∈ 𝓝[Icc a b] t :=
      inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hn] with u hu
    have hmem : u - t ∈ Icc a' b' :=
      ⟨max_le (by linarith [hu.1.1]) (by linarith [hu.2.1]),
        le_min (by linarith [hu.1.2]) (by linarith [hu.2.2])⟩
    have e₁ := r₁ (u - t) hmem
    have e₂ := r₂ (u - t) hmem
    simp only [sub_add_cancel, zero_add] at e₁ e₂
    refine (extChartAt (cobordismModel (k + 1)) (γ₁ t)).injOn e₁.1 e₂.1 ?_
    rw [e₁.2, e₂.2, heq]
  have : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  set S : Set (Icc a b) := {t | γ₁ t = γ₂ t}
  have hcl : IsClosed S :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp c₁)
      (continuousOn_iff_continuous_domRestrict.mp c₂)
  have hop : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact preimage_mem_comap (opens t t.2 ht)
  have huniv : S = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨t₀, ht₀⟩, h⟩
  intro t ht
  exact (huniv.symm ▸ mem_univ (⟨t, ht⟩ : Icc a b) : (⟨t, ht⟩ : Icc a b) ∈ S)

theorem eqOn_of_isMIntegralCurveOn_smul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {γ₁ γ₂ : ℝ → c.total}
    {T : ℝ} (hT : 0 ≤ T)
    (h₁ : IsMIntegralCurveOn γ₁ (fun y => σ • F.field y) (Icc 0 T))
    (h₂ : IsMIntegralCurveOn γ₂ (fun y => σ • F.field y) (Icc 0 T)) (h : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  rcases hσ with rfl | rfl
  · simp only [one_smul] at h₁ h₂
    exact F.eqOn_of_isMIntegralCurveOn h₁ h₂ ⟨le_rfl, hT⟩ h
  have flip : ∀ γ : ℝ → c.total,
      IsMIntegralCurveOn γ (fun y => (-1 : ℝ) • F.field y) (Icc 0 T) →
        IsMIntegralCurveOn (fun s => γ (-s)) F.field (Icc (-T) 0) := by
    intro γ hγ
    have h := isMIntegralCurveOn_neg hγ
    simp only [smul_smul, neg_mul_neg, one_mul, one_smul, neg_zero] at h
    exact h
  have key := F.eqOn_of_isMIntegralCurveOn (flip γ₁ h₁) (flip γ₂ h₂) (t₀ := 0)
    ⟨neg_nonpos.mpr hT, le_rfl⟩ (by simpa only [neg_zero] using h)
  intro t ht
  have := key (show -t ∈ Icc (-T) 0 from ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩)
  simpa only [neg_neg] using this

theorem value_of_isMIntegralCurveOn {σ : ℝ} {γ : ℝ → c.total} {T : ℝ}
    (h : IsMIntegralCurveOn γ (fun y => σ • F.field y) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    F.toFun (γ t) = F.toFun (γ 0) + σ * t := by
  set I := cobordismModel (k + 1)
  have hd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => F.toFun (γ s) - σ * s) 0 (Icc 0 T) s := by
    intro s hs
    have hf : MDifferentiableAt I 𝓘(ℝ) F.toFun (γ s) :=
      (F.contMDiff _).mdifferentiableAt (by simp)
    have hc := hf.hasMFDerivAt.comp_hasMFDerivWithinAt s (h s hs)
    have hc' : HasFDerivWithinAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from F.toFun (γ s)))
        (show ℝ →L[ℝ] ℝ from (mfderiv I 𝓘(ℝ) F.toFun (γ s)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (σ • F.field (γ s)))) (Icc 0 T) s :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
    have h1 : (mfderiv I 𝓘(ℝ) F.toFun (γ s)) ((1 : ℝ) • (σ • F.field (γ s))) =
        (show ℝ from σ) := by
      rw [one_smul, map_smul]
      change σ * (show ℝ from mfderiv I 𝓘(ℝ) F.toFun (γ s) (F.field (γ s))) = σ
      rw [F.unit, mul_one]
    have h2 := (hc'.hasDerivWithinAt.congr_deriv h1).sub
      ((hasDerivWithinAt_id s (Icc 0 T)).const_mul σ)
    rwa [mul_one, sub_self] at h2
  have h' := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun _ _ => by simp) ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h'
  rw [mul_zero, sub_zero] at h'
  linarith

omit F in
theorem isMIntegralCurveOn_union {v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    {γ : ℝ → c.total} {a b d e : ℝ} (h₁ : IsMIntegralCurveOn γ v (Icc a d))
    (h₂ : IsMIntegralCurveOn γ v (Icc e b)) (hed : e < d) :
    IsMIntegralCurveOn γ v (Icc a b) := by
  intro t ht
  by_cases h : t < d
  · refine (h₁ t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with u hu hud using ⟨hu.1, le_of_lt hud⟩
  · have het : e < t := lt_of_lt_of_le hed (not_lt.mp h)
    refine (h₂ t ⟨het.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds het)]
      with u hu hue using ⟨le_of_lt hue, hu.2⟩

omit F in
theorem isMIntegralCurveOn_adjacent {v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    {γ : ℝ → c.total} {a b d : ℝ} (h₁ : IsMIntegralCurveOn γ v (Icc a d))
    (h₂ : IsMIntegralCurveOn γ v (Icc d b)) (had : a ≤ d) (hdb : d ≤ b) :
    IsMIntegralCurveOn γ v (Icc a b) := by
  intro t ht
  rcases lt_trichotomy t d with h | h | h
  · refine (h₁ t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with u hu hud using ⟨hu.1, le_of_lt hud⟩
  · subst h
    have h := (h₁ t ⟨had, le_rfl⟩).union (h₂ t ⟨le_rfl, hdb⟩)
    rwa [Icc_union_Icc_eq_Icc had hdb] at h
  · refine (h₂ t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with u hu hue using ⟨le_of_lt hue, hu.2⟩

omit F in
theorem isMIntegralCurveOn_congr {v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    {γ δ : ℝ → c.total} {s : Set ℝ} (h : IsMIntegralCurveOn γ v s) (he : EqOn δ γ s) :
    IsMIntegralCurveOn δ v s := by
  intro t ht
  have h₁ : δ =ᶠ[𝓝[s] t] γ := by
    filter_upwards [self_mem_nhdsWithin] with u hu using he hu
  have h₂ := (h t ht).congr_of_eventuallyEq h₁ (he ht)
  change HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) δ s t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (v (δ t)))
  rw [show δ t = γ t from he ht]
  exact h₂

theorem exists_isMIntegralCurveOn (x : c.total) {σ τ : ℝ}
    (hσ : σ = 1 ∧ τ = 1 - F.toFun x ∨ σ = -1 ∧ τ = F.toFun x) :
    ∃ γ : ℝ → c.total, γ 0 = x ∧ IsMIntegralCurveOn γ (fun y => σ • F.field y) (Icc 0 τ) := by
  set I := cobordismModel (k + 1)
  set v : Π y : c.total, TangentSpace I y := fun y => σ • F.field y with hv
  have hσ1 : σ = 1 ∨ σ = -1 := hσ.imp And.left And.left
  have hτ : 0 ≤ τ := by
    rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · linarith [(F.mem_Icc x).2]
    · exact (F.mem_Icc x).1
  set S := {T : ℝ | T ∈ Icc 0 τ ∧ ∃ γ : ℝ → c.total, γ 0 = x ∧ IsMIntegralCurveOn γ v (Icc 0 T)}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hτ⟩, fun _ => x, rfl, fun t ht => ?_⟩
    rw [Icc_self] at ht ⊢
    obtain rfl : t = 0 := ht
    refine ⟨continuousWithinAt_const, ?_⟩
    exact HasFDerivWithinAt.of_subsingleton (by
      exact (subsingleton_singleton.preimage (by
        intro a b h
        exact h)).anti inter_subset_left)
  have hSb : BddAbove S := ⟨τ, fun T hT => hT.1.2⟩
  set T₀ := sSup S
  have hT₀0 : 0 ≤ T₀ := le_csSup hSb h0S
  have hT₀τ : T₀ ≤ τ := csSup_le ⟨0, h0S⟩ fun T hT => hT.1.2
  have below : ∀ T, 0 ≤ T → T < T₀ →
      ∃ γ : ℝ → c.total, γ 0 = x ∧ IsMIntegralCurveOn γ v (Icc 0 T) := by
    intro T hT0 hT
    obtain ⟨T', hT', hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hT
    obtain ⟨γ, hγ0, hγ⟩ := hT'.2
    exact ⟨γ, hγ0, hγ.mono (Icc_subset_Icc_right hlt.le)⟩
  have mem : T₀ ∈ S := by
    rcases hT₀0.eq_or_lt with h | hpos
    · exact h ▸ h0S
    have half : ∀ t, 0 ≤ t → t < T₀ → (t + T₀) / 2 < T₀ ∧ t ≤ (t + T₀) / 2 ∧
        0 ≤ (t + T₀) / 2 := fun t ht0 ht =>
      ⟨by linarith, by linarith, by linarith⟩
    have choose_curve : ∀ T : ℝ, ∃ γ : ℝ → c.total, 0 ≤ T → T < T₀ →
        γ 0 = x ∧ IsMIntegralCurveOn γ v (Icc 0 T) := by
      intro T
      by_cases h : 0 ≤ T ∧ T < T₀
      · obtain ⟨γ, hγ⟩ := below T h.1 h.2
        exact ⟨γ, fun _ _ => hγ⟩
      · exact ⟨fun _ => x, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
    choose Γ₀ hΓ₀ using choose_curve
    set Γ : ℝ → c.total := fun t => Γ₀ ((t + T₀) / 2) t
    have agree : ∀ T, 0 ≤ T → T < T₀ → EqOn Γ (Γ₀ T) (Icc 0 T) := by
      intro T hT0 hT t ht
      have htT₀ : t < T₀ := lt_of_le_of_lt ht.2 hT
      obtain ⟨h1, h2, h3⟩ := half t ht.1 htT₀
      have a := hΓ₀ _ h3 h1
      have b := hΓ₀ T hT0 hT
      set m := min ((t + T₀) / 2) T
      have hm0 : 0 ≤ m := le_min h3 hT0
      have htm : t ∈ Icc 0 m := ⟨ht.1, le_min h2 ht.2⟩
      exact F.eqOn_of_isMIntegralCurveOn_smul hσ1 hm0
        (a.2.mono (Icc_subset_Icc_right (min_le_left _ _)))
        (b.2.mono (Icc_subset_Icc_right (min_le_right _ _))) (a.1.trans b.1.symm) htm
    have hΓ0 : Γ 0 = x := by
      obtain ⟨h1, h2, h3⟩ := half 0 le_rfl hpos
      exact (hΓ₀ _ h3 h1).1
    have hΓcur : ∀ T, 0 ≤ T → T < T₀ → IsMIntegralCurveOn Γ v (Icc 0 T) := fun T hT0 hT =>
      isMIntegralCurveOn_congr (hΓ₀ T hT0 hT).2 (agree T hT0 hT)
    set s : ℕ → ℝ := fun n => T₀ * (1 - 1 / (n + 2))
    have hs0 : ∀ n, 0 ≤ s n ∧ s n < T₀ := by
      intro n
      have h1 : (1 : ℝ) / (n + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h2 : (0 : ℝ) < 1 / (n + 2) := by positivity
      exact ⟨mul_nonneg hpos.le (by linarith),
        by nlinarith [mul_pos hpos h2]⟩
    have hsT : Tendsto s atTop (𝓝 T₀) := by
      have h : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h' := (h.const_sub 1).const_mul T₀
      rwa [sub_zero, mul_one] at h'
    obtain ⟨q, -, ψ, hψ, hq⟩ := isCompact_univ.tendsto_subseq (x := fun n => Γ (s n))
      fun _ => mem_univ _
    have hsψ : Tendsto (fun n => s (ψ n)) atTop (𝓝 T₀) := hsT.comp hψ.tendsto_atTop
    have hvalΓ : ∀ T, 0 ≤ T → T < T₀ → F.toFun (Γ T) = F.toFun x + σ * T := by
      intro T hT0 hT
      have h := F.value_of_isMIntegralCurveOn (hΓcur T hT0 hT) (t := T) ⟨hT0, le_rfl⟩
      rwa [hΓ0] at h
    have hvalq : F.toFun q = F.toFun x + σ * T₀ := by
      have h₁ : Tendsto (fun n => F.toFun (Γ (s (ψ n)))) atTop (𝓝 (F.toFun q)) :=
        (F.contMDiff.continuous.tendsto q).comp hq
      have h₂ : Tendsto (fun n => F.toFun (Γ (s (ψ n)))) atTop (𝓝 (F.toFun x + σ * T₀)) := by
        refine ((hsψ.const_mul σ).const_add (F.toFun x)).congr fun n => ?_
        exact (hvalΓ _ (hs0 _).1 (hs0 _).2).symm
      exact tendsto_nhds_unique h₁ h₂
    have hback : -σ = 1 ∧ F.toFun q < 1 ∨ -σ = -1 ∧ 0 < F.toFun q := by
      rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr ⟨rfl, by rw [hvalq]; linarith [(F.mem_Icc x).1]⟩
      · exact Or.inl ⟨neg_neg 1, by rw [hvalq]; linarith [(F.mem_Icc x).2]⟩
    obtain ⟨U, hUo, hqU, ε, hε, Φ, hΦ, hΦ0, hΦc, -⟩ := F.exists_local_flow q hback
    set e := min ε (T₀ / 2)
    have he : 0 < e := lt_min hε (by linarith)
    have hrev : ∀ s ∈ Ioc (0 : ℝ) e, Γ (T₀ - s) = Φ q s := by
      intro u hu'
      have hu : u ∈ Icc 0 e := ⟨hu'.1.le, hu'.2⟩
      have hupos : 0 < u := hu'.1
      · have huT : u ≤ T₀ / 2 := hu.2.trans (min_le_right _ _)
        have hlim₁ : Tendsto (fun n => Φ (Γ (s (ψ n))) u) atTop (𝓝 (Φ q u)) := by
          have hc : ContinuousOn (fun y => Φ y u) U := by
            have h := hΦ.continuousOn
            exact h.comp (continuousOn_id.prodMk continuousOn_const) fun y hy =>
              ⟨hy, hu.1, hu.2.trans (min_le_left _ _)⟩
          exact ((hc q hqU).continuousAt (hUo.mem_nhds hqU)).tendsto.comp hq
        have hev : ∀ᶠ n in atTop, Γ (s (ψ n)) ∈ U ∧ e < s (ψ n) := by
          refine (hq.eventually (hUo.mem_nhds hqU)).and (hsψ.eventually_const_lt ?_)
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have heqn : ∀ᶠ n in atTop, Φ (Γ (s (ψ n))) u = Γ (s (ψ n) - u) := by
          filter_upwards [hev] with n hn
          have hsn := hs0 (ψ n)
          have h₁ : IsMIntegralCurveOn (fun w => Φ (Γ (s (ψ n))) w)
              (fun y => (-σ) • F.field y) (Icc 0 e) :=
            (hΦc _ hn.1).mono (Icc_subset_Icc_right (min_le_left _ _))
          have h₂ : IsMIntegralCurveOn (fun w => Γ (s (ψ n) - w))
              (fun y => (-σ) • F.field y) (Icc 0 e) := by
            have a := isMIntegralCurveOn_neg (hΓcur _ hsn.1 hsn.2)
            have b := isMIntegralCurveOn_shift a (-(s (ψ n)))
            simp only [hv, smul_smul, neg_one_mul, neg_zero, sub_neg_eq_add, zero_add] at b
            have d : (fun w => Γ (-(w + -s (ψ n)))) = fun w => Γ (s (ψ n) - w) := by
              funext w
              congr 1
              ring
            rw [d, neg_add_cancel] at b
            exact b.mono (Icc_subset_Icc_right (le_of_lt hn.2))
          have hσ' : -σ = 1 ∨ -σ = -1 := by
            rcases hσ1 with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (neg_neg 1)
          exact F.eqOn_of_isMIntegralCurveOn_smul hσ' he.le h₁ h₂
            (by rw [hΦ0 _ hn.1, sub_zero]) ⟨hu.1, hu.2⟩
        have hlim₂ : Tendsto (fun n => Γ (s (ψ n) - u)) atTop (𝓝 (Γ (T₀ - u))) := by
          have hmem : T₀ - u ∈ Ioo 0 T₀ := ⟨by linarith, by linarith⟩
          have hcont : ContinuousAt Γ (T₀ - u) := by
            have hT : 0 ≤ T₀ - u / 2 ∧ T₀ - u / 2 < T₀ := ⟨by linarith, by linarith⟩
            have h := hΓcur _ hT.1 hT.2 (T₀ - u) ⟨hmem.1.le, by linarith⟩
            exact h.1.continuousAt (Icc_mem_nhds hmem.1 (by linarith))
          exact hcont.tendsto.comp (hsψ.sub_const u)
        exact tendsto_nhds_unique hlim₂ (hlim₁.congr' heqn)
    have hσ' : -σ = 1 ∨ -σ = -1 := by
      rcases hσ1 with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg 1)
    set γ : ℝ → c.total := fun t => if t < T₀ then Γ t else q
    have heT : e ≤ T₀ / 2 := min_le_right _ _
    have h₁ : IsMIntegralCurveOn γ v (Icc 0 (T₀ - e / 2)) :=
      isMIntegralCurveOn_congr (hΓcur (T₀ - e / 2) (by linarith) (by linarith)) fun u hu =>
        ite_eq_left (lt_of_le_of_lt hu.2 (by linarith : T₀ - e / 2 < T₀))
    have h₂ : IsMIntegralCurveOn γ v (Icc (T₀ - e) T₀) := by
      have a := isMIntegralCurveOn_neg
        ((hΦc q hqU).mono (Icc_subset_Icc_right (min_le_left ε (T₀ / 2))))
      have b := isMIntegralCurveOn_shift a (-T₀)
      simp only [smul_smul, neg_mul_neg, one_mul, neg_zero, sub_neg_eq_add, zero_add] at b
      rw [neg_add_eq_sub] at b
      have d : EqOn γ (fun s => Φ q (-(s + -T₀))) (Icc (T₀ - e) T₀) := by
        intro u hu
        have e₀ : -(u + -T₀) = T₀ - u := by ring
        change (if u < T₀ then Γ u else q) = Φ q (-(u + -T₀))
        rw [e₀]
        split_ifs with h
        · have h' := hrev (T₀ - u) ⟨by linarith, by linarith [hu.1]⟩
          rwa [sub_sub_cancel] at h'
        · obtain rfl : u = T₀ := le_antisymm hu.2 (not_lt.mp h)
          rw [sub_self, hΦ0 q hqU]
      exact isMIntegralCurveOn_congr b d
    refine ⟨⟨hT₀0, hT₀τ⟩, γ, ?_, isMIntegralCurveOn_union h₁ h₂ (by linarith)⟩
    exact (ite_eq_left hpos).trans hΓ0
  obtain ⟨-, γ, hγ0, hγ⟩ := mem
  rcases hT₀τ.eq_or_lt with h | hlt
  · exact ⟨γ, hγ0, h ▸ hγ⟩
  exfalso
  have hvaly : F.toFun (γ T₀) = F.toFun x + σ * T₀ := by
    have h := F.value_of_isMIntegralCurveOn hγ (t := T₀) ⟨hT₀0, le_rfl⟩
    rwa [hγ0] at h
  have hfor : σ = 1 ∧ F.toFun (γ T₀) < 1 ∨ σ = -1 ∧ 0 < F.toFun (γ T₀) := by
    rcases hσ with ⟨rfl, hτ'⟩ | ⟨rfl, hτ'⟩
    · exact Or.inl ⟨rfl, by rw [hvaly]; linarith⟩
    · exact Or.inr ⟨rfl, by rw [hvaly]; linarith⟩
  obtain ⟨U, -, hyU, ε, hε, Φ, -, hΦ0, hΦc, -⟩ := F.exists_local_flow (γ T₀) hfor
  set e := min ε (τ - T₀)
  have he : 0 < e := lt_min hε (by linarith)
  set γ₂ : ℝ → c.total := fun t => if t ≤ T₀ then γ t else Φ (γ T₀) (t - T₀)
  have h₁ : IsMIntegralCurveOn γ₂ v (Icc 0 T₀) :=
    isMIntegralCurveOn_congr hγ fun u hu => ite_eq_left hu.2
  have h₂ : IsMIntegralCurveOn γ₂ v (Icc T₀ (T₀ + e)) := by
    have a := isMIntegralCurveOn_shift
      ((hΦc _ hyU).mono (Icc_subset_Icc_right (min_le_left ε (τ - T₀)))) (-T₀)
    rw [show (0 : ℝ) - -T₀ = T₀ by ring,
      show min ε (τ - T₀) - -T₀ = T₀ + e by simp only [e]; ring] at a
    have b : EqOn γ₂ (fun s => Φ (γ T₀) (s + -T₀)) (Icc T₀ (T₀ + e)) := by
      intro u hu
      change (if u ≤ T₀ then γ u else Φ (γ T₀) (u - T₀)) = Φ (γ T₀) (u + -T₀)
      split_ifs with h
      · obtain rfl : u = T₀ := le_antisymm h hu.1
        rw [add_neg_cancel, hΦ0 _ hyU]
      · rw [sub_eq_add_neg]
    exact isMIntegralCurveOn_congr a b
  have h₃ := isMIntegralCurveOn_adjacent h₁ h₂ hT₀0 (by linarith)
  have hmem : T₀ + e ∈ S := by
    refine ⟨⟨by linarith, by linarith [min_le_right ε (τ - T₀)]⟩, γ₂, ?_, h₃⟩
    exact (ite_eq_left hT₀0).trans hγ0
  have := le_csSup hSb hmem
  linarith

theorem exists_flow :
    ∃ H : c.total → ℝ → c.total, (∀ x, H x 0 = x) ∧
      ∀ x, IsMIntegralCurveOn (H x) F.field (Icc (-F.toFun x) (1 - F.toFun x)) := by
  have key : ∀ x : c.total, ∃ γ : ℝ → c.total, γ 0 = x ∧
      IsMIntegralCurveOn γ F.field (Icc (-F.toFun x) (1 - F.toFun x)) := by
    intro x
    obtain ⟨γ₁, h10, h1⟩ := F.exists_isMIntegralCurveOn x (σ := 1) (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨γ₂, h20, h2⟩ := F.exists_isMIntegralCurveOn x (σ := -1) (Or.inr ⟨rfl, rfl⟩)
    set γ : ℝ → c.total := fun t => if 0 ≤ t then γ₁ t else γ₂ (-t)
    have a : IsMIntegralCurveOn γ₁ F.field (Icc 0 (1 - F.toFun x)) := by
      simpa only [one_smul] using h1
    have b : IsMIntegralCurveOn (fun s => γ₂ (-s)) F.field (Icc (-F.toFun x) 0) := by
      have h := isMIntegralCurveOn_neg h2
      simp only [smul_smul, neg_mul_neg, one_mul, one_smul, neg_zero] at h
      exact h
    have hγ0 : γ 0 = x := (ite_eq_left le_rfl).trans h10
    have a' : IsMIntegralCurveOn γ F.field (Icc 0 (1 - F.toFun x)) :=
      isMIntegralCurveOn_congr a fun t ht => ite_eq_left ht.1
    have b' : IsMIntegralCurveOn γ F.field (Icc (-F.toFun x) 0) := by
      refine isMIntegralCurveOn_congr b fun t ht => ?_
      change (if 0 ≤ t then γ₁ t else γ₂ (-t)) = γ₂ (-t)
      split_ifs with h
      · obtain rfl : t = 0 := le_antisymm ht.2 h
        rw [neg_zero, h10, h20]
      · rfl
    exact ⟨γ, hγ0, isMIntegralCurveOn_adjacent b' a' (neg_nonpos.mpr (F.mem_Icc x).1)
      (sub_nonneg.mpr (F.mem_Icc x).2)⟩
  choose H h0 h using key
  exact ⟨H, h0, h⟩

def flow : c.total → ℝ → c.total :=
  F.exists_flow.choose

theorem flow_zero (x : c.total) : F.flow x 0 = x :=
  F.exists_flow.choose_spec.1 x

theorem isMIntegralCurveOn_flow (x : c.total) :
    IsMIntegralCurveOn (F.flow x) F.field (Icc (-F.toFun x) (1 - F.toFun x)) :=
  F.exists_flow.choose_spec.2 x

theorem flow_eq_of_isMIntegralCurveOn {γ : ℝ → c.total} {a b : ℝ}
    (h : IsMIntegralCurveOn γ F.field (Icc a b)) (h0 : (0 : ℝ) ∈ Icc a b)
    (ha : -F.toFun (γ 0) ≤ a) (hb : b ≤ 1 - F.toFun (γ 0)) :
    EqOn γ (F.flow (γ 0)) (Icc a b) :=
  F.eqOn_of_isMIntegralCurveOn h
    ((F.isMIntegralCurveOn_flow (γ 0)).mono (Icc_subset_Icc ha hb)) h0 (F.flow_zero _).symm

theorem value_of_isMIntegralCurveOn_field {γ : ℝ → c.total} {a b : ℝ}
    (h : IsMIntegralCurveOn γ F.field (Icc a b)) (h0 : (0 : ℝ) ∈ Icc a b) {t : ℝ}
    (ht : t ∈ Icc a b) : F.toFun (γ t) = F.toFun (γ 0) + t := by
  rcases le_total 0 t with hp | hn
  · have hc : IsMIntegralCurveOn γ (fun y => (1 : ℝ) • F.field y) (Icc 0 b) := by
      simp only [one_smul]
      exact h.mono (Icc_subset_Icc_left h0.1)
    have := F.value_of_isMIntegralCurveOn hc (t := t) ⟨hp, ht.2⟩
    rwa [one_mul] at this
  · have hc : IsMIntegralCurveOn (fun s => γ (-s)) (fun y => (-1 : ℝ) • F.field y)
        (Icc 0 (-a)) := by
      have h' := isMIntegralCurveOn_neg (h.mono (Icc_subset_Icc_right h0.2))
      rwa [neg_zero] at h'
    have := F.value_of_isMIntegralCurveOn hc (t := -t) ⟨by linarith, by linarith [ht.1]⟩
    simpa only [neg_neg, neg_zero, neg_one_mul] using this

theorem value_flow (x : c.total) {t : ℝ} (ht : t ∈ Icc (-F.toFun x) (1 - F.toFun x)) :
    F.toFun (F.flow x t) = F.toFun x + t := by
  have h := F.value_of_isMIntegralCurveOn_field (F.isMIntegralCurveOn_flow x)
    ⟨neg_nonpos.mpr (F.mem_Icc x).1, sub_nonneg.mpr (F.mem_Icc x).2⟩ ht
  rwa [F.flow_zero] at h

theorem flow_flow (x : c.total) {s t : ℝ} (hs : s ∈ Icc (-F.toFun x) (1 - F.toFun x))
    (ht : s + t ∈ Icc (-F.toFun x) (1 - F.toFun x)) :
    F.flow (F.flow x s) t = F.flow x (s + t) := by
  have h₀ : (0 : ℝ) ∈ Icc (-F.toFun x) (1 - F.toFun x) :=
    ⟨neg_nonpos.mpr (F.mem_Icc x).1, sub_nonneg.mpr (F.mem_Icc x).2⟩
  have hv := F.value_flow x hs
  have hc := isMIntegralCurveOn_shift (F.isMIntegralCurveOn_flow x) s
  have h0 : (0 : ℝ) ∈ Icc (-F.toFun x - s) (1 - F.toFun x - s) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htm : t ∈ Icc (-F.toFun x - s) (1 - F.toFun x - s) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : F.flow x (0 + s) = F.flow x s := by
    rw [zero_add]
  have h := F.flow_eq_of_isMIntegralCurveOn hc h0 (by rw [e, hv]; linarith)
    (by rw [e, hv]; linarith) htm
  rw [e] at h
  exact h.symm.trans (congrArg (F.flow x) (add_comm t s))

def flowDomain : Set (c.total × ℝ) :=
  {z | z.2 ∈ Icc (-F.toFun z.1) (1 - F.toFun z.1)}

theorem contMDiffOn_flow :
    ContMDiffOn ((cobordismModel (k + 1)).prod 𝓘(ℝ)) (cobordismModel (k + 1)) ∞
      (fun z => F.flow z.1 z.2) F.flowDomain := by
  set I := cobordismModel (k + 1)
  intro z₁ hz₁
  obtain ⟨x₀, s₀⟩ := z₁
  set J := Icc (-F.toFun x₀) (1 - F.toFun x₀) with hJ
  have h0J : (0 : ℝ) ∈ J :=
    ⟨neg_nonpos.mpr (F.mem_Icc x₀).1, sub_nonneg.mpr (F.mem_Icc x₀).2⟩
  have hflowc : ContinuousOn (F.flow x₀) J := fun t ht => (F.isMIntegralCurveOn_flow x₀ t ht).1
  have step : ∀ s ∈ J, ∀ s₁ ∈ J,
      (s₁ = 0 ∨ (s₁ ∈ Ioo (-F.toFun x₀) (1 - F.toFun x₀) ∧
        ∃ N ∈ 𝓝 (x₀, s₁), ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z => F.flow z.1 z.2) N)) →
      ∀ (p : c.total) (U : Set c.total) (ε : ℝ) (W : Set (cobordismSpace (k + 1)))
        (Ψ : cobordismSpace (k + 1) × ℝ → cobordismSpace (k + 1)), IsOpen U →
        U ⊆ (extChartAt I p).source → IsOpen W → ContDiffOn ℝ ∞ Ψ (W ×ˢ Ioo (-ε) ε) →
        MapsTo (extChartAt I p) U W →
        (∀ γ : ℝ → c.total, ∀ a b : ℝ, -ε < a → a ≤ 0 → 0 ≤ b → b < ε →
          IsMIntegralCurveOn γ F.field (Icc a b) → γ 0 ∈ U → ∀ t ∈ Icc a b,
            γ t ∈ (extChartAt I p).source ∧
              extChartAt I p (γ t) = Ψ (extChartAt I p (γ 0), t)) →
        F.flow x₀ s₁ ∈ U → |s - s₁| < ε →
        ∃ N ∈ 𝓝 (x₀, s),
          ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z => F.flow z.1 z.2) (F.flowDomain ∩ N) := by
    intro s hs s₁ hs₁ hcase p U ε W Ψ hUo hUs hWo hΨ hUW hrep hpU hdist
    set φ := extChartAt I p with hφ
    obtain ⟨M, hMo, hM₀, hbase⟩ : ∃ M : Set (c.total × ℝ), IsOpen M ∧ (x₀, s) ∈ M ∧
        ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z : c.total × ℝ => F.flow z.1 s₁) M := by
      rcases hcase with h | ⟨-, N, hN, h⟩
      · have e : (fun z : c.total × ℝ => F.flow z.1 s₁) = Prod.fst := by
          funext z
          rw [h, F.flow_zero]
        refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
        rw [e]
        exact contMDiffOn_fst
      · have hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (fun z : c.total × ℝ => (z.1, s₁)) :=
          contMDiff_fst.prodMk contMDiff_const
        refine ⟨(fun z : c.total × ℝ => (z.1, s₁)) ⁻¹' interior N,
          isOpen_interior.preimage hg.continuous, mem_interior_iff_mem_nhds.mpr hN, ?_⟩
        exact (h.mono interior_subset).comp hg.contMDiffOn (mapsTo_preimage _ _)
    have hsJ : ∃ M' : Set (c.total × ℝ), IsOpen M' ∧ (x₀, s) ∈ M' ∧
        ∀ z ∈ M', s₁ ∈ Icc (-F.toFun z.1) (1 - F.toFun z.1) := by
      rcases hcase with h | ⟨h, -⟩
      · refine ⟨univ, isOpen_univ, mem_univ _, fun z _ => ?_⟩
        rw [h]
        exact ⟨neg_nonpos.mpr (F.mem_Icc z.1).1, sub_nonneg.mpr (F.mem_Icc z.1).2⟩
      · have hc : Continuous fun z : c.total × ℝ => F.toFun z.1 :=
          F.contMDiff.continuous.comp continuous_fst
        refine ⟨{z | -F.toFun z.1 < s₁} ∩ {z | s₁ < 1 - F.toFun z.1},
          (isOpen_lt hc.neg continuous_const).inter
            (isOpen_lt continuous_const (continuous_const.sub hc)), h, fun z hz => ?_⟩
        exact ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    obtain ⟨M', hM'o, hM'₀, hM'⟩ := hsJ
    set O : Set (c.total × ℝ) := M ∩ (fun z : c.total × ℝ => F.flow z.1 s₁) ⁻¹' U ∩ M' ∩
      {z | |z.2 - s₁| < ε} with hO
    have hOo : IsOpen O :=
      ((hbase.continuousOn.isOpen_inter_preimage hMo hUo).inter hM'o).inter
        (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
    have hO₀ : (x₀, s) ∈ O := ⟨⟨⟨hM₀, hpU⟩, hM'₀⟩, hdist⟩
    set R : c.total × ℝ → c.total := fun z => φ.symm (Ψ (φ (F.flow z.1 s₁), z.2 - s₁)) with hR
    have hrepz : ∀ z : c.total × ℝ, z ∈ F.flowDomain → F.flow z.1 s₁ ∈ U →
        s₁ ∈ Icc (-F.toFun z.1) (1 - F.toFun z.1) → |z.2 - s₁| < ε →
        F.flow z.1 z.2 = R z ∧ Ψ (φ (F.flow z.1 s₁), z.2 - s₁) ∈ φ.target := by
      intro z hz hzU hz₁ hzε
      set y := F.flow z.1 s₁ with hy
      set t := z.2 - s₁ with htdef
      set a := min t 0
      set b := max t 0
      have htab := abs_lt.mp hzε
      have ha : -ε < a := lt_min htab.1 (by linarith [abs_nonneg t])
      have hb : b < ε := max_lt htab.2 (by linarith [abs_nonneg t])
      have hv : F.toFun y = F.toFun z.1 + s₁ := F.value_flow z.1 hz₁
      have hsum : s₁ + t = z.2 := by ring
      have hz2 : z.2 ∈ Icc (-F.toFun z.1) (1 - F.toFun z.1) := hz
      have hsub : Icc a b ⊆ Icc (-F.toFun y) (1 - F.toFun y) := by
        refine Icc_subset_Icc (le_min ?_ ?_) (max_le ?_ ?_)
        · rw [hv]
          linarith [hz2.1]
        · exact neg_nonpos.mpr (F.mem_Icc y).1
        · rw [hv]
          linarith [hz2.2]
        · exact sub_nonneg.mpr (F.mem_Icc y).2
      have h := hrep (F.flow y) a b ha (min_le_right _ _) (le_max_right _ _) hb
        ((F.isMIntegralCurveOn_flow y).mono hsub) (by rw [F.flow_zero]; exact hzU) t
        ⟨min_le_left _ _, le_max_left _ _⟩
      rw [F.flow_zero] at h
      have hff : F.flow y t = F.flow z.1 z.2 := by
        rw [hy, F.flow_flow z.1 hz₁ (hsum.symm ▸ hz2), hsum]
      rw [hff] at h
      refine ⟨?_, h.2 ▸ φ.map_source h.1⟩
      change F.flow z.1 z.2 = φ.symm (Ψ (φ y, t))
      rw [← h.2, φ.left_inv h.1]
    refine ⟨O, hOo.mem_nhds hO₀, ?_⟩
    have hrepO : ∀ z ∈ F.flowDomain ∩ O,
        F.flow z.1 z.2 = R z ∧ Ψ (φ (F.flow z.1 s₁), z.2 - s₁) ∈ φ.target :=
      fun z hz => hrepz z hz.1 hz.2.1.1.2 (hM' z hz.2.1.2) hz.2.2
    have h₁ : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, cobordismSpace (k + 1)) ∞
        (fun z : c.total × ℝ => φ (F.flow z.1 s₁)) (F.flowDomain ∩ O) := by
      refine (contMDiffOn_extChartAt (I := I) (x := p)).comp
        (hbase.mono fun z hz => hz.2.1.1.1) fun z hz => ?_
      rw [mem_preimage, ← extChartAt_source I]
      exact hUs hz.2.1.1.2
    have h₂ : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun z : c.total × ℝ => z.2 - s₁)
        (F.flowDomain ∩ O) :=
      ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd).contMDiffOn
    have h₃ := (contMDiffOn_iff_contDiffOn.mpr hΨ).comp (h₁.prodMk_space h₂) fun z hz =>
      show (φ (F.flow z.1 s₁), z.2 - s₁) ∈ W ×ˢ Ioo (-ε) ε from
        ⟨hUW hz.2.1.1.2, abs_lt.mp hz.2.2⟩
    have h₄ : ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ R (F.flowDomain ∩ O) :=
      (contMDiffOn_extChartAt_symm p).comp h₃ fun z hz => (hrepO z hz).2
    exact h₄.congr fun z hz => (hrepO z hz).1
  set A : Set J := {s | ∃ N ∈ 𝓝 (x₀, (s : ℝ)),
    ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z => F.flow z.1 z.2) (F.flowDomain ∩ N)} with hA
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hinterior : ∀ s ∈ Ioo (-F.toFun x₀) (1 - F.toFun x₀),
      (∃ N ∈ 𝓝 (x₀, s),
        ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z => F.flow z.1 z.2) (F.flowDomain ∩ N)) →
      ∃ N ∈ 𝓝 (x₀, s), ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z => F.flow z.1 z.2) N := by
    rintro s hs ⟨N, hN, h⟩
    refine ⟨F.flowDomain ∩ N, inter_mem ?_ hN, h⟩
    have hc : Continuous fun z : c.total × ℝ => F.toFun z.1 :=
      F.contMDiff.continuous.comp continuous_fst
    have h₁ : ∀ᶠ z in 𝓝 (x₀, s), -F.toFun z.1 < z.2 := by
      have h := (continuous_snd.add hc).tendsto (x₀, s)
      have hpos : 0 < s + F.toFun x₀ := by linarith [hs.1]
      filter_upwards [h.eventually_const_lt hpos] with z hz
      linarith [show 0 < z.2 + F.toFun z.1 from hz]
    have h₂ : ∀ᶠ z in 𝓝 (x₀, s), z.2 < 1 - F.toFun z.1 := by
      have h := (continuous_snd.add hc).tendsto (x₀, s)
      have hlt : s + F.toFun x₀ < 1 := by linarith [hs.2]
      filter_upwards [h.eventually_lt_const hlt] with z hz
      linarith [show z.2 + F.toFun z.1 < 1 from hz]
    filter_upwards [h₁, h₂] with z hz1 hz2
    exact ⟨hz1.le, hz2.le⟩
  have hAopen : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun s ⟨N, hN, h⟩ => ?_
    have hc : Continuous fun t : J => (x₀, (t : ℝ)) :=
      continuous_const.prodMk continuous_subtype_val
    have hev : ∀ᶠ t : J in 𝓝 s, (x₀, (t : ℝ)) ∈ interior N :=
      (isOpen_interior.preimage hc).mem_nhds (mem_interior_iff_mem_nhds.mpr hN)
    filter_upwards [hev] with t ht
    exact ⟨N, mem_interior_iff_mem_nhds.mp ht, h⟩
  have h0A : (⟨0, h0J⟩ : J) ∈ A := by
    obtain ⟨U, hUo, hpU, hUs, ε, hε, W, hWo, Ψ, hΨ, hUW, hrep⟩ :=
      F.exists_local_representation x₀
    refine step 0 h0J 0 h0J (Or.inl rfl) x₀ U ε W Ψ hUo hUs hWo hΨ hUW hrep
      (by rwa [F.flow_zero]) (by simpa using hε)
  have hAclosed : IsClosed A := by
    refine isClosed_of_closure_subset fun s hs => ?_
    obtain ⟨U, hUo, hpU, hUs, ε, hε, W, hWo, Ψ, hΨ, hUW, hrep⟩ :=
      F.exists_local_representation (F.flow x₀ (s : ℝ))
    have hN : ∀ᶠ t : J in 𝓝 s, F.flow x₀ (t : ℝ) ∈ U ∧ |(s : ℝ) - t| < ε / 2 := by
      have h₁ : ContinuousAt (fun t : J => F.flow x₀ (t : ℝ)) s :=
        (continuousOn_iff_continuous_domRestrict.mp hflowc).continuousAt
      have h₂ : ContinuousAt (fun t : J => |(s : ℝ) - t|) s :=
        ((continuous_const.sub continuous_subtype_val).abs).continuousAt
      have h₃ : ∀ᶠ t : J in 𝓝 s, |(s : ℝ) - t| < ε / 2 :=
        h₂.tendsto.eventually_lt_const (by simpa using half_pos hε)
      exact Filter.Eventually.and (h₁.tendsto (hUo.mem_nhds hpU)) h₃
    obtain ⟨O, hON, hOo, hsO⟩ := _root_.mem_nhds_iff.mp hN
    obtain ⟨t, htO, htA⟩ := mem_closure_iff.mp hs O hOo hsO
    obtain ⟨t', ht'O, ht'A, ht'I⟩ : ∃ t' : J, t' ∈ O ∧ t' ∈ A ∧
        ((t' : ℝ) = 0 ∨ (t' : ℝ) ∈ Ioo (-F.toFun x₀) (1 - F.toFun x₀)) := by
      by_cases h : (t : ℝ) ∈ Ioo (-F.toFun x₀) (1 - F.toFun x₀)
      · exact ⟨t, htO, htA, Or.inr h⟩
      have hOA : IsOpen (O ∩ A) := hOo.inter hAopen
      obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp hOA
      have htV : (t : ℝ) ∈ V := by
        have : t ∈ Subtype.val ⁻¹' V := hV.symm ▸ ⟨htO, htA⟩
        exact this
      have hcl : (t : ℝ) ∈ closure (Ioo (-F.toFun x₀) (1 - F.toFun x₀)) := by
        rw [closure_Ioo (by linarith)]
        exact t.2
      obtain ⟨u, huV, huI⟩ := mem_closure_iff.mp hcl V hVo htV
      have huJ : u ∈ J := Ioo_subset_Icc_self huI
      have : (⟨u, huJ⟩ : J) ∈ O ∩ A := by
        rw [← hV]
        exact huV
      exact ⟨⟨u, huJ⟩, this.1, this.2, Or.inr huI⟩
    have hN' := hON ht'O
    have hcase : (t' : ℝ) = 0 ∨ ((t' : ℝ) ∈ Ioo (-F.toFun x₀) (1 - F.toFun x₀) ∧
        ∃ N ∈ 𝓝 (x₀, (t' : ℝ)),
        ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z => F.flow z.1 z.2) N) :=
      ht'I.imp id fun h => ⟨h, hinterior _ h ht'A⟩
    exact step s s.2 t' t'.2 hcase (F.flow x₀ (s : ℝ)) U ε W Ψ hUo hUs hWo hΨ hUW hrep hN'.1
      (hN'.2.trans (half_lt_self hε))
  have huniv : A = univ := IsClopen.eq_univ ⟨hAclosed, hAopen⟩ ⟨_, h0A⟩
  have : (⟨s₀, hz₁⟩ : J) ∈ A := huniv.symm ▸ mem_univ _
  obtain ⟨N, hN, h⟩ := this
  exact (h (x₀, s₀) ⟨hz₁, mem_of_mem_nhds hN⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ hN)

theorem isMIntegralCurveOn_side (b : B) :
    IsMIntegralCurveOn (fun r : ℝ => c.side (b, projIcc (0 : ℝ) 1 zero_le_one r)) F.field
      (Icc 0 1) := by
  intro r hr
  set I := cobordismModel (k + 1)
  set P : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set t : unitInterval := ⟨r, hr⟩
  have hPt : P r = t := projIcc_of_mem zero_le_one hr
  have hP : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) r :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) r hr).mdifferentiableWithinAt
      one_ne_zero
  obtain ⟨v, hv1, hfield⟩ := F.side b t
  have hw := mfderivWithin_projIcc_one t v hv1
  have hpair : HasMFDerivWithinAt 𝓘(ℝ) ((closedModel k).prod (𝓡∂ 1)) (fun r => (b, P r))
      (Icc 0 1) r ((0 : ℝ →L[ℝ] (Fin k → ℝ)).prod
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) r)) :=
    (hasMFDerivWithinAt_const b _ _).prodMk hP.hasMFDerivWithinAt
  have hside : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) I c.side (b, P r) :=
    (c.side_isSmoothEmbedding.isImmersion.contMDiff (b, P r)).mdifferentiableAt (by simp)
  have htot := hside.hasMFDerivAt.comp_hasMFDerivWithinAt r hpair
  refine htot.congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  change mfderiv ((closedModel k).prod (𝓡∂ 1)) I c.side (b, P r)
      (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, P r) from
        (((0 : Fin k → ℝ), mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) r (1 : ℝ)) :
          (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1))) =
    (1 : ℝ) • F.field (c.side (b, P r))
  rw [one_smul]
  have hw' : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) r (1 : ℝ) =
      (show EuclideanSpace ℝ (Fin 1) from v) := hw
  rw [hw']
  have key : ∀ s : unitInterval, s = t →
      (show cobordismSpace (k + 1) from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) I c.side (b, s)
          (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, s) from
            (((0 : Fin k → ℝ), (show EuclideanSpace ℝ (Fin 1) from v)) :
              (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)))) =
      (show cobordismSpace (k + 1) from F.field (c.side (b, s))) := by
    rintro s rfl
    exact hfield.symm
  exact key (P r) hPt

omit F in
theorem contMDiff_of_comp_isSmoothEmbedding {E H E' H' E'' H'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} {M : Type u} {N P : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [TopologicalSpace P] [ChartedSpace H'' P] {f : M → N} {g : P → M}
    (hf : Manifold.IsSmoothEmbedding I J ∞ f) (h : ContMDiff K J ∞ (f ∘ g)) :
    ContMDiff K I ∞ g := by
  have hg : Continuous g := hf.isEmbedding.continuous_iff.mpr h.continuous
  intro y
  set A := hf.isImmersion.isImmersionOfComplement_complement (g y)
  set d := A.domChart
  set e := A.codChart
  have hS : g ⁻¹' d.source ∈ 𝓝 y :=
    hg.continuousAt (d.open_source.mem_nhds A.mem_domChart_source)
  have rep : ∀ z ∈ g ⁻¹' d.source,
      g z = (d.extend I).symm (A.equiv.symm (e.extend J (f (g z)))).1 := by
    intro z hz
    have hu : d.extend I (g z) ∈ (d.extend I).target :=
      (d.extend I).map_source (by rwa [d.extend_source])
    have hl : (d.extend I).symm (d.extend I (g z)) = g z :=
      (d.extend I).left_inv (by rwa [d.extend_source])
    have hw : e.extend J (f ((d.extend I).symm (d.extend I (g z)))) =
        A.equiv (d.extend I (g z), 0) := A.writtenInCharts hu
    rw [hl] at hw
    rw [hw, ContinuousLinearEquiv.symm_apply_apply]
    exact hl.symm
  have h₁ : ContMDiffAt K 𝓘(ℝ, E') ∞ (fun z => e.extend J (f (g z))) y :=
    ((OpenPartialHomeomorph.contMDiffOn_extend (I := J) (n := ∞)
      A.codChart_mem_maximalAtlas).contMDiffAt
        (e.open_source.mem_nhds A.mem_codChart_source)).comp y (h y)
  have h₂ : ContMDiffAt K 𝓘(ℝ, E) ∞
      (fun z => (A.equiv.symm (e.extend J (f (g z)))).1) y := by
    have hL : ContDiff ℝ ∞ (fun w : E' => (A.equiv.symm w).1) :=
      contDiff_fst.comp A.equiv.symm.contDiff
    exact hL.contMDiff.contMDiffAt.comp y h₁
  have htgt : ∀ z ∈ g ⁻¹' d.source,
      (A.equiv.symm (e.extend J (f (g z)))).1 ∈ I '' d.target := by
    intro z hz
    have hu : d.extend I (g z) ∈ (d.extend I).target :=
      (d.extend I).map_source (by rwa [d.extend_source])
    have hl : (d.extend I).symm (d.extend I (g z)) = g z :=
      (d.extend I).left_inv (by rwa [d.extend_source])
    have hw : e.extend J (f ((d.extend I).symm (d.extend I (g z)))) =
        A.equiv (d.extend I (g z), 0) := A.writtenInCharts hu
    rw [hl] at hw
    rw [hw, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨d (g z), d.map_source hz, rfl⟩
  have hy : y ∈ g ⁻¹' d.source := mem_of_mem_nhds hS
  have h₃ := (contMDiffOn_extend_symm (I := I) A.domChart_mem_maximalAtlas) _ (htgt y hy)
  have h₄ := h₃.comp y (h₂.contMDiffWithinAt (s := g ⁻¹' d.source)) htgt
  exact (h₄.contMDiffAt hS).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hS rep)

include F in
theorem isProduct : c.IsProduct := by
  set I := cobordismModel (k + 1)
  have hlow : ∀ v : V, F.toFun (c.lower v) = 0 := fun v =>
    (F.eq_zero_iff _).mpr (mem_range_self v)
  have hdom : ∀ (v : V) (t : unitInterval), (c.lower v, (t : ℝ)) ∈ F.flowDomain := by
    intro v t
    change (t : ℝ) ∈ Icc (-F.toFun (c.lower v)) (1 - F.toFun (c.lower v))
    rw [hlow, neg_zero, sub_zero]
    exact t.2
  set h : V × unitInterval → c.total := fun z => F.flow (c.lower z.1) (z.2 : ℝ) with hh
  have hback : ∀ w : c.total, (w, -F.toFun w) ∈ F.flowDomain := fun w =>
    ⟨le_rfl, by linarith⟩
  set g : c.total → c.total := fun w => F.flow w (-F.toFun w)
  have hgs : ContMDiff I I ∞ g :=
    F.contMDiffOn_flow.comp_contMDiff (contMDiff_id.prodMk F.contMDiff.neg) hback
  have hgr : ∀ w, g w ∈ range c.lower := by
    intro w
    refine (F.eq_zero_iff _).mp ?_
    rw [F.value_flow w (hback w), add_neg_cancel]
  choose v hv using hgr
  have hvs : ContMDiff I (manifoldModel (k + 1)) ∞ v := by
    refine contMDiff_of_comp_isSmoothEmbedding c.lower_isSmoothEmbedding ?_
    rw [show c.lower ∘ v = g from funext hv]
    exact hgs
  set τ : c.total → unitInterval := fun w => projIcc (0 : ℝ) 1 zero_le_one (F.toFun w)
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hτ : ∀ w, (τ w : ℝ) = F.toFun w := fun w =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (F.mem_Icc w))
  have hτs : ContMDiff I (𝓡∂ 1) ∞ τ :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff F.contMDiff F.mem_Icc
  have left : ∀ z : V × unitInterval, (v (h z), τ (h z)) = z := by
    rintro ⟨a, t⟩
    have hval : F.toFun (h (a, t)) = t := by
      have := F.value_flow (c.lower a) (hdom a t)
      rwa [hlow, zero_add] at this
    have h0 : (t : ℝ) + -(t : ℝ) ∈ Icc (-F.toFun (c.lower a)) (1 - F.toFun (c.lower a)) := by
      rw [add_neg_cancel, hlow, neg_zero, sub_zero]
      exact ⟨le_rfl, zero_le_one⟩
    have hga : g (h (a, t)) = c.lower a := by
      change F.flow (h (a, t)) (-F.toFun (h (a, t))) = c.lower a
      rw [hval]
      refine (F.flow_flow (c.lower a) (hdom a t) h0).trans ?_
      rw [add_neg_cancel, F.flow_zero]
    refine Prod.ext (c.lower_isSmoothEmbedding.isEmbedding.injective ?_) (Subtype.ext ?_)
    · rw [hv, hga]
    · rw [hτ, hval]
  have right : ∀ w, h (v w, τ w) = w := by
    intro w
    change F.flow (c.lower (v w)) (τ w : ℝ) = w
    rw [hv, hτ]
    have h0 : -F.toFun w + F.toFun w ∈ Icc (-F.toFun w) (1 - F.toFun w) := by
      rw [neg_add_cancel]
      exact ⟨neg_nonpos.mpr (F.mem_Icc w).1, sub_nonneg.mpr (F.mem_Icc w).2⟩
    refine (F.flow_flow w (hback w) h0).trans ?_
    rw [neg_add_cancel, F.flow_zero]
  have hhs : ContMDiff (cobordismModel (k + 1)) I ∞ h := by
    have h₁ : ContMDiff (cobordismModel (k + 1)) (I.prod 𝓘(ℝ)) ∞
        (fun z : V × unitInterval => (c.lower z.1, (z.2 : ℝ))) :=
      (c.lower_isSmoothEmbedding.isImmersion.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    exact F.contMDiffOn_flow.comp_contMDiff h₁ fun z => hdom z.1 z.2
  let Φ : (V × unitInterval) ≃ₘ⟮cobordismModel (k + 1), cobordismModel (k + 1)⟯ c.total :=
    { toFun := h
      invFun := fun w => (v w, τ w)
      left_inv := left
      right_inv := right
      contMDiff_toFun := hhs
      contMDiff_invFun := hvs.prodMk hτs }
  refine ⟨Φ, fun x => F.flow_zero _, fun b t => ?_, ?_⟩
  · change F.flow (c.lower (c.boundary₀ b)) (t : ℝ) = c.side (b, t)
    set γ : ℝ → c.total := fun r => c.side (b, projIcc (0 : ℝ) 1 zero_le_one r)
    have hγ0 : γ 0 = c.lower (c.boundary₀ b) := by
      change c.side (b, projIcc (0 : ℝ) 1 zero_le_one 0) = _
      rw [projIcc_left]
      exact c.side_zero b
    have h := F.flow_eq_of_isMIntegralCurveOn (F.isMIntegralCurveOn_side b)
      ⟨le_rfl, zero_le_one⟩
      (by rw [show c.side (b, projIcc (0 : ℝ) 1 zero_le_one 0) = c.lower (c.boundary₀ b)
        from hγ0, hlow, neg_zero])
      (by rw [show c.side (b, projIcc (0 : ℝ) 1 zero_le_one 0) = c.lower (c.boundary₀ b)
        from hγ0, hlow, sub_zero]) t.2
    refine (congrArg (fun y => F.flow y (t : ℝ)) hγ0.symm).trans (h.symm.trans ?_)
    exact congrArg (fun s => c.side (b, s)) (projIcc_val zero_le_one t)
  · ext w
    constructor
    · rintro ⟨x, rfl⟩
      refine (F.eq_one_iff _).mp ?_
      have := F.value_flow (c.lower x) (hdom x 1)
      rwa [hlow, zero_add] at this
    · intro hw
      refine ⟨v w, ?_⟩
      have h1 : τ w = 1 := Subtype.ext ((hτ w).trans ((F.eq_one_iff w).mpr hw))
      change h (v w, 1) = w
      rw [← h1]
      exact right w

end UnitField

namespace RelativeCobordism.MorseFunction.GradientLikeField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem isProduct_of_criticalPoints_eq_empty (ξ : f.GradientLikeField)
    (h : f.criticalPoints = ∅) : c.IsProduct := by
  set I := cobordismModel (k + 1)
  set g : c.total → ℝ := fun x => mfderiv I 𝓘(ℝ) f.toFun x (ξ.toFun x)
  have hg0 : ∀ x, 0 < g x := fun x => ξ.pos x (h ▸ notMem_empty x)
  have hgs : ContMDiff I 𝓘(ℝ) ∞ g := by
    have h₁ : ContMDiff I.tangent 𝓘(ℝ).tangent ∞ (tangentMap I 𝓘(ℝ) f.toFun) :=
      f.contMDiff.contMDiff_tangentMap (by simp)
    exact contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) |>.comp (h₁.comp ξ.contMDiff)
  have hunit : ∀ x, (show ℝ from mfderiv I 𝓘(ℝ) f.toFun x ((g x)⁻¹ • ξ.toFun x)) = 1 := by
    intro x
    rw [map_smul]
    exact inv_mul_cancel₀ (hg0 x).ne'
  have hside : ∀ b (t : unitInterval), ∃ v : TangentSpace (𝓡∂ 1) t,
      (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t v) = 1 ∧
        (g (c.side (b, t)))⁻¹ • ξ.toFun (c.side (b, t)) =
          mfderiv ((closedModel k).prod (𝓡∂ 1)) I c.side (b, t)
            (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, t) from
              ((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1))) := by
    intro b t
    obtain ⟨v, hv, hfield⟩ := ξ.side b t
    have hg1 : g (c.side (b, t)) = 1 := by
      have hside : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) I c.side (b, t) :=
        (c.side_isSmoothEmbedding.isImmersion.contMDiff (b, t)).mdifferentiableAt (by simp)
      have hf : MDifferentiableAt I 𝓘(ℝ) f.toFun (c.side (b, t)) :=
        (f.contMDiff _).mdifferentiableAt (by simp)
      have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t :=
        (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1) t).mdifferentiableAt
          one_ne_zero
      have e : f.toFun ∘ c.side = (Subtype.val : unitInterval → ℝ) ∘ Prod.snd :=
        funext fun z => f.apply_side z.1 z.2
      have h₁ := mfderiv_comp (b, t) hf hside
      have h₂ := mfderiv_comp (I := (closedModel k).prod (𝓡∂ 1)) (b, t)
        (g := (Subtype.val : unitInterval → ℝ)) (f := Prod.snd) hval mdifferentiableAt_snd
      rw [e, h₂, mfderiv_snd] at h₁
      have h₃ := DFunLike.congr_fun h₁
        (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, t) from
          ((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)))
      change mfderiv I 𝓘(ℝ) f.toFun (c.side (b, t)) (ξ.toFun (c.side (b, t))) = (1 : ℝ)
      rw [hfield]
      exact h₃.symm.trans hv
    exact ⟨v, hv, by rw [hg1, inv_one, one_smul]; exact hfield⟩
  let F : UnitField c :=
    { toFun := f.toFun
      contMDiff := f.contMDiff
      field := fun x => (g x)⁻¹ • ξ.toFun x
      contMDiff_field := (hgs.inv₀ fun x => (hg0 x).ne').smul_section ξ.contMDiff
      unit := hunit
      mem_Icc := f.mem_Icc
      eq_zero_iff := f.eq_zero_iff
      eq_one_iff := f.eq_one_iff
      apply_side := f.apply_side
      side := hside }
  exact F.isProduct

end RelativeCobordism.MorseFunction.GradientLikeField

end Novikov.SmoothCobordism
