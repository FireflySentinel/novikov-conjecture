module

public import Novikov.WallSurgery.Tori.Tools
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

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

section Model

variable {k n : ℕ}

theorem modelMap_fst {z : TorusCover k n} (hz : z ∈ modelDomain k n) :
    ((modelMap z).1 : EuclideanSpace ℝ (Fin k)) = (modelRadius k)⁻¹ • WithLp.toLp 2 z.1 :=
  discPoint_of_le (norm_scaled_lt hz).le

theorem eq_of_modelMap_eq {w z : TorusCover k n} (hw : w ∈ modelDomain k n)
    (hz : z ∈ modelDomain k n) (h : modelMap w = modelMap z) :
    w.1 = z.1 ∧ torusMk w.2 = torusMk z.2 := by
  have h₁ := congrArg (fun p : Target k n => (p.1 : EuclideanSpace ℝ (Fin k))) h
  simp only [modelMap_fst hw, modelMap_fst hz] at h₁
  have h₂ := smul_right_injective _ (inv_ne_zero (modelRadius_pos k).ne') h₁
  exact ⟨WithLp.toLp_injective 2 h₂, congrArg (fun p : Target k n => p.2) h⟩

theorem one_le_norm_of_lt {w : Fin k → ℝ} (h : modelRadius k / 2 < ‖WithLp.toLp 2 w‖) :
    1 ≤ ‖w‖ := by
  by_contra hc
  push Not at hc
  have h₁ : ‖WithLp.toLp 2 w‖ ^ 2 ≤ k := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := (norm_le_pi_norm w i).trans hc.le
          exact pow_le_one₀ (norm_nonneg _) this
      _ = k := by simp
  have h₂ : modelRadius k / 2 = k + 1 := by
    unfold modelRadius
    ring
  rw [h₂] at h
  have h₃ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [norm_nonneg (WithLp.toLp 2 w)]

structure IsGoodStructure (σ : TorusCoverStructure k n) : Prop where
  translation : ∀ a, σ.Smooth σ (latticeTranslation a)
  standard : ∀ z : TorusCover k n, 1 ≤ ‖z.1‖ → ∀ᶠ y in 𝓝 z,
    SmoothAt σ (standardTorusStructure k n) id y ∧ SmoothAt (standardTorusStructure k n) σ id y

def IsModelOf (σ : TorusCoverStructure k n) (y : StructureRep k n) : Prop :=
  ∃ e : y.manifold ≃ₜ Target k n, ⇑e = y.map ∧ ∀ z ∈ modelDomain k n,
    letI := σ.chartedSpace
    IsLocalDiffeomorphAt 𝓘(ℝ, TorusCover k n) (manifoldModel (k + n)) ∞
      (fun w => e.symm (modelMap w)) z

theorem smoothAt_int_int {σ : TorusCoverStructure k n} (hσ : IsGoodStructure σ)
    (a b : Fin n → ℝ) {z : TorusCover k n}
    (hz : z ∈ ((intParam (k := k) a).trans (intParam b).symm).source) :
    SmoothAt σ σ ((intParam a).trans (intParam b).symm) z := by
  set T := (intParam (k := k) a).trans (intParam b).symm with hT
  have hc : ContinuousAt T z := T.continuousAt hz
  have h : ∀ᶠ w in 𝓝 z, (T w).1 = w.1 ∧ torusMk (T w).2 = torusMk w.2 := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw
    have h₁ : w ∈ modelDomain k n := (mem_intParam_source.1 hw.1).1
    have h₂ : T w ∈ modelDomain k n := (mem_intParam_source.1 ((intParam b).map_target hw.2)).1
    exact eq_of_modelMap_eq h₂ h₁ ((intParam b).right_inv hw.2)
  obtain ⟨m, hm⟩ := exists_eventually_eq_add_intCast (f := fun w => (T w).2) (g := fun w => w.2)
    (continuous_snd.continuousAt.comp hc) continuous_snd.continuousAt (h.mono fun _ h => h.2)
  refine SmoothAt.congr (smooth_iff_smoothAt.1 (hσ.translation m) z) ?_
  filter_upwards [h, hm] with w h₁ h₂
  exact Prod.ext h₁.1 h₂

theorem contMDiff_collarTranslate (a : Fin n → ℤ) :
    ContMDiff (collarModel k n) (collarModel k n) ∞
      (fun x : HandleSphere k × (Fin n → ℝ) × unitInterval =>
        (x.1, x.2.1 + fun i => (a i : ℝ), x.2.2)) := by
  have h : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun t : Fin n → ℝ => t + fun i => (a i : ℝ)) :=
    (contDiff_id.add contDiff_const).contMDiff
  exact contMDiff_fst.prodMk
    ((h.comp (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd))

theorem contMDiffAt_col_col (a b : Fin n → ℝ) (u₀ u₁ : HandleSphere k)
    {x : HandleSphere k × (Fin n → ℝ) × unitInterval}
    (hx : x ∈ ((colParam a u₀).trans (colParam b u₁).symm).source) :
    ContMDiffAt (collarModel k n) (collarModel k n) ∞
      ((colParam a u₀).trans (colParam b u₁).symm) x := by
  set T := (colParam a u₀).trans (colParam b u₁).symm with hT
  have hc : ContinuousAt T x := T.continuousAt hx
  have h : ∀ᶠ y in 𝓝 x, (T y).1 = y.1 ∧ torusMk (T y).2.1 = torusMk y.2.1 ∧
      (T y).2.2 = y.2.2 := by
    filter_upwards [T.open_source.mem_nhds hx] with y hy
    exact (collarPoint_eq_iff (n := n) (T y) y).1 ((colParam b u₁).right_inv hy.2)
  obtain ⟨m, hm⟩ := exists_eventually_eq_add_intCast (f := fun y => (T y).2.1)
    (g := fun y => y.2.1) ((continuous_fst.comp continuous_snd).continuousAt.comp hc)
    (continuous_fst.comp continuous_snd).continuousAt (h.mono fun _ h => h.2.1)
  refine (contMDiff_collarTranslate (k := k) m x).congr_of_eventuallyEq ?_
  filter_upwards [h, hm] with y h₁ h₂
  exact Prod.ext h₁.1 (Prod.ext h₂ h₁.2.2)

theorem smoothAt_col_int {σ : TorusCoverStructure k n} (hσ : IsGoodStructure σ)
    (a b : Fin n → ℝ) (u₀ : HandleSphere k) {x : HandleSphere k × (Fin n → ℝ) × unitInterval}
    (hx : x ∈ ((colParam a u₀).trans (intParam b).symm).source) :
    SmoothAt (DiffStructure.ofChartedSpace (collarModel k n) _) σ
      ((colParam a u₀).trans (intParam b).symm) x := by
  set T := (colParam a u₀).trans (intParam b).symm with hT
  set g : HandleSphere k × (Fin n → ℝ) × unitInterval → TorusCover k n := fun y =>
    (WithLp.ofLp (modelRadius k • ((collarPoint y : Target k n).1 : EuclideanSpace ℝ (Fin k))),
      y.2.1) with hg
  have hR := modelRadius_pos k
  have hgs : ContMDiff (collarModel k n) 𝓘(ℝ, TorusCover k n) ∞ g := by
    have h₁ : ContMDiff (collarModel k n) 𝓘(ℝ, ℝ) ∞
        (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval => (y.2.2 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)
    have h₂ : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
        (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval => (y.1 : EuclideanSpace ℝ (Fin k))) :=
      (contMDiff_coe_handleSphere k).comp contMDiff_fst
    have h₃ : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
        (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval =>
          modelRadius k • ((1 - (y.2.2 : ℝ) / 2) • (y.1 : EuclideanSpace ℝ (Fin k)))) := by
      have h₄ : ContMDiff (collarModel k n) 𝓘(ℝ, ℝ) ∞
          (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval => 1 - (y.2.2 : ℝ) / 2) := by
        have : ContDiff ℝ ∞ (fun s : ℝ => 1 - s / 2) := contDiff_const.sub (contDiff_id.div_const 2)
        exact this.contMDiff.comp h₁
      exact (contDiff_const_smul (modelRadius k)).contMDiff.comp (h₄.smul h₂)
    have h₅ : ContMDiff (collarModel k n) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval => y.2.1) :=
      contMDiff_fst.comp contMDiff_snd
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).contDiff.contMDiff.comp
      h₃).prodMk_space h₅
  have hgm : ∀ y, modelMap (g y) = (collarPoint y : Target k n) := fun y => by
    refine Prod.ext (Subtype.ext ?_) rfl
    have h : ‖(modelRadius k)⁻¹ • WithLp.toLp 2 (g y).1‖ ≤ 1 := by
      change ‖(modelRadius k)⁻¹ • (modelRadius k •
        ((collarPoint y : Target k n).1 : EuclideanSpace ℝ (Fin k)))‖ ≤ 1
      rw [inv_smul_smul₀ hR.ne']
      exact norm_coe_disc_le _
    change (discPoint ((modelRadius k)⁻¹ • WithLp.toLp 2 (g y).1)).1 = _
    rw [discPoint_of_le h]
    exact inv_smul_smul₀ hR.ne' _
  have hgd : ∀ y ∈ T.source, g y ∈ modelDomain k n := fun y hy => by
    have h := (mem_intParam_target.1 hy.2).1
    change ‖modelRadius k • ((collarPoint y : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ <
      modelRadius k
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR h
  have hc : ContinuousAt T x := T.continuousAt hx
  have h : ∀ᶠ y in 𝓝 x, (T y).1 = (g y).1 ∧ torusMk (T y).2 = torusMk (g y).2 := by
    filter_upwards [T.open_source.mem_nhds hx] with y hy
    have h₂ : T y ∈ modelDomain k n := (mem_intParam_source.1 ((intParam b).map_target hy.2)).1
    exact eq_of_modelMap_eq h₂ (hgd y hy) (((intParam b).right_inv hy.2).trans (hgm y).symm)
  obtain ⟨m, hm⟩ := exists_eventually_eq_add_intCast (f := fun y => (T y).2)
    (g := fun y => (g y).2) (continuous_snd.continuousAt.comp hc)
    (continuous_snd.continuousAt.comp hgs.continuous.continuousAt) (h.mono fun _ h => h.2)
  set F := fun y => latticeTranslation m (g y) with hF
  have hFs : ContMDiff (collarModel k n) 𝓘(ℝ, TorusCover k n) ∞ F := by
    have : ContDiff ℝ ∞ (fun z : TorusCover k n => (z.1, z.2 + fun i => (m i : ℝ))) :=
      contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
    exact this.contMDiff.comp hgs
  have h₁ : 1 ≤ ‖(F x).1‖ := by
    refine one_le_norm_of_lt ?_
    change modelRadius k / 2 <
      ‖modelRadius k • ((collarPoint x : Target k n).1 : EuclideanSpace ℝ (Fin k))‖
    have hs : (x.2.2 : ℝ) < 1 := hx.1.1
    rw [norm_smul, Real.norm_of_nonneg hR.le, norm_collarPoint]
    nlinarith
  have h₂ : SmoothAt (DiffStructure.ofChartedSpace (collarModel k n) _)
      (standardTorusStructure k n) F x := (smoothAt_ofChartedSpace_iff F x).2 (hFs x)
  refine SmoothAt.congr ((hσ.standard _ h₁).self_of_nhds.2.comp h₂) ?_
  filter_upwards [h, hm] with y h₃ h₄
  exact Prod.ext h₃.1 h₄

theorem smoothAt_int_col {σ : TorusCoverStructure k n} (hσ : IsGoodStructure σ)
    (a b : Fin n → ℝ) (u₀ : HandleSphere k) {z : TorusCover k n}
    (hz : z ∈ ((intParam (k := k) a).trans (colParam b u₀).symm).source) :
    SmoothAt σ (DiffStructure.ofChartedSpace (collarModel k n) _)
      ((intParam a).trans (colParam b u₀).symm) z := by
  set T := (intParam (k := k) a).trans (colParam b u₀).symm with hT
  have hR := modelRadius_pos k
  set v : TorusCover k n → EuclideanSpace ℝ (Fin k) := fun w =>
    (modelRadius k)⁻¹ • WithLp.toLp 2 w.1 with hv
  have hvs : ContDiff ℝ ∞ v :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.contDiff.comp contDiff_fst).const_smul
      _
  have hzd : z ∈ modelDomain k n := (mem_intParam_source.1 hz.1).1
  have hvz : 1 / 2 < ‖v z‖ ∧ ‖v z‖ < 1 := by
    have h : 1 / 2 < ‖((modelMap z).1 : EuclideanSpace ℝ (Fin k))‖ := hz.2.1
    refine ⟨?_, norm_scaled_lt hzd⟩
    rwa [modelMap_fst hzd] at h
  have hv0 : v z ≠ 0 := by
    rw [← norm_pos_iff]
    linarith [hvz.1]
  have hc : ContinuousAt T z := T.continuousAt hz
  have h : ∀ᶠ w in 𝓝 z, torusMk (T w).2.1 = torusMk w.2 ∧ (T w).1 = sphereOf u₀ (v w) ∧
      (T w).2.2 = projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖v w‖)) := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw
    have hwd : w ∈ modelDomain k n := (mem_intParam_source.1 hw.1).1
    have h₁ : (collarPoint (T w) : Target k n) = modelMap w := (colParam b u₀).right_inv hw.2
    refine ⟨congrArg (fun p : Target k n => p.2) h₁, ?_, ?_⟩
    · change sphereOf u₀ ((modelMap w).1 : EuclideanSpace ℝ (Fin k)) = _
      rw [modelMap_fst hwd]
    · change projIcc (0 : ℝ) 1 zero_le_one
        (2 * (1 - ‖((modelMap w).1 : EuclideanSpace ℝ (Fin k))‖)) = _
      rw [modelMap_fst hwd]
  obtain ⟨m, hm⟩ := exists_eventually_eq_add_intCast (f := fun w => (T w).2.1)
    (g := fun w => w.2) ((continuous_fst.comp continuous_snd).continuousAt.comp hc)
    continuous_snd.continuousAt (h.mono fun _ h => h.1)
  set F : TorusCover k n → HandleSphere k × (Fin n → ℝ) × unitInterval := fun w =>
    (sphereOf u₀ (v w), w.2 + fun i => (m i : ℝ),
      projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖v w‖))) with hF
  have hFs : ContMDiffAt 𝓘(ℝ, TorusCover k n) (collarModel k n) ∞ F z := by
    have h₁ : ContMDiffAt 𝓘(ℝ, TorusCover k n) (𝓡 (k - 1)) ∞ (fun w => sphereOf u₀ (v w)) z :=
      (contMDiffAt_sphereOf u₀ hv0).comp z hvs.contDiffAt.contMDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ, TorusCover k n) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun w : TorusCover k n => w.2 + fun i => (m i : ℝ)) z :=
      (contDiff_snd.add contDiff_const).contDiffAt.contMDiffAt
    have h₃ : ContMDiffAt 𝓘(ℝ, TorusCover k n) 𝓘(ℝ, ℝ) ∞
        (fun w => 2 * (1 - ‖v w‖)) z :=
      (contDiffAt_const.mul (contDiffAt_const.sub
        (hvs.contDiffAt.norm ℝ hv0))).contMDiffAt
    have h₄ : Icc (0 : ℝ) 1 ∈ 𝓝 (2 * (1 - ‖v z‖)) :=
      Icc_mem_nhds (by linarith [hvz.2]) (by linarith [hvz.1])
    have h₅ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one)
        (2 * (1 - ‖v z‖)) := contMDiffOn_projIcc.contMDiffAt h₄
    have h₆ : ContMDiffAt 𝓘(ℝ, TorusCover k n) (𝓡∂ 1) ∞
        (fun w => projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖v w‖))) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) z h₅ h₃
    exact h₁.prodMk (h₂.prodMk h₆)
  have h₁ : 1 ≤ ‖z.1‖ := by
    refine one_le_norm_of_lt ?_
    have h := hvz.1
    change 1 / 2 < ‖(modelRadius k)⁻¹ • WithLp.toLp 2 z.1‖ at h
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, lt_inv_mul_iff₀ hR] at h
    linarith
  have h₂ : SmoothAt (standardTorusStructure k n)
      (DiffStructure.ofChartedSpace (collarModel k n) _) F z := (smoothAt_ofChartedSpace_iff F z).2 hFs
  have h₃ := h₂.comp (f := id) (hσ.standard z h₁).self_of_nhds.1
  refine SmoothAt.congr h₃ ?_
  filter_upwards [h, hm] with w h₄ h₅
  exact Prod.ext h₄.2.1 (Prod.ext h₅ h₄.2.2)

theorem contMDiff_modelEmbed (hkn : 0 < k + n) :
    ContMDiff 𝓘(ℝ, TorusCover k n) (manifoldModel (k + n)) ∞
      (fun z : TorusCover k n => halfEmbed hkn (appendStab k n z)) :=
  (contMDiff_halfEmbed hkn).comp (appendStab k n).contDiff.contMDiff

theorem contMDiffOn_modelEmbed_symm (hkn : 0 < k + n) :
    ContMDiffOn (manifoldModel (k + n)) 𝓘(ℝ, TorusCover k n) ∞
      (fun y => ((appendStab k n).symm ((halfEmbed hkn).symm y) : TorusCover k n))
      (halfEmbed hkn).target := by
  have h : ContMDiff 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, TorusCover k n) ∞ (appendStab k n).symm :=
    (appendStab k n).symm.contDiff.contMDiff
  exact h.comp_contMDiffOn (contMDiffOn_halfEmbed_symm hkn)

theorem contMDiffOn_intChart (σ : TorusCoverStructure k n) (hkn : 0 < k + n)
    {c : OpenPartialHomeomorph (TorusCover k n) (TorusCover k n)} (hc : c ∈ σ.atlas) :
    letI := σ.chartedSpace
    ContMDiffOn 𝓘(ℝ, TorusCover k n) (manifoldModel (k + n)) ∞
        (c.trans ((appendStab k n).toHomeomorph.toOpenPartialHomeomorph.trans (halfEmbed hkn)))
        (c.trans ((appendStab k n).toHomeomorph.toOpenPartialHomeomorph.trans
          (halfEmbed hkn))).source ∧
      ContMDiffOn (manifoldModel (k + n)) 𝓘(ℝ, TorusCover k n) ∞
        (c.trans ((appendStab k n).toHomeomorph.toOpenPartialHomeomorph.trans (halfEmbed hkn))).symm
        (c.trans ((appendStab k n).toHomeomorph.toOpenPartialHomeomorph.trans
          (halfEmbed hkn))).target := by
  have g₁ := contMDiff_modelEmbed (k := k) (n := n) hkn
  have g₂ := contMDiffOn_modelEmbed_symm (k := k) (n := n) hkn
  have key := fun (cs : ChartedSpace (TorusCover k n) (TorusCover k n))
      (hm : @IsManifold ℝ _ (TorusCover k n) _ _ (TorusCover k n) _ 𝓘(ℝ, TorusCover k n) ∞
        (TorusCover k n) _ cs) =>
    @contMDiffOn_trans_of_mem_maximalAtlas (TorusCover k n) (Fin (k + n) → ℝ)
      (ManifoldHalfSpace (k + n)) (TorusCover k n) _ _ _ _ _ (manifoldModel (k + n)) _ cs hm
  refine key σ.chartedSpace σ.isManifold ?_
    ((appendStab k n).toHomeomorph.toOpenPartialHomeomorph.trans (halfEmbed hkn)) g₁
    (g₂.mono fun y hy => hy.1)
  let _ := σ.chartedSpace
  have := σ.isManifold
  exact IsManifold.subset_maximalAtlas hc

theorem exists_isModelOf (σ : TorusCoverStructure k n) (hσ : IsGoodStructure σ) (hkn : 0 < k + n) :
    ∃ y : StructureRep k n, IsModelOf σ y := by
  let cs : ChartedSpace (TorusCover k n) (TorusCover k n) := σ.chartedSpace
  have hm : IsManifold 𝓘(ℝ, TorusCover k n) ∞ (TorusCover k n) := σ.isManifold
  set χi : OpenPartialHomeomorph (TorusCover k n) (TorusCover k n) →
      OpenPartialHomeomorph (TorusCover k n) (ManifoldHalfSpace (k + n)) := fun c =>
    c.trans ((appendStab k n).toHomeomorph.toOpenPartialHomeomorph.trans (halfEmbed hkn)) with hχi
  set χc : ∀ (_ : 0 < k), HandleSphere k × (Fin n → ℝ) × unitInterval →
      OpenPartialHomeomorph (HandleSphere k × (Fin n → ℝ) × unitInterval)
        (ManifoldHalfSpace (k + n)) := fun hk x =>
    (chartAt (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))) x).trans
        (collarBase hk n).toOpenPartialHomeomorph with hχc
  set S : Set (OpenPartialHomeomorph (Target k n) (ManifoldHalfSpace (k + n))) :=
    {e | (∃ a, ∃ c ∈ σ.atlas, e = (intParam a).symm.trans (χi c)) ∨
      ∃ (a : Fin n → ℝ) (u₀ : HandleSphere k) (x : HandleSphere k × (Fin n → ℝ) × unitInterval),
        e = (colParam a u₀).symm.trans (χc (pos_of_handleSphere u₀) x)} with hS
  have si : ∀ c ∈ σ.atlas, ContMDiffOn 𝓘(ℝ, TorusCover k n) (manifoldModel (k + n)) ∞ (χi c)
      (χi c).source ∧
      ContMDiffOn (manifoldModel (k + n)) 𝓘(ℝ, TorusCover k n) ∞ (χi c).symm (χi c).target :=
    fun c hc => contMDiffOn_intChart σ hkn hc
  have sc : ∀ (hk : 0 < k) x, ContMDiffOn (collarModel k n) (manifoldModel (k + n)) ∞ (χc hk x)
      (χc hk x).source ∧
      ContMDiffOn (manifoldModel (k + n)) (collarModel k n) ∞ (χc hk x).symm (χc hk x).target := by
    intro hk x
    have l₁ := (collarEquiv hk n).contMDiff
    have l₂ := (collarEquiv hk n).symm.contMDiff
    constructor
    · exact l₁.comp_contMDiffOn (contMDiffOn_chart.mono fun y hy => hy.1)
    · exact contMDiffOn_chart_symm.comp (l₂.contMDiffOn (s := (χc hk x).target)) fun y hy => hy.2
  have cov : ∀ p : Target k n, ∃ e ∈ S, p ∈ e.source := by
    intro p
    choose t ht using fun i => QuotientAddGroup.mk_surjective (p.2 i)
    set a : Fin n → ℝ := fun i => t i - 1 / 2 with ha
    have hta : ∀ i, t i ∈ Ioo (a i) (a i + 1) := fun i => by
      constructor <;> simp only [ha] <;> linarith
    have htm : t ∈ (torusChart a).source := by
      simpa [torusChart, Set.mem_pi] using hta
    have hpt : p.2 = torusMk t := funext fun i => (ht i).symm
    have htg : p.2 ∈ (torusChart a).target := by
      rw [hpt]
      exact (torusChart a).map_source htm
    have hp₁ : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := norm_coe_disc_le p.1
    rcases hp₁.lt_or_eq with hp | hp
    · have htgt : p ∈ (intParam (k := k) a).target := ⟨hp, htg⟩
      set z := (intParam (k := k) a).symm p with hz
      obtain ⟨c, hc, hzc⟩ := σ.cover z
      refine ⟨_, Or.inl ⟨a, c, hc, rfl⟩, htgt, ?_⟩
      exact ⟨hzc, mem_univ _, mem_univ _⟩
    · have hne : (p.1 : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
        rw [← norm_pos_iff, hp]
        exact one_pos
      set u₀ : HandleSphere k := ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩ with hu
      have htgt : p ∈ (colParam a u₀).target := by
        refine ⟨?_, htg⟩
        rw [hp]
        norm_num
      refine ⟨_, Or.inr ⟨a, u₀, (colParam a u₀).symm p, rfl⟩, htgt, ?_⟩
      exact ⟨mem_chart_source _ _, mem_univ _⟩
  have tr : ∀ e ∈ S, ∀ e' ∈ S, ContMDiffOn (manifoldModel (k + n)) (manifoldModel (k + n)) ∞
      (e.symm.trans e') (e.symm.trans e').source := by
    rintro _ (⟨a, c, hc, rfl⟩ | ⟨a, u₀, x, rfl⟩) _ (⟨b, c', hc', rfl⟩ | ⟨b, u₁, x', rfl⟩)
    · refine contMDiffOn_transition (J := 𝓘(ℝ, TorusCover k n)) (J' := 𝓘(ℝ, TorusCover k n))
        _ _ _ _ (si c hc).2 (si c' hc').1 fun z hz => ?_
      exact (smoothAt_int_int hσ a b hz).contMDiffWithinAt
    · refine contMDiffOn_transition (J := 𝓘(ℝ, TorusCover k n)) (J' := collarModel k n)
        _ _ _ _ (si c hc).2 (sc _ x').1 fun z hz => ?_
      exact ((smoothAt_ofChartedSpace_right σ _ z).1
        (smoothAt_int_col hσ a b u₁ hz)).contMDiffWithinAt
    · refine contMDiffOn_transition (J := collarModel k n) (J' := 𝓘(ℝ, TorusCover k n))
        _ _ _ _ (sc _ x).2 (si c' hc').1 fun y hy => ?_
      exact ((smoothAt_ofChartedSpace_left σ _ y).1
        (smoothAt_col_int hσ a b u₀ hy)).contMDiffWithinAt
    · refine contMDiffOn_transition (J := collarModel k n) (J' := collarModel k n)
        _ _ _ _ (sc _ x).2 (sc _ x').1 fun y hy => ?_
      exact (contMDiffAt_col_col a b u₀ u₁ hy).contMDiffWithinAt
  obtain ⟨ρ, hρ⟩ := exists_diffStructure_of_atlas (I := manifoldModel (k + n)) S cov tr
  let _ := ρ.chartedSpace
  have := ρ.isManifold
  let M : CompactManifold.{0} (manifoldModel (k + n)) :=
    { carrier := Target k n
      charts := ρ.chartedSpace
      smooth := ρ.isManifold }
  have dint : ∀ (a : Fin n → ℝ) (z : TorusCover k n), z ∈ (intParam (k := k) a).source →
      IsLocalDiffeomorphAt 𝓘(ℝ, TorusCover k n) (manifoldModel (k + n)) ∞ (intParam a) z := by
    intro a z hz
    obtain ⟨c, hc, hzc⟩ := σ.cover z
    exact isLocalDiffeomorphAt_of_chart ρ (intParam a) (χi c)
      (hρ (Or.inl ⟨a, c, hc, rfl⟩)) (si c hc).1 (si c hc).2 hz ⟨hzc, mem_univ _, mem_univ _⟩
  have dcol : ∀ (a : Fin n → ℝ) (u₀ : HandleSphere k)
      (x : HandleSphere k × (Fin n → ℝ) × unitInterval), x ∈ (colParam a u₀).source →
      IsLocalDiffeomorphAt (collarModel k n) (manifoldModel (k + n)) ∞ (colParam a u₀) x := by
    intro a u₀ x hx
    have hk := pos_of_handleSphere u₀
    exact isLocalDiffeomorphAt_of_chart ρ (colParam a u₀) (χc hk x)
      (hρ (Or.inr ⟨a, u₀, x, rfl⟩)) (sc hk x).1 (sc hk x).2 hx ⟨mem_chart_source _ _, mem_univ _⟩
  have bd : ∀ p ∈ (manifoldModel (k + n)).boundary M,
      ‖((p : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
    intro p hp
    obtain ⟨e, he, hpe⟩ := cov p
    have h0 := (mem_boundary_iff_atlas (V := M) hkn (e := e) (hρ he) hpe).1 hp
    rcases he with ⟨a, c, hc, rfl⟩ | ⟨a, u₀, x, rfl⟩
    · refine absurd h0 ?_
      change Function.update (appendStab k n (c ((intParam a).symm p))) ⟨0, hkn⟩
        (Real.exp (appendStab k n (c ((intParam a).symm p)) ⟨0, hkn⟩)) ⟨0, hkn⟩ ≠ 0
      rw [Function.update_self]
      exact (Real.exp_pos _).ne'
    · set y := (colParam a u₀).symm p with hy
      have hpt : p ∈ (colParam a u₀).target := hpe.1
      have hys : (y.2.2 : ℝ) < 1 := ((colParam a u₀).map_target hpt).1
      have hyp : (collarPoint y : Target k n) = p := (colParam a u₀).right_inv hpt
      have h1 : (chartAt (EuclideanHalfSpace 1) x.2.2 y.2.2).1 0 = 0 := by
        refine Eq.trans ?_ h0
        exact (collarLinear_zero (n := n) (pos_of_handleSphere u₀)
          ((chartAt (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
            (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))) x y).1,
          (chartAt (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
            (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))) x y).2.1,
          (chartAt (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
            (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))) x y).2.2.1) hkn).symm
      have h2 : (y.2.2 : ℝ) = 0 := by
        change ((if (x.2.2 : ℝ) < 1 then IccLeftChart (0 : ℝ) 1 else IccRightChart (0 : ℝ) 1)
          y.2.2).1 0 = 0 at h1
        split_ifs at h1
        · change (y.2.2 : ℝ) - 0 = 0 at h1
          linarith
        · change 1 - (y.2.2 : ℝ) = 0 at h1
          linarith
      rw [← hyp, norm_collarPoint, h2]
      norm_num
  have dc : IsLocalDiffeomorph (collarModel k n) (manifoldModel (k + n)) ∞
      (fun a : collarDomain k n ⊤ => (collarPoint a.1 : M)) := by
    intro a
    refine IsLocalDiffeomorphAt.comp (K := manifoldModel (k + n)) (P := M)
      (isLocalDiffeomorphAt_opensVal (I := collarModel k n) (collarDomain k n ⊤) a)
      (dcol (fun i => a.1.2.1 i - 1 / 2) a.1.1 a.1 ⟨a.2.2, ?_⟩)
    have h : ∀ i, a.1.2.1 i ∈ Ioo (a.1.2.1 i - 1 / 2) (a.1.2.1 i - 1 / 2 + 1) := fun i => by
      constructor <;> linarith
    simpa [torusChart, Set.mem_pi] using h
  have rg : range (fun a : collarDomain k n ⊤ => (collarPoint a.1 : Target k n)) =
      collarImage k n ⊤ := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      have h₀ : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
      have h₁ : (a.1.2.2 : ℝ) < 1 := a.2.2
      exact ⟨a.1.1, trivial, 1 - (a.1.2.2 : ℝ) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨u, -, r, hr, hz⟩
      choose t ht using fun i => QuotientAddGroup.mk_surjective (z.2 i)
      have hs : 2 * (1 - r) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      refine ⟨⟨(u, t, ⟨2 * (1 - r), hs⟩), trivial, by
        change 2 * (1 - r) < 1
        linarith [hr.1]⟩, Prod.ext (Subtype.ext ?_) (funext ht)⟩
      change (1 - 2 * (1 - r) / 2) • (u : EuclideanSpace ℝ (Fin k)) = z.1
      rw [hz, show 1 - 2 * (1 - r) / 2 = r by ring]
  let C : Collar (M := M) (ContinuousMap.id (Target k n)) ⊤ :=
    { toFun := fun a => collarPoint a.1
      isLocalDiffeomorph := dc
      eq_iff := fun a b => collarPoint_eq_iff a.1 b.1
      map_toFun := fun _ => rfl
      range_toFun := rg }
  refine ⟨⟨M, ContinuousMap.id (Target k n), bd, C,
    ⟨ContinuousMap.HomotopyEquiv.refl (Target k n), rfl⟩⟩, Homeomorph.refl (Target k n), rfl, ?_⟩
  intro z hz
  refine dint (fun i => z.2 i - 1 / 2) z (mem_intParam_source.2 ⟨hz, fun i => ?_⟩)
  constructor <;> linarith

end Model

section Compress

def stepFn (u : ℝ) : ℝ := u / (1 + u * expNegInvGlue u)

theorem stepFn_den_pos (u : ℝ) : 0 < 1 + u * expNegInvGlue u := by
  rcases le_or_gt u 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h, mul_zero, add_zero]
    exact one_pos
  · have := mul_nonneg h.le (expNegInvGlue.nonneg u)
    linarith

theorem contDiff_stepFn : ContDiff ℝ ∞ stepFn :=
  contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff))
    fun u => (stepFn_den_pos u).ne'

theorem stepFn_of_nonpos {u : ℝ} (h : u ≤ 0) : stepFn u = u := by
  simp [stepFn, expNegInvGlue.zero_of_nonpos h]

theorem expNegInvGlue_of_pos {u : ℝ} (h : 0 < u) : expNegInvGlue u = Real.exp (-u⁻¹) := by
  simp [expNegInvGlue, not_le.2 h]

theorem expNegInvGlue_lt_one (u : ℝ) : expNegInvGlue u < 1 := by
  rcases le_or_gt u 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact one_pos
  · rw [expNegInvGlue_of_pos h, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (inv_pos.2 h)

theorem stepFn_lt_one (u : ℝ) : stepFn u < 1 := by
  rcases le_or_gt u 0 with h | h
  · rw [stepFn_of_nonpos h]
    exact lt_of_le_of_lt h one_pos
  · rw [stepFn, div_lt_one (stepFn_den_pos u), expNegInvGlue_of_pos h]
    have h₁ := Real.add_one_lt_exp (show -u⁻¹ ≠ 0 from neg_ne_zero.2 (inv_ne_zero h.ne'))
    have h₂ := mul_lt_mul_of_pos_left h₁ h
    rw [mul_add, mul_neg, mul_inv_cancel₀ h.ne', mul_one] at h₂
    linarith

theorem le_stepFn {u : ℝ} (h : 0 < u) : u / (1 + u) ≤ stepFn u := by
  refine div_le_div_of_nonneg_left h.le (stepFn_den_pos u) ?_
  have := mul_le_of_le_one_right h.le (expNegInvGlue_lt_one u).le
  linarith

theorem sq_mul_deriv_expNegInvGlue (u : ℝ) :
    u ^ 2 * deriv expNegInvGlue u = expNegInvGlue u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have he : expNegInvGlue =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with v hv
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hv)
    rw [he.deriv_eq, deriv_const, mul_zero, expNegInvGlue.zero_of_nonpos h.le]
  · rw [expNegInvGlue.zero_of_nonpos le_rfl]
    simp
  · have he : expNegInvGlue =ᶠ[𝓝 u] fun v => Real.exp (-v⁻¹) := by
      filter_upwards [Ioi_mem_nhds h] with v hv
      exact expNegInvGlue_of_pos hv
    have hd : HasDerivAt (fun v : ℝ => Real.exp (-v⁻¹)) (Real.exp (-u⁻¹) * -(-(u ^ 2)⁻¹)) u :=
      (hasDerivAt_inv h.ne').neg.exp
    rw [he.deriv_eq, hd.deriv, expNegInvGlue_of_pos h, neg_neg]
    field_simp

def stepFnDeriv (u : ℝ) : ℝ := (1 - expNegInvGlue u) / (1 + u * expNegInvGlue u) ^ 2

theorem hasDerivAt_stepFn (u : ℝ) : HasDerivAt stepFn (stepFnDeriv u) u := by
  have he : HasDerivAt expNegInvGlue (deriv expNegInvGlue u) u :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero u).hasDerivAt
  have h := (hasDerivAt_id u).div (((hasDerivAt_id u).mul he).const_add 1) (stepFn_den_pos u).ne'
  refine h.congr_deriv ?_
  unfold stepFnDeriv
  congr 1
  simp only [id_eq, Pi.mul_apply]
  linear_combination -(sq_mul_deriv_expNegInvGlue u)

theorem stepFnDeriv_pos (u : ℝ) : 0 < stepFnDeriv u :=
  div_pos (sub_pos.2 (expNegInvGlue_lt_one u)) (pow_pos (stepFn_den_pos u) 2)

theorem stepFnDeriv_of_nonpos {u : ℝ} (h : u ≤ 0) : stepFnDeriv u = 1 := by
  simp [stepFnDeriv, expNegInvGlue.zero_of_nonpos h]

def compress (a x : ℝ) : ℝ :=
  (1 - a) * stepFn ((x - a) / (1 - a)) - (1 - a) * stepFn ((-x - a) / (1 - a)) - x

variable {a : ℝ}

theorem contDiff_compress (a : ℝ) : ContDiff ℝ ∞ (compress a) :=
  ((contDiff_const.mul (contDiff_stepFn.comp ((contDiff_id.sub contDiff_const).div_const _))).sub
    (contDiff_const.mul (contDiff_stepFn.comp
      ((contDiff_id.neg.sub contDiff_const).div_const _)))).sub contDiff_id

theorem compress_neg (a x : ℝ) : compress a (-x) = -compress a x := by
  unfold compress
  rw [neg_neg]
  ring

theorem compress_of_le (h₁ : a < 1) {x : ℝ} (h : -a ≤ x) :
    compress a x = a + (1 - a) * stepFn ((x - a) / (1 - a)) := by
  have hb : 0 < 1 - a := by linarith
  have h' : (-x - a) / (1 - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  unfold compress
  rw [stepFn_of_nonpos h', mul_div_cancel₀ _ hb.ne']
  ring

theorem compress_eq_self (h₁ : a < 1) {x : ℝ} (h : |x| ≤ a) : compress a x = x := by
  obtain ⟨hl, hr⟩ := abs_le.1 h
  have hb : 0 < 1 - a := by linarith
  have h' : (x - a) / (1 - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  rw [compress_of_le h₁ hl, stepFn_of_nonpos h', mul_div_cancel₀ _ hb.ne']
  ring

theorem hasDerivAt_compress (a x : ℝ) (h₁ : a < 1) :
    HasDerivAt (compress a)
      (stepFnDeriv ((x - a) / (1 - a)) + stepFnDeriv ((-x - a) / (1 - a)) - 1) x := by
  have hb : 1 - a ≠ 0 := by
    have : 0 < 1 - a := by linarith
    exact this.ne'
  have d₁ : HasDerivAt (fun y => (y - a) / (1 - a)) (1 / (1 - a)) x :=
    ((hasDerivAt_id x).sub_const a).div_const _
  have d₂ : HasDerivAt (fun y => (-y - a) / (1 - a)) (-1 / (1 - a)) x :=
    ((hasDerivAt_id x).neg.sub_const a).div_const _
  have h := ((((hasDerivAt_stepFn _).comp x d₁).const_mul (1 - a)).sub
    (((hasDerivAt_stepFn _).comp x d₂).const_mul (1 - a))).sub (hasDerivAt_id x)
  refine h.congr_deriv ?_
  field_simp
  ring

theorem deriv_compress_pos (h₀ : 0 < a) (h₁ : a < 1) (x : ℝ) :
    0 < stepFnDeriv ((x - a) / (1 - a)) + stepFnDeriv ((-x - a) / (1 - a)) - 1 := by
  have hb : 0 < 1 - a := by linarith
  rcases le_total x 0 with h | h
  · have h' : (x - a) / (1 - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
    rw [stepFnDeriv_of_nonpos h']
    have := stepFnDeriv_pos ((-x - a) / (1 - a))
    linarith
  · have h' : (-x - a) / (1 - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
    rw [stepFnDeriv_of_nonpos h']
    have := stepFnDeriv_pos ((x - a) / (1 - a))
    linarith

theorem strictMono_compress (h₀ : 0 < a) (h₁ : a < 1) : StrictMono (compress a) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_compress a x h₁).deriv]
    exact deriv_compress_pos h₀ h₁ x

theorem abs_compress_lt_one (h₀ : 0 < a) (h₁ : a < 1) (x : ℝ) : |compress a x| < 1 := by
  have key : ∀ y : ℝ, 0 ≤ y → compress a y < 1 := fun y hy => by
    rw [compress_of_le h₁ (by linarith)]
    have := mul_lt_mul_of_pos_left (stepFn_lt_one ((y - a) / (1 - a))) (show 0 < 1 - a by linarith)
    linarith
  have h0 : compress a 0 = 0 := compress_eq_self h₁ (by simpa using h₀.le)
  have m := (strictMono_compress h₀ h₁).monotone
  rw [abs_lt]
  rcases le_total 0 x with h | h
  · have := m h
    exact ⟨by linarith, key x h⟩
  · have h' := key (-x) (by linarith)
    rw [compress_neg] at h'
    have := m h
    exact ⟨by linarith, by linarith⟩

theorem exists_compress_eq (h₀ : 0 < a) (h₁ : a < 1) {y : ℝ} (hy : |y| < 1) :
    ∃ x, compress a x = y := by
  have key : ∀ z : ℝ, 0 ≤ z → z < 1 → ∃ x, compress a x = z := by
    intro z hz hz1
    have hb : 0 < 1 - a := by linarith
    set c := (z - a) / (1 - a) with hc
    have hc1 : c < 1 := by
      rw [hc, div_lt_one hb]
      linarith
    set u := max (c / (1 - c)) 0 + 1 with hu
    have hu0 : 0 < u := by
      have := le_max_right (c / (1 - c)) 0
      linarith
    have hcu : c < u / (1 + u) := by
      have h1 : c / (1 - c) < u := by
        have := le_max_left (c / (1 - c)) 0
        linarith
      rw [div_lt_iff₀ (by linarith)] at h1
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    set x := a + (1 - a) * u with hx
    have hxa : -a ≤ x := by
      have := mul_pos hb hu0
      linarith
    have hxu : (x - a) / (1 - a) = u := by
      rw [hx, add_sub_cancel_left, mul_div_cancel_left₀ _ hb.ne']
    have hzx : z ≤ compress a x := by
      rw [compress_of_le h₁ hxa, hxu]
      have h2 := mul_le_mul_of_nonneg_left (hcu.le.trans (le_stepFn hu0)) hb.le
      rw [hc, mul_div_cancel₀ _ hb.ne'] at h2
      linarith
    have h0 : compress a 0 = 0 := compress_eq_self h₁ (by simpa using h₀.le)
    have hx0 : 0 ≤ x := by
      have := mul_pos hb hu0
      linarith
    obtain ⟨w, -, hw⟩ := intermediate_value_Icc hx0 (contDiff_compress a).continuous.continuousOn
      (show z ∈ Icc (compress a 0) (compress a x) by rw [h0]; exact ⟨hz, hzx⟩)
    exact ⟨w, hw⟩
  rcases le_total 0 y with h | h
  · exact key y h (lt_of_abs_lt hy)
  · obtain ⟨x, hx⟩ := key (-y) (by linarith) (lt_of_le_of_lt (neg_le_abs y) hy)
    exact ⟨-x, by rw [compress_neg, hx, neg_neg]⟩

def expand (a : ℝ) : ℝ → ℝ := Function.invFun (compress a)

theorem expand_compress (h₀ : 0 < a) (h₁ : a < 1) (x : ℝ) : expand a (compress a x) = x :=
  Function.leftInverse_invFun (strictMono_compress h₀ h₁).injective x

theorem compress_expand (h₀ : 0 < a) (h₁ : a < 1) {y : ℝ} (hy : |y| < 1) :
    compress a (expand a y) = y :=
  Function.invFun_eq (exists_compress_eq h₀ h₁ hy)

theorem contDiffAt_expand (h₀ : 0 < a) (h₁ : a < 1) {y : ℝ} (hy : |y| < 1) :
    ContDiffAt ℝ ∞ (expand a) y := by
  have ho : IsOpenMap (compress a) := by
    refine isOpenMap_iff_nhds_le.2 fun x => ?_
    have hs : HasStrictDerivAt (compress a)
        (stepFnDeriv ((x - a) / (1 - a)) + stepFnDeriv ((-x - a) / (1 - a)) - 1) x :=
      ((contDiff_compress a).contDiffAt.hasStrictDerivAt' (hasDerivAt_compress a x h₁) (by simp))
    exact (hs.map_nhds_eq (deriv_compress_pos h₀ h₁ x).ne').ge
  let e : PartialEquiv ℝ ℝ :=
    { toFun := compress a
      invFun := expand a
      source := univ
      target := {y | |y| < 1}
      map_source' := fun x _ => abs_compress_lt_one h₀ h₁ x
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => expand_compress h₀ h₁ x
      right_inv' := fun y hy => compress_expand h₀ h₁ hy }
  let E := OpenPartialHomeomorph.ofContinuousOpen e
    (contDiff_compress a).continuous.continuousOn ho isOpen_univ
  exact E.contDiffAt_symm_deriv (deriv_compress_pos h₀ h₁ (expand a y)).ne' hy
    (hasDerivAt_compress a _ h₁) (contDiff_compress a).contDiffAt

end Compress

section Classification

theorem exists_isStandard (k n : ℕ) (hkn : 0 < k + n) :
    ∃ y : StructureRep k n, IsStandard y ∧ IsModelOf (standardTorusStructure k n) y := by
  have hgood : IsGoodStructure (standardTorusStructure k n) := by
    refine ⟨fun a => ?_, fun z _ => Eventually.of_forall fun y => ?_⟩
    · have h : ContDiff ℝ ∞ (fun z : TorusCover k n => (z.1, z.2 + fun i => (a i : ℝ))) :=
        contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
      exact DiffStructure.smooth_ofChartedSpace h.contMDiff
    · have h : SmoothAt (standardTorusStructure k n) (standardTorusStructure k n) id y :=
        (smoothAt_ofChartedSpace_iff id y).2 contMDiffAt_id
      exact ⟨h, h⟩
  obtain ⟨y, hy⟩ := exists_isModelOf _ hgood hkn
  refine ⟨y, ?_, hy⟩
  obtain ⟨e, he, hloc⟩ := hy
  set A : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    ((LinearEquiv.smulOfUnit (Units.mk0 (modelRadius k) (modelRadius_pos k).ne') :
      EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k)).toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin k) ℝ) with hA
  set L : EuclideanSpace ℝ (Fin k) × (Fin n → ℝ) ≃ₜ TorusCover k n :=
    A.toHomeomorph.prodCongr (Homeomorph.refl (Fin n → ℝ)) with hL
  set f : openUnitBall k × (Fin n → ℝ) → EuclideanSpace ℝ (Fin k) × (Fin n → ℝ) :=
    Prod.map Subtype.val id with hf
  have hLf : ∀ p : openUnitBall k × (Fin n → ℝ),
      L (f p) = (WithLp.ofLp (modelRadius k • (p.1.1 : EuclideanSpace ℝ (Fin k))), p.2) :=
    fun p => rfl
  have hdom : ∀ p : openUnitBall k × (Fin n → ℝ), L (f p) ∈ modelDomain k n := fun p => by
    rw [hLf]
    change ‖modelRadius k • (p.1.1 : EuclideanSpace ℝ (Fin k))‖ < modelRadius k
    rw [norm_smul, Real.norm_of_nonneg (modelRadius_pos k).le]
    exact mul_lt_of_lt_one_right (modelRadius_pos k) (mem_ball_zero_iff.1 p.1.2)
  refine ⟨fun p => e.symm (modelMap (L (f p))), fun p => ?_, fun p => ?_⟩
  · have s₀ : IsLocalDiffeomorphAt ((𝓡 k).prod 𝓘(ℝ, Fin n → ℝ))
        ((𝓡 k).prod 𝓘(ℝ, Fin n → ℝ)) ∞ f p :=
      _root_.Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
        (isLocalDiffeomorphAt_opensVal (I := 𝓡 k) (openUnitBall k) p.1)
        ((Diffeomorph.refl 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ∞).isLocalDiffeomorph p.2)
    have n₁ : ContMDiff ((𝓡 k).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, TorusCover k n) ∞ L :=
      (A.contDiff.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd
    have n₂ : ContMDiff 𝓘(ℝ, TorusCover k n) ((𝓡 k).prod 𝓘(ℝ, Fin n → ℝ)) ∞ L.symm :=
      (A.symm.contDiff.comp contDiff_fst).contMDiff.prodMk contDiff_snd.contMDiff
    have m₁ := fun x => (smoothAt_ofChartedSpace_left (standardTorusStructure k n) L x).1
      ((smoothAt_ofChartedSpace_iff (I := (𝓡 k).prod 𝓘(ℝ, Fin n → ℝ))
        (J := 𝓘(ℝ, TorusCover k n)) L x).2 (n₁ x))
    have m₂ := fun x => (smoothAt_ofChartedSpace_right (standardTorusStructure k n) L.symm x).1
      ((smoothAt_ofChartedSpace_iff (I := 𝓘(ℝ, TorusCover k n))
        (J := (𝓡 k).prod 𝓘(ℝ, Fin n → ℝ)) L.symm x).2 (n₂ x))
    have s₁ := @isLocalDiffeomorphAt_homeomorph _ _ _ _ _ _ _ _ _ _
      ((𝓡 k).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, TorusCover k n)
      (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) (TorusCover k n) _ _ _
      (standardTorusStructure k n).chartedSpace L m₁ m₂ (f p)
    exact isLocalDiffeomorphAt_comp₃ (standardTorusStructure k n).chartedSpace f L
      (fun w => e.symm (modelMap w)) s₀ s₁ (hloc _ (hdom p))
  · change y.map (e.symm (modelMap (L (f p)))) = _
    rw [← he, e.apply_symm_apply]
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [modelMap_fst (hdom p), hLf]
    exact inv_smul_smul₀ (modelRadius_pos k).ne' _

end Classification

section Translation

variable {k n : ℕ}

theorem isGoodStructure_of_rel {σ : TorusCoverStructure k n} (hσ : IsRelTorusStructure σ) :
    IsGoodStructure σ := by
  refine ⟨fun a => ?_, fun z hz => ?_⟩
  · have h := σ.smooth_comap (latticeTranslation (k := k) a).isOpenEmbedding
    rwa [hσ.periodic a] at h
  · obtain ⟨U, hU, he⟩ := hσ.standard
    filter_upwards [U.isOpen.mem_nhds (hU hz)] with y hy
    exact ⟨smoothAt_of_restrict_eq _ _ U he hy, smoothAt_of_restrict_eq _ _ U he.symm hy⟩

theorem smoothAt_standard {f : TorusCover k n → TorusCover k n} {x : TorusCover k n}
    (h : ContDiffAt ℝ ∞ f x) :
    SmoothAt (standardTorusStructure k n) (standardTorusStructure k n) f x :=
  (smoothAt_ofChartedSpace_iff f x).2 h.contMDiffAt

theorem smoothAt_self {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] (σ : DiffStructure I M)
    (x : M) : SmoothAt σ σ id x := by
  let _ := σ.chartedSpace
  exact contMDiffAt_id

theorem isStandard_rel : IsRelTorusStructure (standardTorusStructure k n) where
  periodic a := by
    refine DiffStructure.comap_eq_of_smooth (g := (latticeTranslation (k := k) a).symm) _ ?_
      (latticeTranslation a).symm_apply_apply ?_
    · have h : ContDiff ℝ ∞ (fun z : TorusCover k n => (z.1, z.2 + fun i => (a i : ℝ))) :=
        contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
      exact DiffStructure.smooth_ofChartedSpace h.contMDiff
    · have h : ContDiff ℝ ∞ (fun z : TorusCover k n => (z.1, z.2 - fun i => (a i : ℝ))) :=
        contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
      have h' : (standardTorusStructure k n).Smooth (standardTorusStructure k n)
          (latticeTranslation (k := k) a).symm := by
        refine DiffStructure.smooth_ofChartedSpace (h.contMDiff.congr fun z => ?_)
        refine (latticeTranslation (k := k) a).injective ?_
        rw [(latticeTranslation a).apply_symm_apply]
        refine Prod.ext rfl ?_
        change z.2 = z.2 - (fun i => (a i : ℝ)) + fun i => (a i : ℝ)
        rw [sub_add_cancel]
      exact h'.smoothOn _
  standard := ⟨⊤, fun _ _ => trivial, rfl⟩

theorem comap_scaling_standard (l : ℕ) (hl : l ≠ 0) :
    (standardTorusStructure k n).comap (latticeScaling (k := k) l hl)
      (latticeScaling l hl).isOpenEmbedding = standardTorusStructure k n := by
  refine DiffStructure.comap_eq_of_smooth (g := (latticeScaling (k := k) l hl).symm) _ ?_
    (latticeScaling l hl).symm_apply_apply ?_
  · have h : ContDiff ℝ ∞ (fun z : TorusCover k n => (z.1, (l : ℝ) • z.2)) :=
      contDiff_fst.prodMk (contDiff_snd.const_smul _)
    exact DiffStructure.smooth_ofChartedSpace h.contMDiff
  · have h : ContDiff ℝ ∞ (fun z : TorusCover k n => (z.1, (l : ℝ)⁻¹ • z.2)) :=
      contDiff_fst.prodMk (contDiff_snd.const_smul _)
    have h' : (standardTorusStructure k n).Smooth (standardTorusStructure k n)
        (latticeScaling (k := k) l hl).symm := by
      refine DiffStructure.smooth_ofChartedSpace (h.contMDiff.congr fun z => ?_)
      refine (latticeScaling (k := k) l hl).injective ?_
      rw [(latticeScaling l hl).apply_symm_apply]
      refine Prod.ext rfl ?_
      change z.2 = (l : ℝ) • (l : ℝ)⁻¹ • z.2
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 hl)]
    exact h'.smoothOn _

theorem isCoveringInvariant_standard :
    StableSmoothing.IsCoveringInvariant (standardTorusStructure k n) := by
  intro l hl
  refine ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rw [comap_scaling_standard l hl]
  exact DiffStructure.comap_id _

theorem isGoodStructure_scaling {σ : TorusCoverStructure k n} (hσ : IsGoodStructure σ) (l : ℕ)
    (hl : l ≠ 0) : IsGoodStructure (σ.comap (latticeScaling (k := k) l hl)
      (latticeScaling l hl).isOpenEmbedding) := by
  set c := latticeScaling (k := k) (n := n) l hl with hc
  set τ := σ.comap c c.isOpenEmbedding with hτ
  have h₁ : τ.Smooth σ c := σ.smooth_comap c.isOpenEmbedding
  have h₂ : σ.Smooth τ c.symm := by
    have h : σ.SmoothOn τ (invFun c) (range c) := σ.smoothOn_invFun_comap c.isOpenEmbedding
    have he : invFun c = c.symm := funext fun z => by
      refine c.injective ?_
      rw [invFun_eq (c.surjective z), c.apply_symm_apply]
    rw [he, c.surjective.range_eq] at h
    exact smooth_of_smoothOn_univ h
  have s₁ : ∀ x, SmoothAt (standardTorusStructure k n) (standardTorusStructure k n) c x := fun x =>
    smoothAt_standard (contDiff_fst.prodMk (contDiff_snd.const_smul (l : ℝ))).contDiffAt
  have s₂ : ∀ x, SmoothAt (standardTorusStructure k n) (standardTorusStructure k n) c.symm x := by
    intro x
    have h : ContDiff ℝ ∞ (fun z : TorusCover k n => (z.1, (l : ℝ)⁻¹ • z.2)) :=
      contDiff_fst.prodMk (contDiff_snd.const_smul _)
    refine smoothAt_standard (h.contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_))
    refine c.injective ?_
    rw [c.apply_symm_apply]
    refine Prod.ext rfl ?_
    change z.2 = (l : ℝ) • (l : ℝ)⁻¹ • z.2
    rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 hl)]
  refine ⟨fun a => ?_, fun z hz => ?_⟩
  · have h : latticeTranslation (k := k) a =
        ((c.trans (latticeTranslation fun i => (l : ℤ) * a i)).trans c.symm) := by
      refine Homeomorph.ext fun z => c.injective ?_
      change c (latticeTranslation a z) =
        c (c.symm (latticeTranslation (fun i => (l : ℤ) * a i) (c z)))
      rw [c.apply_symm_apply]
      refine Prod.ext rfl (funext fun i => ?_)
      change (l : ℝ) * (z.2 i + (a i : ℝ)) = (l : ℝ) * z.2 i + (((l : ℤ) * a i : ℤ) : ℝ)
      push_cast
      ring
    rw [h]
    exact h₂.comp ((hσ.translation _).comp h₁)
  · have hz' : 1 ≤ ‖(c z).1‖ := hz
    filter_upwards [c.continuous.continuousAt.eventually (hσ.standard _ hz')] with y hy
    constructor
    · have h := (s₂ (c y)).comp (hy.1.comp (f := c) (smooth_iff_smoothAt.1 h₁ y))
      exact h.congr (Eventually.of_forall fun w => (c.symm_apply_apply w).symm)
    · have h := (smooth_iff_smoothAt.1 h₂ (c y)).comp (hy.2.comp (f := c) (s₁ y))
      exact h.congr (Eventually.of_forall fun w => (c.symm_apply_apply w).symm)

theorem isStructureCover_of_isModelOf {σ : TorusCoverStructure k n}
    (l : ℕ) (hl : l ≠ 0) {y y' : StructureRep k n} (hy : IsModelOf σ y)
    (hy' : IsModelOf (σ.comap (latticeScaling (k := k) l hl)
      (latticeScaling l hl).isOpenEmbedding) y') : IsStructureCover (fun _ => l) y' y := by
  set c := latticeScaling (k := k) (n := n) l hl with hc
  set τ := σ.comap c c.isOpenEmbedding with hτ
  have h₁ : τ.Smooth σ c := σ.smooth_comap c.isOpenEmbedding
  have h₂ : σ.Smooth τ c.symm := by
    have h : σ.SmoothOn τ (invFun c) (range c) := σ.smoothOn_invFun_comap c.isOpenEmbedding
    have he : invFun c = c.symm := funext fun z => by
      refine c.injective ?_
      rw [invFun_eq (c.surjective z), c.apply_symm_apply]
    rw [he, c.surjective.range_eq] at h
    exact smooth_of_smoothOn_univ h
  obtain ⟨e, he, hloc⟩ := hy
  obtain ⟨e', he', hloc'⟩ := hy'
  set p : y'.manifold → y.manifold := fun q => e.symm (coverMap (fun _ => l) (e' q)) with hp
  have hmap : ∀ q, y.map (p q) = coverMap (fun _ => l) (y'.map q) := fun q => by
    rw [← he, ← he']
    exact e.apply_symm_apply _
  have hcm : ∀ z : TorusCover k n,
      coverMap (fun _ => l) (modelMap z) = modelMap (c z) := fun z => by
    refine Prod.ext rfl (funext fun i => ?_)
    change l • (z.2 i : AddCircle (1 : ℝ)) = (((l : ℝ) * z.2 i : ℝ) : AddCircle (1 : ℝ))
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  refine ⟨p, ?_, hmap, fun a z haz => ⟨e'.symm z, ⟨?_, ?_⟩, fun q hq => ?_⟩⟩
  rotate_left
  · change e.symm (coverMap (fun _ => l) (e' (e'.symm z))) = a
    rw [e'.apply_symm_apply, ← haz, ← he, e.symm_apply_apply]
  · rw [← he']
    exact e'.apply_symm_apply z
  · rw [← hq.2, ← he', e'.symm_apply_apply]
  intro q
  rcases (norm_coe_disc_le (y'.map q).1).lt_or_eq with hq | hq
  · set x := y'.map q with hx
    choose t ht using fun i => QuotientAddGroup.mk_surjective (x.2 i)
    set z : TorusCover k n :=
      (WithLp.ofLp (modelRadius k • (x.1 : EuclideanSpace ℝ (Fin k))), t) with hz
    have hzd : z ∈ modelDomain k n := by
      change ‖modelRadius k • (x.1 : EuclideanSpace ℝ (Fin k))‖ < modelRadius k
      rw [norm_smul, Real.norm_of_nonneg (modelRadius_pos k).le]
      exact mul_lt_of_lt_one_right (modelRadius_pos k) hq
    have hmz : modelMap z = x := by
      refine Prod.ext (Subtype.ext ?_) (funext ht)
      rw [modelMap_fst hzd]
      exact inv_smul_smul₀ (modelRadius_pos k).ne' _
    have hcz : c z ∈ modelDomain k n := hzd
    have hqz : e'.symm (modelMap z) = q := by
      rw [hmz, hx, ← he', e'.symm_apply_apply]
    let _ := τ.chartedSpace
    have g' := hloc' z hzd
    have hinv := g'.localInverse_isLocalDiffeomorphAt
    have hz1 : g'.localInverse (e'.symm (modelMap z)) = z :=
      g'.localInverse_left_inv g'.localInverse_mem_target
    have hev := g'.localInverse_eventuallyEq_right
    rw [hqz] at hinv hz1 hev
    have m := isLocalDiffeomorphAt_of_inverseOn τ σ c c.symm univ univ isOpen_univ isOpen_univ
        (mapsTo_univ _ _) (mapsTo_univ _ _) (fun w _ => c.symm_apply_apply w)
        (fun w _ => c.apply_symm_apply w) (fun w _ => smooth_iff_smoothAt.1 h₁ w)
        (fun w _ => smooth_iff_smoothAt.1 h₂ w) (mem_univ z)
    refine isLocalDiffeomorphAt_chain (I₂ := 𝓘(ℝ, TorusCover k n))
      (I₃ := 𝓘(ℝ, TorusCover k n)) y'.manifold.charts τ.chartedSpace σ.chartedSpace
      y.manifold.charts g'.localInverse c (fun w => e.symm (modelMap w)) hinv ?_ ?_ ?_
    · rw [hz1]
      exact m
    · rw [hz1]
      exact hloc (c z) hcz
    · filter_upwards [hev] with w hw
      change e'.symm (modelMap (g'.localInverse w)) = w at hw
      change e.symm (coverMap (fun _ => l) (e' w)) = e.symm (modelMap (c (g'.localInverse w)))
      rw [← hcm]
      conv_lhs => rw [← hw, e'.apply_symm_apply]
  · have hq' : 1 / 2 < ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ := by
      rw [hq]
      norm_num
    obtain ⟨a, ha⟩ := exists_collar_eq y' hq'
    set F : (HandleSphere k × (Fin n → ℝ) × unitInterval) ≃ₘ⟮collarModel k n, collarModel k n⟯
        (HandleSphere k × (Fin n → ℝ) × unitInterval) :=
      (Diffeomorph.refl (𝓡 (k - 1)) (HandleSphere k) ∞).prodCongr
        (((LinearEquiv.smulOfUnit (Units.mk0 (l : ℝ) (Nat.cast_ne_zero.2 hl)) :
          (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearEquiv.toDiffeomorph).prodCongr
          (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)) with hF
    set Sc : collarDomain k n ⊤ → collarDomain k n ⊤ := fun b => ⟨F b.1, trivial, b.2.2⟩ with hSc
    have hScc : Continuous Sc :=
      Continuous.subtype_mk (F.continuous.comp continuous_subtype_val) _
    have hcomm : ∀ b, p (y'.collar.toFun b) = y.collar.toFun (Sc b) := fun b => by
      apply e.injective
      change e (e.symm (coverMap (fun _ => l) (e' (y'.collar.toFun b)))) =
        e (y.collar.toFun (Sc b))
      rw [e.apply_symm_apply, he, he', y'.collar.map_toFun, y.collar.map_toFun]
      refine Prod.ext rfl (funext fun i => ?_)
      change l • (b.1.2.1 i : AddCircle (1 : ℝ)) =
        (((l : ℝ) * b.1.2.1 i : ℝ) : AddCircle (1 : ℝ))
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
    have hSd : IsLocalDiffeomorphAt (collarModel k n) (collarModel k n) ∞ Sc a := by
      have v₁ := isLocalDiffeomorphAt_opensVal (I := collarModel k n) (collarDomain k n ⊤) a
      have v₂ := isLocalDiffeomorphAt_opensVal (I := collarModel k n) (collarDomain k n ⊤) (Sc a)
      have hinv := v₂.localInverse_isLocalDiffeomorphAt
      have hF' := F.isLocalDiffeomorph a.1
      have hev : ∀ᶠ b in 𝓝 a, v₂.localInverse (Sc b).1 = Sc b :=
        hScc.continuousAt.eventually v₂.localInverse_eventuallyEq_left
      refine isLocalDiffeomorphAt_chain (I₂ := collarModel k n) (I₃ := collarModel k n)
        inferInstance inferInstance inferInstance inferInstance Subtype.val F v₂.localInverse
        v₁ hF' hinv ?_
      filter_upwards [hev] with b hb
      exact hb.symm
    have c' := y'.collar.isLocalDiffeomorph a
    have hinv := c'.localInverse_isLocalDiffeomorphAt
    have ha1 : c'.localInverse (y'.collar.toFun a) = a :=
      c'.localInverse_left_inv c'.localInverse_mem_target
    have hev := c'.localInverse_eventuallyEq_right
    rw [ha] at hinv ha1 hev
    refine isLocalDiffeomorphAt_chain (I₂ := collarModel k n) (I₃ := collarModel k n)
      y'.manifold.charts inferInstance inferInstance y.manifold.charts c'.localInverse Sc
      y.collar.toFun hinv ?_ ?_ ?_
    · rw [ha1]
      exact hSd
    · rw [ha1]
      exact y.collar.isLocalDiffeomorph (Sc a)
    · filter_upwards [hev] with w hw
      change y'.collar.toFun (c'.localInverse w) = w at hw
      rw [← hcomm, hw]

theorem exists_descend {X : Type*} [TopologicalSpace X] (φ : X × TorusCover k n → TorusCover k n)
    (hφ : Continuous φ)
    (heq : ∀ x (a : Fin n → ℤ) z, φ (x, latticeTranslation a z) = latticeTranslation a (φ (x, z)))
    (hid : ∀ x z, 1 ≤ ‖z.1‖ → φ (x, z) = z) :
    ∃ Φ : X × Target k n → Target k n, Continuous Φ ∧
      (∀ x z, z ∈ modelDomain k n → Φ (x, modelMap z) = modelMap (φ (x, z))) ∧
      ∀ x p, 1 / 2 < ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ → Φ (x, p) = p := by
  have hR := modelRadius_pos k
  set w : Disc k × (Fin n → ℝ) → TorusCover k n := fun b =>
    (WithLp.ofLp (modelRadius k • (b.1 : EuclideanSpace ℝ (Fin k))), b.2) with hw
  have hwc : Continuous w :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).comp
      ((continuous_subtype_val.comp continuous_fst).const_smul (modelRadius k))).prodMk
        continuous_snd
  have out : ∀ (x : X) (b : Disc k × (Fin n → ℝ)),
      1 / 2 < ‖(b.1 : EuclideanSpace ℝ (Fin k))‖ → modelMap (φ (x, w b)) = (b.1, torusMk b.2) := by
    intro x b hb
    have h₁ : 1 ≤ ‖(w b).1‖ := by
      refine one_le_norm_of_lt ?_
      change modelRadius k / 2 < ‖modelRadius k • (b.1 : EuclideanSpace ℝ (Fin k))‖
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    rw [hid x _ h₁]
    refine Prod.ext (Subtype.ext ?_) rfl
    change (discPoint ((modelRadius k)⁻¹ • (modelRadius k •
      (b.1 : EuclideanSpace ℝ (Fin k))))).1 = _
    rw [inv_smul_smul₀ hR.ne', discPoint_of_le (norm_coe_disc_le _)]
  set F : X × (Disc k × (Fin n → ℝ)) → Target k n := fun b =>
    if ‖(b.2.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 3 / 4 then modelMap (φ (b.1, w b.2))
    else (b.2.1, torusMk b.2.2) with hF
  have hmm : Continuous (modelMap : TorusCover k n → Target k n) :=
    (continuous_discPoint.comp (((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
      continuous_fst).const_smul (modelRadius k)⁻¹)).prodMk
        ((continuous_torusMk n).comp continuous_snd)
  have hFc : Continuous F := by
    refine Continuous.if_le (hmm.comp (hφ.comp (continuous_fst.prodMk (hwc.comp continuous_snd))))
      ((continuous_fst.comp continuous_snd).prodMk ((continuous_torusMk n).comp
        (continuous_snd.comp continuous_snd))) (continuous_norm.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_snd))) continuous_const fun b hb => ?_
    refine out b.1 b.2 ?_
    rw [hb]
    norm_num
  set q : X × (Disc k × (Fin n → ℝ)) → X × Target k n :=
    Prod.map id (Prod.map id torusMk) with hq
  have hqq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap
      (IsOpenQuotientMap.piMap fun _ : Fin n => QuotientAddGroup.isOpenQuotientMap_mk))
  have hcompat : ∀ b b', q b = q b' → F b = F b' := by
    rintro ⟨x, v, t⟩ ⟨x', v', t'⟩ h
    have h₁ : x = x' := congrArg Prod.fst h
    have h₂ : v = v' := congrArg (fun p => p.2.1) h
    have ht : torusMk t = torusMk t' := congrArg (fun p => p.2.2) h
    subst h₁ h₂
    obtain ⟨a, ha⟩ := exists_eventually_eq_add_intCast (X := Unit) (f := fun _ => t')
      (g := fun _ => t) (x := ()) continuousAt_const continuousAt_const
      (Eventually.of_forall fun _ => ht.symm)
    have ha' : t' = t + fun i => (a i : ℝ) := ha.self_of_nhds
    have hwt : w (v, t') = latticeTranslation a (w (v, t)) := Prod.ext rfl ha'
    simp only [hF]
    split_ifs with hv
    · rw [hwt, heq]
      refine Prod.ext rfl ?_
      exact (torusMk_add_intCast _ a).symm
    · exact Prod.ext rfl ht
  set Φ : X × Target k n → Target k n := fun p => F (surjInv hqq.surjective p) with hΦ
  have hΦq : ∀ b, Φ (q b) = F b := fun b => hcompat _ _ (surjInv_eq hqq.surjective _)
  have hΦc : Continuous Φ := by
    refine hqq.isQuotientMap.continuous_iff.2 (hFc.congr fun b => (hΦq b).symm)
  have big : ∀ x (b : Disc k × (Fin n → ℝ)), 1 / 2 < ‖(b.1 : EuclideanSpace ℝ (Fin k))‖ →
      F (x, b) = (b.1, torusMk b.2) := fun x b hb => by
    simp only [hF]
    split_ifs
    · exact out x b hb
    · rfl
  have small : ∀ x (b : Disc k × (Fin n → ℝ)), ‖(b.1 : EuclideanSpace ℝ (Fin k))‖ < 1 →
      F (x, b) = modelMap (φ (x, w b)) := fun x b hb => by
    simp only [hF]
    split_ifs with h
    · rfl
    · exact (out x b (by
        push Not at h
        linarith)).symm
  refine ⟨Φ, hΦc, fun x z hz => ?_, fun x p hp => ?_⟩
  · set b : Disc k × (Fin n → ℝ) := ((modelMap z).1, z.2) with hb
    have hb1 : ‖(b.1 : EuclideanSpace ℝ (Fin k))‖ < 1 := by
      rw [hb, modelMap_fst hz]
      exact norm_scaled_lt hz
    have hwb : w b = z := by
      refine Prod.ext ?_ rfl
      change WithLp.ofLp (modelRadius k • ((modelMap z).1 : EuclideanSpace ℝ (Fin k))) = z.1
      rw [modelMap_fst hz, smul_inv_smul₀ hR.ne']
    change Φ (q (x, b)) = _
    rw [hΦq, small x b hb1, hwb]
  · choose t ht using fun i => QuotientAddGroup.mk_surjective (p.2 i)
    have hpq : (x, p) = q (x, (p.1, t)) := Prod.ext rfl (Prod.ext rfl (funext fun i => (ht i).symm))
    have h₁ : Φ (x, p) = (p.1, torusMk t) := by rw [hpq, hΦq, big x (p.1, t) hp]
    exact h₁.trans (congrArg Prod.snd hpq).symm

theorem sEquiv_of_relTorusEquivalent {σ τ : TorusCoverStructure k n} {y y' : StructureRep k n}
    (hy : IsModelOf σ y) (hy' : IsModelOf τ y') (hr : RelTorusEquivalent σ τ) : SEquiv y y' := by
  obtain ⟨h, hper, hid, hcomap⟩ := hr
  have s₁ : σ.Smooth τ h := by
    have := τ.smooth_comap h.isOpenEmbedding
    rwa [hcomap] at this
  have s₂ : τ.Smooth σ h.symm := by
    have h0 : τ.SmoothOn (τ.comap h h.isOpenEmbedding) (invFun h) (range h) :=
      τ.smoothOn_invFun_comap h.isOpenEmbedding
    have he : invFun h = h.symm := funext fun z => by
      refine h.injective ?_
      rw [invFun_eq (h.surjective z), h.apply_symm_apply]
    rw [he, h.surjective.range_eq, hcomap] at h0
    exact smooth_of_smoothOn_univ h0
  have hid' : ∀ z : TorusCover k n, 1 ≤ ‖z.1‖ → h.symm z = z := fun z hz =>
    h.symm_apply_eq.2 (hid z hz).symm
  have hper' : ∀ (a : Fin n → ℤ) z, h.symm (latticeTranslation a z) =
      latticeTranslation a (h.symm z) := fun a z => by
    refine h.symm_apply_eq.2 ?_
    rw [hper, h.apply_symm_apply]
  have hR := modelRadius_pos k
  have dom : ∀ f : TorusCover k n ≃ₜ TorusCover k n, (∀ z, 1 ≤ ‖z.1‖ → f z = z) →
      ∀ z ∈ modelDomain k n, f z ∈ modelDomain k n := by
    intro f hf z hz
    by_contra hc
    have h₁ : 1 ≤ ‖(f z).1‖ := by
      refine one_le_norm_of_lt ?_
      change ¬‖WithLp.toLp 2 (f z).1‖ < modelRadius k at hc
      push Not at hc
      linarith
    have h₂ : f z = z := f.injective (hf _ h₁)
    rw [h₂] at hc
    exact hc hz
  have build : ∀ f : TorusCover k n ≃ₜ TorusCover k n, (∀ z, 1 ≤ ‖z.1‖ → f z = z) →
      (∀ (a : Fin n → ℤ) z, f (latticeTranslation a z) = latticeTranslation a (f z)) →
      ∃ Φ : unitInterval × Target k n → Target k n, Continuous Φ ∧
        (∀ z ∈ modelDomain k n, Φ (0, modelMap z) = modelMap (f z)) ∧
        (∀ z ∈ modelDomain k n, Φ (1, modelMap z) = modelMap z) ∧
        ∀ s p, 1 / 2 < ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ → Φ (s, p) = p := by
    intro f hf hfp
    set φ : unitInterval × TorusCover k n → TorusCover k n := fun x =>
      (1 - (x.1 : ℝ)) • f x.2 + (x.1 : ℝ) • x.2 with hφ
    have hφc : Continuous φ :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (f.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)
    have htr : ∀ (a : Fin n → ℤ) (z : TorusCover k n),
        latticeTranslation a z = z + (0, fun i => (a i : ℝ)) := fun a z =>
      Prod.ext (add_zero z.1).symm rfl
    obtain ⟨Φ, hc, h₁, h₂⟩ := exists_descend φ hφc (fun s a z => by
      simp only [hφ, hfp]
      rw [htr, htr, htr]
      module) (fun s z hz => by
      simp only [hφ, hf z hz]
      module)
    refine ⟨Φ, hc, fun z hz => ?_, fun z hz => ?_, h₂⟩
    · rw [h₁ 0 z hz]
      congr 1
      simp [hφ]
    · rw [h₁ 1 z hz]
      congr 1
      simp [hφ]
  obtain ⟨Φ, Φc, Φ0, Φ1, Φid⟩ := build h hid hper
  obtain ⟨Ψ, Ψc, Ψ0, _, Ψid⟩ := build h.symm hid' hper'
  have pre : ∀ p : Target k n, ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ < 1 →
      ∃ z ∈ modelDomain k n, modelMap z = p := by
    intro p hp
    choose t ht using fun i => QuotientAddGroup.mk_surjective (p.2 i)
    have hzd : ((WithLp.ofLp (modelRadius k • (p.1 : EuclideanSpace ℝ (Fin k))), t) :
        TorusCover k n) ∈ modelDomain k n := by
      change ‖modelRadius k • (p.1 : EuclideanSpace ℝ (Fin k))‖ < modelRadius k
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR hp
    refine ⟨_, hzd, Prod.ext (Subtype.ext ?_) (funext ht)⟩
    rw [modelMap_fst hzd]
    exact inv_smul_smul₀ hR.ne' _
  have half : ∀ p : Target k n, ¬‖(p.1 : EuclideanSpace ℝ (Fin k))‖ < 1 →
      1 / 2 < ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := fun p hp => by
    push Not at hp
    linarith
  have ΨΦ : ∀ p, Ψ (0, Φ (0, p)) = p := by
    intro p
    by_cases hp : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ < 1
    · obtain ⟨z, hz, rfl⟩ := pre p hp
      rw [Φ0 z hz, Ψ0 _ (dom h hid z hz), h.symm_apply_apply]
    · rw [Φid 0 p (half p hp), Ψid 0 p (half p hp)]
  have ΦΨ : ∀ p, Φ (0, Ψ (0, p)) = p := by
    intro p
    by_cases hp : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ < 1
    · obtain ⟨z, hz, rfl⟩ := pre p hp
      rw [Ψ0 z hz, Φ0 _ (dom h.symm hid' z hz), h.apply_symm_apply]
    · rw [Ψid 0 p (half p hp), Φid 0 p (half p hp)]
  have Φ1' : ∀ p, Φ (1, p) = p := by
    intro p
    by_cases hp : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ < 1
    · obtain ⟨z, hz, rfl⟩ := pre p hp
      exact Φ1 z hz
    · exact Φid 1 p (half p hp)
  obtain ⟨e, he, hloc⟩ := hy
  obtain ⟨e', he', hloc'⟩ := hy'
  set G : y.manifold → y'.manifold := fun q => e'.symm (Φ (0, e q)) with hG
  set G' : y'.manifold → y.manifold := fun q => e.symm (Ψ (0, e' q)) with hG'
  have left : ∀ q, G' (G q) = q := fun q => by
    simp only [hG, hG', e'.apply_symm_apply, ΨΦ, e.symm_apply_apply]
  have right : ∀ q, G (G' q) = q := fun q => by
    simp only [hG, hG', e.apply_symm_apply, ΦΨ, e'.symm_apply_apply]
  have Gd : IsLocalDiffeomorph (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ G := by
    intro q
    rcases (norm_coe_disc_le (y.map q).1).lt_or_eq with hq | hq
    · obtain ⟨z, hz, hmz⟩ := pre _ hq
      have hqz : e.symm (modelMap z) = q := by
        rw [hmz, ← he, e.symm_apply_apply]
      let _ := σ.chartedSpace
      have g := hloc z hz
      have hinv := g.localInverse_isLocalDiffeomorphAt
      have hz1 : g.localInverse (e.symm (modelMap z)) = z :=
        g.localInverse_left_inv g.localInverse_mem_target
      have hev := g.localInverse_eventuallyEq_right
      rw [hqz] at hinv hz1 hev
      have m := isLocalDiffeomorphAt_of_inverseOn σ τ h h.symm univ univ isOpen_univ isOpen_univ
          (mapsTo_univ _ _) (mapsTo_univ _ _) (fun w _ => h.symm_apply_apply w)
          (fun w _ => h.apply_symm_apply w) (fun w _ => smooth_iff_smoothAt.1 s₁ w)
          (fun w _ => smooth_iff_smoothAt.1 s₂ w) (mem_univ z)
      refine isLocalDiffeomorphAt_chain (I₂ := 𝓘(ℝ, TorusCover k n))
        (I₃ := 𝓘(ℝ, TorusCover k n)) y.manifold.charts σ.chartedSpace τ.chartedSpace
        y'.manifold.charts g.localInverse h (fun w => e'.symm (modelMap w)) hinv ?_ ?_ ?_
      · rw [hz1]
        exact m
      · rw [hz1]
        exact hloc' (h z) (dom h hid z hz)
      · have hO : IsOpen (modelDomain k n) := isOpen_lt (continuous_norm.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp continuous_fst)) continuous_const
        have hmem : ∀ᶠ w in 𝓝 q, g.localInverse w ∈ modelDomain k n := by
          have hc := g.continuousAt_localInverse
          rw [hqz] at hc
          refine hc.preimage_mem_nhds (hO.mem_nhds ?_)
          rw [hz1]
          exact hz
        filter_upwards [hev, hmem] with w hw hwd
        change e.symm (modelMap (g.localInverse w)) = w at hw
        change e'.symm (Φ (0, e w)) = e'.symm (modelMap (h (g.localInverse w)))
        rw [← Φ0 _ hwd]
        conv_lhs => rw [← hw, e.apply_symm_apply]
    · have hq' : 1 / 2 < ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ := by
        rw [hq]
        norm_num
      obtain ⟨a, ha⟩ := exists_collar_eq y hq'
      have hcomm : ∀ b, G (y.collar.toFun b) = y'.collar.toFun b := fun b => by
        apply e'.injective
        have hb : e (y.collar.toFun b) = collarPoint b.1 := by
          rw [he, y.collar.map_toFun]
        have hb' : e' (y'.collar.toFun b) = collarPoint b.1 := by
          rw [he', y'.collar.map_toFun]
        have hn : 1 / 2 < ‖((collarPoint b.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ := by
          have h₁ : (b.1.2.2 : ℝ) < 1 := b.2.2
          rw [norm_collarPoint]
          linarith
        change e' (e'.symm (Φ (0, e (y.collar.toFun b)))) = e' (y'.collar.toFun b)
        rw [e'.apply_symm_apply, hb, hb', Φid 0 _ hn]
      have c := y.collar.isLocalDiffeomorph a
      have hinv := c.localInverse_isLocalDiffeomorphAt
      have ha1 : c.localInverse (y.collar.toFun a) = a :=
        c.localInverse_left_inv c.localInverse_mem_target
      have hev := c.localInverse_eventuallyEq_right
      rw [ha] at hinv ha1 hev
      refine isLocalDiffeomorphAt_chain (I₂ := collarModel k n) (I₃ := collarModel k n)
        y.manifold.charts inferInstance inferInstance y'.manifold.charts c.localInverse id
        y'.collar.toFun hinv ((Diffeomorph.refl (collarModel k n) _ ∞).isLocalDiffeomorph _) ?_ ?_
      · change IsLocalDiffeomorphAt (collarModel k n) (manifoldModel (k + n)) ∞ y'.collar.toFun
          (c.localInverse q)
        rw [ha1]
        exact y'.collar.isLocalDiffeomorph a
      · filter_upwards [hev] with w hw
        change y.collar.toFun (c.localInverse w) = w at hw
        change G w = y'.collar.toFun (c.localInverse w)
        rw [← hcomm, hw]
  let D : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold :=
    { toFun := G
      invFun := G'
      left_inv := left
      right_inv := right
      contMDiff_toFun := Gd.contMDiff
      contMDiff_invFun := contMDiff_of_isLocalDiffeomorph_inverse Gd G' left right }
  have hmap : ∀ q, y'.map (D q) = Φ (0, y.map q) := fun q => by
    change y'.map (e'.symm (Φ (0, e q))) = _
    rw [← he', ← he]
    exact e'.apply_symm_apply _
  have hcol : ∀ b, D (y.collar.toFun b) = y'.collar.toFun b := fun b => by
    apply e'.injective
    have hb : y.map (y.collar.toFun b) = collarPoint b.1 := y.collar.map_toFun b
    have hb' : e' (y'.collar.toFun b) = collarPoint b.1 := by
      rw [he', y'.collar.map_toFun]
    have hn : 1 / 2 < ‖((y.map (y.collar.toFun b)).1 : EuclideanSpace ℝ (Fin k))‖ :=
      norm_eq_of_collar
    change e' (D (y.collar.toFun b)) = e' (y'.collar.toFun b)
    rw [he', hmap, Φid 0 _ hn, hb, ← hb', he']
  refine ⟨D, fun b _ => hcol b, ⟨?_⟩⟩
  exact
    { toFun := fun x => Φ (x.1, y.map x.2)
      continuous_toFun := Φc.comp (continuous_fst.prodMk (y.map.continuous.comp continuous_snd))
      map_zero_left := fun q => (hmap q).symm
      map_one_left := fun q => Φ1' _
      prop' := fun s q hq => by
        have hn := collar_norm_of_mem_range (image_subset_range _ _ hq)
        change Φ (s, y.map q) = y'.map (D q)
        rw [hmap, Φid s _ hn, Φid 0 _ hn] }

end Translation

section Compression

variable {k n : ℕ}

theorem exists_standard_margin {σ : TorusCoverStructure k n} (hσ : IsGoodStructure σ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z : TorusCover k n, 1 - δ < ‖z.1‖ →
      SmoothAt σ (standardTorusStructure k n) id z ∧
        SmoothAt (standardTorusStructure k n) σ id z := by
  set P : TorusCover k n → Prop := fun z => SmoothAt σ (standardTorusStructure k n) id z ∧
    SmoothAt (standardTorusStructure k n) σ id z with hP
  set V : Set (TorusCover k n) := {z | ∀ᶠ y in 𝓝 z, P y} with hV
  have hVo : IsOpen V := isOpen_setOfPred_eventually_nhds
  have hA : ∀ z : TorusCover k n, 1 ≤ ‖z.1‖ → z ∈ V := hσ.standard
  have htr : ∀ (a : Fin n → ℤ) z, z ∈ V → latticeTranslation a z ∈ V := by
    intro a z hz
    have key : ∀ y, P y → P (latticeTranslation a y) := by
      intro y hy
      have inv : ∀ w : TorusCover k n,
          latticeTranslation (-a) (latticeTranslation a w) = w := fun w =>
        Prod.ext rfl (funext fun i => by
          change w.2 i + (a i : ℝ) + ((-a) i : ℝ) = w.2 i
          simp)
      have inv' : ∀ w : TorusCover k n,
          latticeTranslation a (latticeTranslation (-a) w) = w := fun w =>
        Prod.ext rfl (funext fun i => by
          change w.2 i + ((-a) i : ℝ) + (a i : ℝ) = w.2 i
          simp)
      have st : ∀ (b : Fin n → ℤ) (w : TorusCover k n),
          SmoothAt (standardTorusStructure k n) (standardTorusStructure k n)
            (latticeTranslation b) w := fun b w =>
        smoothAt_standard (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffAt
      have sm : ∀ (b : Fin n → ℤ) (w : TorusCover k n), SmoothAt σ σ (latticeTranslation b) w :=
        fun b w => smooth_iff_smoothAt.1 (hσ.translation b) w
      have conj : ∀ (ρ₁ ρ₂ : TorusCoverStructure k n),
          SmoothAt ρ₁ ρ₁ (latticeTranslation (-a)) (latticeTranslation a y) →
          SmoothAt ρ₁ ρ₂ id y → SmoothAt ρ₂ ρ₂ (latticeTranslation a) y →
          SmoothAt ρ₁ ρ₂ id (latticeTranslation a y) := by
        intro ρ₁ ρ₂ h₁ h₂ h₃
        have h₂' : SmoothAt ρ₁ ρ₂ id (latticeTranslation (-a) (latticeTranslation a y)) := by
          rw [inv]
          exact h₂
        have h₄ := h₂'.comp h₁
        have h₃' : SmoothAt ρ₂ ρ₂ (latticeTranslation a)
            ((id ∘ latticeTranslation (-a)) (latticeTranslation a y)) := by
          change SmoothAt ρ₂ ρ₂ (latticeTranslation a)
            (latticeTranslation (-a) (latticeTranslation a y))
          rw [inv]
          exact h₃
        exact (h₃'.comp h₄).congr (Eventually.of_forall fun w => (inv' w).symm)
      exact ⟨conj _ _ (sm (-a) _) hy.1 (st a y), conj _ _ (st (-a) _) hy.2 (sm a y)⟩
    have hc : Tendsto (latticeTranslation (-a)) (𝓝 (latticeTranslation a z)) (𝓝 z) := by
      have h := (latticeTranslation (k := k) (-a)).continuous.tendsto (latticeTranslation a z)
      have e : latticeTranslation (-a) (latticeTranslation a z) = z :=
        Prod.ext rfl (funext fun i => by
          change z.2 i + (a i : ℝ) + ((-a) i : ℝ) = z.2 i
          simp)
      rwa [e] at h
    filter_upwards [hc.eventually hz] with w hw
    have e : latticeTranslation a (latticeTranslation (-a) w) = w :=
      Prod.ext rfl (funext fun i => by
        change w.2 i + ((-a) i : ℝ) + (a i : ℝ) = w.2 i
        simp)
    exact e ▸ key _ hw
  set K : Set (TorusCover k n) :=
    (closedBall (0 : Fin k → ℝ) 1 ×ˢ Set.pi univ fun _ : Fin n => Icc (0 : ℝ) 1) \ V with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_Icc)).diff hVo
  have hlt : ∀ z ∈ K, ‖z.1‖ < 1 := fun z hz => by
    by_contra h
    exact hz.2 (hA z (not_lt.1 h))
  obtain ⟨m, hm1, hm⟩ : ∃ m < (1 : ℝ), ∀ z ∈ K, ‖z.1‖ ≤ m := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, fun z hz => by simp [he] at hz⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn hne
        (continuous_norm.comp continuous_fst).continuousOn
      exact ⟨‖z₀.1‖, hlt z₀ hz₀, fun z hz => hmax hz⟩
  refine ⟨min (1 - m) (1 / 2), lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun z hz => ?_⟩
  suffices z ∈ V from Filter.Eventually.self_of_nhds (p := P) this
  by_cases h1 : 1 ≤ ‖z.1‖
  · exact hA z h1
  set a : Fin n → ℤ := fun i => ⌊z.2 i⌋ with ha
  set z' : TorusCover k n := (z.1, fun i => Int.fract (z.2 i)) with hz'
  have hzz : latticeTranslation a z' = z := Prod.ext rfl (funext fun i => Int.fract_add_floor _)
  rw [← hzz]
  refine htr a z' ?_
  by_contra hc
  have hzK : z' ∈ K := by
    refine ⟨⟨mem_closedBall_zero_iff.2 (le_of_lt (not_le.1 h1)), fun i _ => ?_⟩, hc⟩
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h2 : ‖z.1‖ ≤ m := hm z' hzK
  have h3 := min_le_left (1 - m) (1 / 2)
  linarith

end Compression

section Endgame

variable {k n : ℕ}

def IsLocalDiffeoAt {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [TopologicalSpace N] (σ : DiffStructure I M) (τ : DiffStructure J N) (f : M → N) (x : M) : Prop :=
  letI := σ.chartedSpace
  letI := τ.chartedSpace
  IsLocalDiffeomorphAt I J ∞ f x

theorem IsLocalDiffeoAt.smoothAt {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [TopologicalSpace N] {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N} {x : M}
    (h : IsLocalDiffeoAt σ τ f x) : SmoothAt σ τ f x := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact IsLocalDiffeomorphAt.contMDiffAt h

theorem smoothAt_inverse {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [TopologicalSpace N] {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    (hf : ∀ x, IsLocalDiffeoAt σ τ f x) (g : N → M) (hl : ∀ x, g (f x) = x)
    (hr : ∀ y, f (g y) = y) (y : N) : SmoothAt τ σ g y := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact contMDiff_of_isLocalDiffeomorph_inverse (I := I) (J := J) (f := f) hf g hl hr y

theorem smoothAt_of_standard {σ₁ σ₂ : TorusCoverStructure k n}
    {f : TorusCover k n → TorusCover k n} {z : TorusCover k n} (h : ContDiffAt ℝ ∞ f z)
    (h₁ : SmoothAt σ₁ (standardTorusStructure k n) id z)
    (h₂ : SmoothAt (standardTorusStructure k n) σ₂ id (f z)) : SmoothAt σ₁ σ₂ f z := by
  have a := (smoothAt_standard h).comp (f := id) h₁
  exact h₂.comp (f := f) a

def stretch (a : ℝ) (z : TorusCover k n) : TorusCover k n := (fun i => compress a (z.1 i), z.2)

def shrink (a : ℝ) (z : TorusCover k n) : TorusCover k n := (fun i => expand a (z.1 i), z.2)

theorem abs_apply_le (w : Fin k → ℝ) (i : Fin k) : |w i| ≤ ‖w‖ :=
  (Real.norm_eq_abs (w i)) ▸ norm_le_pi_norm w i

theorem exists_abs_of_lt_norm {w : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : c < ‖w‖) :
    ∃ i, c < |w i| := by
  by_contra hne
  push Not at hne
  exact not_lt.2 ((pi_norm_le_iff_of_nonneg hc).2 fun i => (Real.norm_eq_abs (w i)).symm ▸ hne i) h

theorem abs_compress {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) (x : ℝ) :
    |compress a x| = compress a |x| := by
  have h0 : compress a 0 = 0 := compress_eq_self h₁ (by simpa using h₀.le)
  have key : ∀ y : ℝ, 0 ≤ y → 0 ≤ compress a y := fun y hy =>
    h0 ▸ (strictMono_compress h₀ h₁).monotone hy
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (key x h)]
  · have h' := key (-x) (by linarith)
    rw [abs_of_nonpos h, compress_neg]
    rw [compress_neg] at h'
    exact abs_of_nonpos (by linarith)

theorem norm_stretch_lt {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) (z : TorusCover k n) :
    ‖(stretch a z).1‖ < 1 :=
  (pi_norm_lt_iff one_pos).2 fun i =>
    (Real.norm_eq_abs _).symm ▸ abs_compress_lt_one h₀ h₁ (z.1 i)

theorem shrink_stretch {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) (z : TorusCover k n) :
    shrink a (stretch a z) = z :=
  Prod.ext (funext fun i => expand_compress h₀ h₁ (z.1 i)) rfl

theorem stretch_shrink {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) {w : TorusCover k n} (hw : ‖w.1‖ < 1) :
    stretch a (shrink a w) = w :=
  Prod.ext (funext fun i => compress_expand h₀ h₁ (lt_of_le_of_lt (abs_apply_le w.1 i) hw)) rfl

theorem smoothAt_stretch {σ : TorusCoverStructure k n} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hσ : ∀ z : TorusCover k n, 1 - δ < ‖z.1‖ → SmoothAt σ (standardTorusStructure k n) id z ∧
      SmoothAt (standardTorusStructure k n) σ id z) (z : TorusCover k n) :
    SmoothAt σ σ (stretch (1 - δ / 2)) z := by
  have h₀ : (0 : ℝ) < 1 - δ / 2 := by linarith
  have h₁ : 1 - δ / 2 < 1 := by linarith
  rcases lt_or_ge ‖z.1‖ (1 - δ / 2) with h | h
  · refine (smoothAt_self σ z).congr ?_
    have ho : IsOpen {w : TorusCover k n | ‖w.1‖ < 1 - δ / 2} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    filter_upwards [ho.mem_nhds h] with w hw
    refine Prod.ext (funext fun i => ?_) rfl
    exact compress_eq_self h₁ ((abs_apply_le w.1 i).trans (le_of_lt hw))
  · have hz : 1 - δ < ‖z.1‖ := by linarith
    obtain ⟨i, hi⟩ := exists_abs_of_lt_norm (by linarith : (0 : ℝ) ≤ 1 - δ) hz
    have hs : 1 - δ < ‖(stretch (1 - δ / 2) z).1‖ := by
      refine lt_of_lt_of_le ?_ (abs_apply_le _ i)
      change 1 - δ < |compress (1 - δ / 2) (z.1 i)|
      rw [abs_compress h₀ h₁]
      have e : compress (1 - δ / 2) (1 - δ) = 1 - δ :=
        compress_eq_self h₁ (by rw [abs_of_pos (by linarith)]; linarith)
      exact e ▸ strictMono_compress h₀ h₁ hi
    have hc : ContDiff ℝ ∞ (stretch (k := k) (n := n) (1 - δ / 2)) :=
      (contDiff_pi.2 fun i => (contDiff_compress _).comp
        ((contDiff_pi.1 contDiff_id i).comp contDiff_fst)).prodMk contDiff_snd
    exact smoothAt_of_standard hc.contDiffAt (hσ z hz).1 (hσ _ hs).2

theorem smoothAt_shrink {σ : TorusCoverStructure k n} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hσ : ∀ z : TorusCover k n, 1 - δ < ‖z.1‖ → SmoothAt σ (standardTorusStructure k n) id z ∧
      SmoothAt (standardTorusStructure k n) σ id z) {z : TorusCover k n} (hz1 : ‖z.1‖ < 1) :
    SmoothAt σ σ (shrink (1 - δ / 2)) z := by
  have h₀ : (0 : ℝ) < 1 - δ / 2 := by linarith
  have h₁ : 1 - δ / 2 < 1 := by linarith
  rcases lt_or_ge ‖z.1‖ (1 - δ / 2) with h | h
  · refine (smoothAt_self σ z).congr ?_
    have ho : IsOpen {w : TorusCover k n | ‖w.1‖ < 1 - δ / 2} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    filter_upwards [ho.mem_nhds h] with w hw
    refine Prod.ext (funext fun i => ?_) rfl
    have hi : |w.1 i| ≤ 1 - δ / 2 := (abs_apply_le w.1 i).trans (le_of_lt hw)
    have e := expand_compress h₀ h₁ (w.1 i)
    rwa [compress_eq_self h₁ hi] at e
  · have hz : 1 - δ < ‖z.1‖ := by linarith
    obtain ⟨i, hi⟩ := exists_abs_of_lt_norm (by linarith : (0 : ℝ) ≤ 1 - δ) hz
    have hs : 1 - δ < ‖(shrink (1 - δ / 2) z).1‖ := by
      refine lt_of_lt_of_le ?_ (abs_apply_le _ i)
      change 1 - δ < |expand (1 - δ / 2) (z.1 i)|
      by_contra hc
      have hc' : |expand (1 - δ / 2) (z.1 i)| ≤ 1 - δ / 2 := by
        push Not at hc
        linarith
      have e := compress_expand h₀ h₁ (lt_of_le_of_lt (abs_apply_le z.1 i) hz1)
      rw [compress_eq_self h₁ hc'] at e
      rw [e] at hc
      exact hc hi
    have hc : ContDiffAt ℝ ∞ (shrink (k := k) (n := n) (1 - δ / 2)) z := by
      refine (contDiffAt_pi.2 fun i => ?_).prodMk contDiffAt_snd
      exact (contDiffAt_expand h₀ h₁ (lt_of_le_of_lt (abs_apply_le z.1 i) hz1)).comp z
        ((contDiff_pi.1 contDiff_id i).comp contDiff_fst).contDiffAt
    exact smoothAt_of_standard hc (hσ z hz).1 (hσ _ hs).2

def squeeze (a : ℝ) (T : TorusCover k n → TorusCover k n) (w : TorusCover k n) : TorusCover k n :=
  if ‖w.1‖ < 1 then stretch a (T (shrink a w)) else w

theorem squeeze_squeeze {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) {T T' : TorusCover k n → TorusCover k n}
    (h : ∀ z, T' (T z) = z) (w : TorusCover k n) : squeeze a T' (squeeze a T w) = w := by
  by_cases hw : ‖w.1‖ < 1
  · have e : squeeze a T w = stretch a (T (shrink a w)) := ite_eq_left hw
    rw [e, squeeze, ite_eq_left (norm_stretch_lt h₀ h₁ _), shrink_stretch h₀ h₁, h,
      stretch_shrink h₀ h₁ hw]
  · have e : squeeze a T w = w := ite_eq_right hw
    rw [e, squeeze, ite_eq_right hw]

theorem smoothAt_squeeze {σ₁ σ₂ : TorusCoverStructure k n} {δ ρ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hσ₁ : ∀ z : TorusCover k n, 1 - δ < ‖z.1‖ → SmoothAt σ₁ (standardTorusStructure k n) id z ∧
      SmoothAt (standardTorusStructure k n) σ₁ id z)
    (hσ₂ : ∀ z : TorusCover k n, 1 - δ < ‖z.1‖ → SmoothAt σ₂ (standardTorusStructure k n) id z ∧
      SmoothAt (standardTorusStructure k n) σ₂ id z)
    {T : TorusCover k n → TorusCover k n} (hT : ∀ z, SmoothAt σ₁ σ₂ T z) (hρ : 1 ≤ ρ)
    (hid : ∀ z : TorusCover k n, ρ ≤ ‖WithLp.toLp 2 z.1‖ → T z = z) (w : TorusCover k n) :
    SmoothAt σ₁ σ₂ (squeeze (1 - δ / 2) T) w := by
  have h₀ : (0 : ℝ) < 1 - δ / 2 := by linarith
  have h₁ : 1 - δ / 2 < 1 := by linarith
  set a := 1 - δ / 2 with ha
  set c := compress a ρ with hc
  have hc0 : 0 ≤ c := by
    have h0 : compress a 0 = 0 := compress_eq_self h₁ (by simpa using h₀.le)
    exact h0 ▸ (strictMono_compress h₀ h₁).monotone (by linarith)
  have hc1 : c < 1 := lt_of_abs_lt (abs_compress_lt_one h₀ h₁ ρ)
  have hcδ : 1 - δ ≤ c := by
    have e : compress a (1 - δ) = 1 - δ :=
      compress_eq_self h₁ (by rw [abs_of_pos (by linarith), ha]; linarith)
    exact e ▸ (strictMono_compress h₀ h₁).monotone (by linarith)
  have ho : ∀ r : ℝ, IsOpen {w : TorusCover k n | ‖w.1‖ < r} := fun r =>
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have far : ∀ w : TorusCover k n, c < ‖w.1‖ → squeeze a T w = w := by
    intro w hw
    by_cases h : ‖w.1‖ < 1
    · obtain ⟨i, hi⟩ := exists_abs_of_lt_norm hc0 hw
      have hρi : ρ < |expand a (w.1 i)| := by
        by_contra hne
        have hm := (strictMono_compress h₀ h₁).monotone (not_lt.1 hne)
        rw [← abs_compress h₀ h₁, compress_expand h₀ h₁
          (lt_of_le_of_lt (abs_apply_le w.1 i) h)] at hm
        exact not_lt.2 hm hi
      have hn : ρ ≤ ‖WithLp.toLp 2 (shrink a w).1‖ := by
        refine hρi.le.trans ?_
        have := PiLp.norm_apply_le (WithLp.toLp 2 (shrink a w).1) i
        rwa [Real.norm_eq_abs] at this
      rw [squeeze, ite_eq_left h, hid _ hn, stretch_shrink h₀ h₁ h]
    · exact ite_eq_right h
  rcases lt_or_ge ‖w.1‖ 1 with h | h
  · have key : SmoothAt σ₁ σ₂ (fun v => stretch a (T (shrink a v))) w := by
      have a₁ := smoothAt_shrink hδ₀ hδ₁ hσ₁ h
      have a₂ := (hT (shrink a w)).comp (f := shrink a) a₁
      exact (smoothAt_stretch hδ₀ hδ₁ hσ₂ (T (shrink a w))).comp (f := T ∘ shrink a) a₂
    refine key.congr ?_
    filter_upwards [(ho 1).mem_nhds h] with v hv
    exact ite_eq_left hv
  · have hw : c < ‖w.1‖ := lt_of_lt_of_le hc1 h
    have hwδ : 1 - δ < ‖w.1‖ := lt_of_le_of_lt hcδ hw
    have key : SmoothAt σ₁ σ₂ id w :=
      smoothAt_of_standard contDiffAt_id (hσ₁ w hwδ).1 (hσ₂ _ hwδ).2
    refine key.congr ?_
    have ho' : IsOpen {w : TorusCover k n | c < ‖w.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    filter_upwards [ho'.mem_nhds hw] with v hv
    exact far v hv

theorem relTorusEquivalent_of_sEquiv {σ τ : TorusCoverStructure k n} (hσ : IsGoodStructure σ)
    (hτ : IsGoodStructure τ) {y y' : StructureRep k n} (hy : IsModelOf σ y) (hy' : IsModelOf τ y')
    (hs : SEquiv y y') : RelTorusEquivalent σ τ := by
  obtain ⟨G, _, ⟨K⟩⟩ := hs
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 3 / 4 := ⟨_, rfl⟩
  have hr : r < 1 := by norm_num [hrdef]
  have hr34 : 3 / 4 ≤ r := le_of_eq hrdef.symm
  obtain ⟨e, he, hloc⟩ := hy
  obtain ⟨e', he', hloc'⟩ := hy'
  have hR := modelRadius_pos k
  set H : Target k n ≃ₜ Target k n := e.symm.trans (G.toHomeomorph.trans e') with hHdef
  have hH : ∀ p, H p = y'.map (G (e.symm p)) := fun p => by
    rw [← he']
    rfl
  have hye : ∀ p, y.map (e.symm p) = p := fun p => by rw [← he, e.apply_symm_apply]
  have hrel : ∀ (s : unitInterval) (p : Target k n),
      r ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ → K (s, e.symm p) = p ∧ H p = p := by
    intro s p hp
    have hm : e.symm p ∈ y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2} := by
      have h34 : 1 / 2 < ‖((y.map (e.symm p)).1 : EuclideanSpace ℝ (Fin k))‖ := by
        rw [hye]
        exact lt_of_lt_of_le (by norm_num [hrdef]) hp
      obtain ⟨a, ha⟩ := exists_collar_eq y h34
      refine ⟨a, ?_, ha⟩
      have hn : ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖ =
          1 - (a.1.2.2 : ℝ) / 2 := by rw [y.collar.map_toFun, norm_collarPoint]
      rw [ha, hye] at hn
      change (a.1.2.2 : ℝ) ≤ 1 / 2
      linarith [hrdef ▸ hp]
    have h₁ : y'.map (G (e.symm p)) = p := (K.fst_eq_snd hm).trans (hye p)
    have h₂ : K (s, e.symm p) = y'.map (G (e.symm p)) := K.prop' s _ hm
    exact ⟨h₂.trans h₁, (hH p).trans h₁⟩
  set K0 : unitInterval × Target k n → Target k n :=
    fun x => K (unitInterval.symm x.1, e.symm x.2) with hK0def
  have hK0c : Continuous K0 := K.continuous.comp ((unitInterval.continuous_symm.comp
    continuous_fst).prodMk (e.symm.continuous.comp continuous_snd))
  have hK00 : ∀ p, K0 (0, p) = p := fun p => by
    change K (unitInterval.symm 0, e.symm p) = p
    rw [unitInterval.symm_zero]
    exact (K.apply_one _).trans (hye p)
  have hK01 : ∀ p, K0 (1, p) = H p := fun p => by
    change K (unitInterval.symm 1, e.symm p) = H p
    rw [unitInterval.symm_one, hH]
    exact K.apply_zero _
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  set π : Disc k × (Fin n → ℝ) → Target k n := fun x => (x.1, torusMk x.2) with hπ
  have hπc : Continuous π := continuous_fst.prodMk ((continuous_torusMk n).comp continuous_snd)
  set Hom : Fin n → C(unitInterval × (Disc k × (Fin n → ℝ)), AddCircle (1 : ℝ)) := fun i =>
    ⟨fun x => (K0 (x.1, π x.2)).2 i, (continuous_apply i).comp (continuous_snd.comp
      (hK0c.comp (continuous_fst.prodMk (hπc.comp continuous_snd))))⟩ with hHom
  set f0 : Fin n → C(Disc k × (Fin n → ℝ), ℝ) := fun i =>
    ⟨fun x => x.2 i, (continuous_apply i).comp continuous_snd⟩ with hf0
  have H0 : ∀ i x, Hom i (0, x) = ((f0 i x : ℝ) : AddCircle (1 : ℝ)) := fun i x => by
    change (K0 (0, π x)).2 i = _
    rw [hK00]
    rfl
  set L : Fin n → C(unitInterval × (Disc k × (Fin n → ℝ)), ℝ) := fun i =>
    cov.liftHomotopy (Hom i) (f0 i) (H0 i) with hL
  have lifts : ∀ i x, ((L i x : ℝ) : AddCircle (1 : ℝ)) = Hom i x := fun i x =>
    congrFun (cov.liftHomotopy_lifts (Hom i) (f0 i) (H0 i)) x
  have zero : ∀ i x, L i (0, x) = x.2 i := fun i x =>
    cov.liftHomotopy_zero (Hom i) (f0 i) (H0 i) x
  set T : Disc k × (Fin n → ℝ) → Disc k × (Fin n → ℝ) := fun x =>
    ((H (π x)).1, fun i => L i (1, x)) with hT
  have hTc : Continuous T :=
    (continuous_fst.comp (H.continuous.comp hπc)).prodMk
      (continuous_pi fun i => (L i).continuous.comp (Continuous.prodMk_right 1))
  have hπT : ∀ x, π (T x) = H (π x) := fun x => by
    refine Prod.ext rfl (funext fun i => ?_)
    change ((L i (1, x) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [lifts]
    change (K0 (1, π x)).2 i = _
    rw [hK01]
  have shift : ∀ (x : Disc k × (Fin n → ℝ)) (m : Fin n → ℤ),
      T (x.1, x.2 + fun i => (m i : ℝ)) = ((T x).1, (T x).2 + fun i => (m i : ℝ)) := by
    intro x m
    set x' : Disc k × (Fin n → ℝ) := (x.1, x.2 + fun i => (m i : ℝ)) with hx'
    have hpx : π x' = π x := Prod.ext rfl (torusMk_add_intCast _ m)
    refine Prod.ext (by change (H (π x')).1 = (H (π x)).1; rw [hpx]) (funext fun i => ?_)
    have huniq : (fun s => L i (s, x')) = fun s => L i (s, x) + (m i : ℝ) := by
      refine cov.eq_of_comp_eq ((L i).continuous.comp (Continuous.prodMk_left x'))
        (((L i).continuous.comp (Continuous.prodMk_left x)).add continuous_const)
        (funext fun s => ?_) 0 ?_
      · have hm : ((m i : ℝ) : AddCircle (1 : ℝ)) = 0 :=
          (AddCircle.coe_eq_zero_iff 1).2 ⟨m i, zsmul_one _⟩
        change ((L i (s, x') : ℝ) : AddCircle (1 : ℝ)) =
          ((L i (s, x) + (m i : ℝ) : ℝ) : AddCircle (1 : ℝ))
        rw [AddCircle.coe_add, hm, add_zero, lifts, lifts]
        change (K0 (s, π x')).2 i = (K0 (s, π x)).2 i
        rw [hpx]
      · rw [zero, zero]
        rfl
    exact congrFun huniq 1
  have fix : ∀ x : Disc k × (Fin n → ℝ), r ≤ ‖(x.1 : EuclideanSpace ℝ (Fin k))‖ → T x = x := by
    intro x hx
    have hp : r ≤ ‖((π x).1 : EuclideanSpace ℝ (Fin k))‖ := hx
    refine Prod.ext (by change (H (π x)).1 = x.1; rw [(hrel 0 _ hp).2]) (funext fun i => ?_)
    have huniq : (fun s => L i (s, x)) = fun _ => x.2 i := by
      refine cov.eq_of_comp_eq ((L i).continuous.comp (Continuous.prodMk_left x))
        continuous_const (funext fun s => ?_) 0 (zero i x)
      change ((L i (s, x) : ℝ) : AddCircle (1 : ℝ)) = ((x.2 i : ℝ) : AddCircle (1 : ℝ))
      rw [lifts]
      change (K (unitInterval.symm s, e.symm (π x))).2 i = _
      rw [(hrel _ _ hp).1]
      rfl
    exact congrFun huniq 1
  have inner : ∀ p : Target k n, ‖((H p).1 : EuclideanSpace ℝ (Fin k))‖ < 1 ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ < 1 := by
    intro p
    constructor
    · intro h
      by_contra hc
      have h1 : r ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := le_trans hr.le (not_lt.1 hc)
      rw [(hrel 0 p h1).2] at h
      exact hc h
    · intro h
      by_contra hc
      have h1 : r ≤ ‖((H p).1 : EuclideanSpace ℝ (Fin k))‖ := le_trans hr.le (not_lt.1 hc)
      have h2 : H p = p := H.injective (hrel 0 _ h1).2
      rw [h2] at hc
      exact hc h
  have Tinj : Injective T := by
    intro x x' h
    have h1 : π x = π x' := H.injective (by rw [← hπT, ← hπT, h])
    have h2 : x.1 = x'.1 := congrArg (fun p : Target k n => p.1) h1
    have h3 : torusMk x'.2 = torusMk x.2 := (congrArg (fun p : Target k n => p.2) h1).symm
    choose m hm using (torusMk_eq_iff _ _).1 h3
    have h4 : x' = (x.1, x.2 + fun i => (m i : ℝ)) := Prod.ext h2.symm (funext hm)
    rw [h4, shift] at h
    have h5 : (fun i => (m i : ℝ)) = 0 := by
      have := congrArg Prod.snd h
      exact left_eq_add.1 this
    rw [h4, h5, add_zero]
  have Tsurj : Surjective T := by
    intro b
    choose t ht using fun i => QuotientAddGroup.mk_surjective ((H.symm (π b)).2 i)
    set x : Disc k × (Fin n → ℝ) := ((H.symm (π b)).1, t) with hx
    have hpx : π x = H.symm (π b) := Prod.ext rfl (funext ht)
    have h1 : π (T x) = π b := by rw [hπT, hpx, H.apply_symm_apply]
    have h2 : (T x).1 = b.1 := congrArg (fun p : Target k n => p.1) h1
    have h3 : torusMk b.2 = torusMk (T x).2 := (congrArg (fun p : Target k n => p.2) h1).symm
    choose m hm using (torusMk_eq_iff _ _).1 h3
    refine ⟨(x.1, x.2 + fun i => (m i : ℝ)), ?_⟩
    rw [shift]
    exact Prod.ext h2 (funext fun i => (hm i).symm)
  set lift : TorusCover k n → Disc k × (Fin n → ℝ) := fun z =>
    (discPoint ((modelRadius k)⁻¹ • WithLp.toLp 2 z.1), z.2) with hlift
  set out : Disc k × (Fin n → ℝ) → TorusCover k n := fun x =>
    (WithLp.ofLp (modelRadius k • (x.1 : EuclideanSpace ℝ (Fin k))), x.2) with hout
  have liftc : Continuous lift :=
    (continuous_discPoint.comp (((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
      continuous_fst).const_smul (modelRadius k)⁻¹)).prodMk continuous_snd
  have outc : Continuous out :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).comp
      ((continuous_subtype_val.comp continuous_fst).const_smul (modelRadius k))).prodMk
        continuous_snd
  have liftv : ∀ z ∈ modelDomain k n, ((lift z).1 : EuclideanSpace ℝ (Fin k)) =
      (modelRadius k)⁻¹ • WithLp.toLp 2 z.1 := fun z hz => discPoint_of_le (norm_scaled_lt hz).le
  have lift_lt : ∀ z ∈ modelDomain k n, ‖((lift z).1 : EuclideanSpace ℝ (Fin k))‖ < 1 :=
    fun z hz => by
      rw [liftv z hz]
      exact norm_scaled_lt hz
  have out_lift : ∀ z ∈ modelDomain k n, out (lift z) = z := fun z hz => by
    refine Prod.ext ?_ rfl
    change WithLp.ofLp (modelRadius k • ((lift z).1 : EuclideanSpace ℝ (Fin k))) = z.1
    rw [liftv z hz, smul_inv_smul₀ hR.ne']
  have out_dom : ∀ x : Disc k × (Fin n → ℝ), ‖(x.1 : EuclideanSpace ℝ (Fin k))‖ < 1 →
      out x ∈ modelDomain k n := fun x hx => by
    change ‖modelRadius k • (x.1 : EuclideanSpace ℝ (Fin k))‖ < modelRadius k
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hx
  have lift_out : ∀ x : Disc k × (Fin n → ℝ), ‖(x.1 : EuclideanSpace ℝ (Fin k))‖ < 1 →
      lift (out x) = x := fun x hx => by
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [liftv _ (out_dom x hx)]
    exact inv_smul_smul₀ hR.ne' _
  have Tlt : ∀ x : Disc k × (Fin n → ℝ), ‖((T x).1 : EuclideanSpace ℝ (Fin k))‖ < 1 ↔
      ‖(x.1 : EuclideanSpace ℝ (Fin k))‖ < 1 := fun x => inner (π x)
  set g : TorusCover k n → TorusCover k n := fun z =>
    if ‖WithLp.toLp 2 z.1‖ < modelRadius k then out (T (lift z)) else z with hg
  have gin : ∀ z ∈ modelDomain k n, g z = out (T (lift z)) := fun z hz => ite_eq_left hz
  have gout : ∀ z ∉ modelDomain k n, g z = z := fun z hz => ite_eq_right hz
  have gdom : ∀ z ∈ modelDomain k n, g z ∈ modelDomain k n := fun z hz => by
    rw [gin z hz]
    exact out_dom _ ((Tlt _).2 (lift_lt z hz))
  have hmg : ∀ z ∈ modelDomain k n, modelMap (g z) = H (modelMap z) := fun z hz => by
    have h1 : ∀ x : Disc k × (Fin n → ℝ), ‖(x.1 : EuclideanSpace ℝ (Fin k))‖ < 1 →
        modelMap (out x) = π x := fun x hx => by
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [modelMap_fst (out_dom x hx)]
      exact inv_smul_smul₀ hR.ne' _
    have h2 : π (lift z) = modelMap z := rfl
    rw [gin z hz, h1 _ ((Tlt _).2 (lift_lt z hz)), hπT, h2]
  set ρ := r * modelRadius k with hρdef
  have hρR : ρ < modelRadius k := by
    have := mul_lt_mul_of_pos_right hr hR
    rwa [one_mul] at this
  have hρk : (k : ℝ) + 1 < ρ := by
    have h1 := mul_le_mul_of_nonneg_right hr34 hR.le
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    unfold modelRadius at h1 hρdef
    rw [hρdef]
    linarith
  have hρ1 : 1 ≤ ρ := by
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have gfix : ∀ z : TorusCover k n, ρ ≤ ‖WithLp.toLp 2 z.1‖ → g z = z := fun z hz => by
    by_cases hd : z ∈ modelDomain k n
    · have h1 : r ≤ ‖((lift z).1 : EuclideanSpace ℝ (Fin k))‖ := by
        rw [liftv z hd, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, le_inv_mul_iff₀ hR,
          mul_comm]
        exact hz
      rw [gin z hd, fix _ h1, out_lift z hd]
    · exact gout z hd
  have ginj : Injective g := by
    intro z z' h
    by_cases hz : z ∈ modelDomain k n <;> by_cases hz' : z' ∈ modelDomain k n
    · have h1 := congrArg lift h
      rw [gin z hz, gin z' hz', lift_out _ ((Tlt _).2 (lift_lt z hz)),
        lift_out _ ((Tlt _).2 (lift_lt z' hz'))] at h1
      rw [← out_lift z hz, ← out_lift z' hz', Tinj h1]
    · have h1 := gdom z hz
      rw [h, gout z' hz'] at h1
      exact (hz' h1).elim
    · have h1 := gdom z' hz'
      rw [← h, gout z hz] at h1
      exact (hz h1).elim
    · rwa [gout z hz, gout z' hz'] at h
  have gsurj : Surjective g := by
    intro w
    by_cases hw : w ∈ modelDomain k n
    · obtain ⟨c, hc⟩ := Tsurj (lift w)
      have hc1 : ‖(c.1 : EuclideanSpace ℝ (Fin k))‖ < 1 := by
        rw [← Tlt, hc]
        exact lift_lt w hw
      refine ⟨out c, ?_⟩
      rw [gin _ (out_dom c hc1), lift_out c hc1, hc, out_lift w hw]
    · exact ⟨w, gout w hw⟩
  have hO : IsOpen (modelDomain k n) := isOpen_lt (continuous_norm.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp continuous_fst)) continuous_const
  have hO' : IsOpen {z : TorusCover k n | ρ < ‖WithLp.toLp 2 z.1‖} := isOpen_lt continuous_const
    (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp continuous_fst))
  have split : ∀ z : TorusCover k n, z ∈ modelDomain k n ∨ ρ < ‖WithLp.toLp 2 z.1‖ := fun z => by
    by_cases hz : z ∈ modelDomain k n
    · exact Or.inl hz
    · exact Or.inr (lt_of_lt_of_le hρR (not_lt.1 hz))
  have gc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases split z with hz | hz
    · refine ContinuousAt.congr ((outc.comp (hTc.comp liftc)).continuousAt) ?_
      filter_upwards [hO.mem_nhds hz] with w hw
      exact (gin w hw).symm
    · refine ContinuousAt.congr continuousAt_id ?_
      filter_upwards [hO'.mem_nhds hz] with w hw
      exact (gfix w (le_of_lt hw)).symm
  obtain ⟨δ₁, a₁, b₁, c₁⟩ := exists_standard_margin hσ
  obtain ⟨δ₂, a₂, b₂, c₂⟩ := exists_standard_margin hτ
  set δ := min δ₁ δ₂ with hδdef
  have hδ₀ : 0 < δ := lt_min a₁ a₂
  have hδ₁ : δ < 1 := lt_of_le_of_lt (min_le_left _ _) b₁
  have sσ : ∀ z : TorusCover k n, 1 - δ < ‖z.1‖ → SmoothAt σ (standardTorusStructure k n) id z ∧
      SmoothAt (standardTorusStructure k n) σ id z := fun z hz =>
    c₁ z (lt_of_le_of_lt (by have := min_le_left δ₁ δ₂; linarith) hz)
  have sτ : ∀ z : TorusCover k n, 1 - δ < ‖z.1‖ → SmoothAt τ (standardTorusStructure k n) id z ∧
      SmoothAt (standardTorusStructure k n) τ id z := fun z hz =>
    c₂ z (lt_of_le_of_lt (by have := min_le_right δ₁ δ₂; linarith) hz)
  have gd : ∀ z, IsLocalDiffeoAt σ τ g z := by
    intro z
    rcases split z with hz | hz
    · have hgz := gdom z hz
      let _ := σ.chartedSpace
      have l₁ := hloc z hz
      let _ := τ.chartedSpace
      have l₂ := hloc' (g z) hgz
      have hinv := l₂.localInverse_isLocalDiffeomorphAt
      have key : ∀ w ∈ modelDomain k n,
          e'.symm (modelMap (g w)) = G (e.symm (modelMap w)) := fun w hw => by
        rw [hmg w hw, hHdef]
        change e'.symm (e' (G (e.symm (modelMap w)))) = _
        rw [e'.symm_apply_apply]
      have hev := gc.continuousAt.eventually l₂.localInverse_eventuallyEq_left
      have hpt : G (e.symm (modelMap z)) = e'.symm (modelMap (g z)) := (key z hz).symm
      rw [← hpt] at hinv
      refine isLocalDiffeomorphAt_chain (I₂ := manifoldModel (k + n))
        (I₃ := manifoldModel (k + n)) σ.chartedSpace y.manifold.charts y'.manifold.charts
        τ.chartedSpace (fun w => e.symm (modelMap w)) G l₂.localInverse l₁
        (G.isLocalDiffeomorph _) hinv ?_
      filter_upwards [hev, hO.mem_nhds hz] with w hw hwd
      rw [← key w hwd]
      exact hw.symm
    · obtain ⟨U, hU⟩ : ∃ U : Set (TorusCover k n), U = {w | 1 - δ < ‖w.1‖} := ⟨_, rfl⟩
      have hUo : IsOpen U := by
        rw [hU]
        exact isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
      have hzU : z ∈ U := by
        rw [hU]
        have h1 : 1 ≤ ‖z.1‖ := by
          refine one_le_norm_of_lt ?_
          have h2 : modelRadius k / 2 = k + 1 := by
            unfold modelRadius
            ring
          linarith
        change 1 - δ < ‖z.1‖
        linarith
      have hid : IsLocalDiffeoAt σ τ id z := by
        have sm : ∀ (ρ₁ ρ₂ : TorusCoverStructure k n),
            (∀ w : TorusCover k n, 1 - δ < ‖w.1‖ →
              SmoothAt ρ₁ (standardTorusStructure k n) id w ∧
                SmoothAt (standardTorusStructure k n) ρ₁ id w) →
            (∀ w : TorusCover k n, 1 - δ < ‖w.1‖ →
              SmoothAt ρ₂ (standardTorusStructure k n) id w ∧
                SmoothAt (standardTorusStructure k n) ρ₂ id w) →
            ∀ w ∈ U, SmoothAt ρ₁ ρ₂ id w := fun ρ₁ ρ₂ u₁ u₂ w hw => by
          rw [hU] at hw
          exact smoothAt_of_standard contDiffAt_id (u₁ w hw).1 (u₂ _ hw).2
        exact isLocalDiffeomorphAt_of_inverseOn σ τ id id U U hUo hUo (fun _ h => h)
          (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) (sm σ τ sσ sτ) (sm τ σ sτ sσ) hzU
      let _ := σ.chartedSpace
      have he : g =ᶠ[𝓝 z] id := by
        filter_upwards [hO'.mem_nhds hz] with w hw
        exact gfix w (le_of_lt hw)
      exact isLocalDiffeomorphAt_chain (I₂ := 𝓘(ℝ, TorusCover k n))
        (I₃ := 𝓘(ℝ, TorusCover k n)) (I₄ := 𝓘(ℝ, TorusCover k n)) σ.chartedSpace τ.chartedSpace
        τ.chartedSpace τ.chartedSpace id id id hid
        (by
          let _ := τ.chartedSpace
          exact (Diffeomorph.refl 𝓘(ℝ, TorusCover k n) (TorusCover k n) ∞).isLocalDiffeomorph _)
        (by
          let _ := τ.chartedSpace
          exact (Diffeomorph.refl 𝓘(ℝ, TorusCover k n) (TorusCover k n) ∞).isLocalDiffeomorph _)
        he
  set eg := Equiv.ofBijective g ⟨ginj, gsurj⟩ with heg
  set gi : TorusCover k n → TorusCover k n := ⇑eg.symm with hgi
  have gl : ∀ z, gi (g z) = z := fun z => eg.symm_apply_apply z
  have gr : ∀ w, g (gi w) = w := fun w => eg.apply_symm_apply w
  have gifix : ∀ z : TorusCover k n, ρ ≤ ‖WithLp.toLp 2 z.1‖ → gi z = z := fun z hz => by
    conv_lhs => rw [← gfix z hz]
    exact gl z
  have sg : ∀ z, SmoothAt σ τ g z := fun z => (gd z).smoothAt
  have sgi : ∀ w, SmoothAt τ σ gi w := fun w => smoothAt_inverse gd gi gl gr w
  have h₀ : (0 : ℝ) < 1 - δ / 2 := by linarith
  have h₁ : 1 - δ / 2 < 1 := by linarith
  set a := 1 - δ / 2 with ha
  have q₁ : ∀ w, SmoothAt σ τ (squeeze a g) w := fun w =>
    smoothAt_squeeze hδ₀ hδ₁ sσ sτ sg hρ1 gfix w
  have q₂ : ∀ w, SmoothAt τ σ (squeeze a gi) w := fun w =>
    smoothAt_squeeze hδ₀ hδ₁ sτ sσ sgi hρ1 gifix w
  have c₁' : Continuous (squeeze a g) :=
    DiffStructure.Smooth.continuous (smooth_iff_smoothAt.2 q₁)
  have c₂' : Continuous (squeeze a gi) :=
    DiffStructure.Smooth.continuous (smooth_iff_smoothAt.2 q₂)
  let h : TorusCover k n ≃ₜ TorusCover k n :=
    { toFun := squeeze a g
      invFun := squeeze a gi
      left_inv := squeeze_squeeze h₀ h₁ gl
      right_inv := squeeze_squeeze h₀ h₁ gr
      continuous_toFun := c₁'
      continuous_invFun := c₂' }
  have gshift : ∀ (m : Fin n → ℤ) (z : TorusCover k n),
      g (latticeTranslation m z) = latticeTranslation m (g z) := by
    intro m z
    by_cases hz : z ∈ modelDomain k n
    · have hz' : latticeTranslation m z ∈ modelDomain k n := hz
      rw [gin _ hz', gin _ hz]
      have h1 : lift (latticeTranslation m z) =
          ((lift z).1, (lift z).2 + fun i => (m i : ℝ)) := rfl
      rw [h1, shift]
      rfl
    · have hz' : latticeTranslation m z ∉ modelDomain k n := hz
      rw [gout _ hz', gout _ hz]
  refine ⟨h, fun m z => ?_, fun z hz => ?_, ?_⟩
  · change squeeze a g (latticeTranslation m z) = latticeTranslation m (squeeze a g z)
    by_cases hz : ‖z.1‖ < 1
    · have hz' : ‖(latticeTranslation m z).1‖ < 1 := hz
      have e1 : shrink a (latticeTranslation m z) = latticeTranslation m (shrink a z) := rfl
      rw [squeeze, squeeze, ite_eq_left hz', ite_eq_left hz, e1, gshift]
      rfl
    · have hz' : ¬‖(latticeTranslation m z).1‖ < 1 := hz
      rw [squeeze, squeeze, ite_eq_right hz', ite_eq_right hz]
  · change squeeze a g z = z
    exact ite_eq_right (not_lt.2 hz)
  · refine DiffStructure.comap_eq_of_smooth (g := h.symm) _ (smooth_iff_smoothAt.2 q₁)
      h.symm_apply_apply ?_
    exact DiffStructure.Smooth.smoothOn (smooth_iff_smoothAt.2 q₂) _

end Endgame

end Novikov.WallSurgery.Tori
