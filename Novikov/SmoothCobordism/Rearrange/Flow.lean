module

public import Novikov.SmoothCobordism.Flow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Novikov.SmoothCobordism.Extension
import Novikov.SmoothCobordism.Invariance
import Novikov.SmoothCobordism.Uniqueness
import Novikov.SmoothCobordism.Whitney.GlobalFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Bundle
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Rearrange

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

def chartVector (v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x) (p : c.total)
    (z : cobordismSpace (k + 1)) : cobordismSpace (k + 1) :=
  show cobordismSpace (k + 1) from
    mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, cobordismSpace (k + 1))
      (extChartAt (cobordismModel (k + 1)) p)
      ((extChartAt (cobordismModel (k + 1)) p).symm z)
      (v ((extChartAt (cobordismModel (k + 1)) p).symm z))

def IsSmoothField (v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x) : Prop :=
  ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
    fun x => (⟨x, v x⟩ : TangentBundle (cobordismModel (k + 1)) c.total)

def IsBoundaryTangent (v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x) : Prop :=
  ∀ p, ∀ z ∈ (extChartAt (cobordismModel (k + 1)) p).target, ∀ i,
    faceCoordinate k i z = 0 → faceCoordinate k i (chartVector v p z) = 0

variable {v : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}

theorem contDiffOn_chartVector (hv : IsSmoothField v) (p : c.total) :
    ContDiffOn ℝ ∞ (chartVector v p) (extChartAt (cobordismModel (k + 1)) p).target := by
  set I := cobordismModel (k + 1)
  set e := trivializationAt (cobordismSpace (k + 1)) (TangentSpace I : c.total → Type _) p
  have hbase : e.baseSet = (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) p).source := rfl
  have h₁ : ContMDiffOn I 𝓘(ℝ, cobordismSpace (k + 1)) ∞
      (fun x => (e ⟨x, v x⟩).2) e.baseSet :=
    e.contMDiffOn_section_baseSet_iff.mp (ContMDiff.contMDiffOn hv)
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
    (extChartAt I p) ((extChartAt I p).symm z) (v _)) = (e ⟨_, v _⟩).2
  refine (DFunLike.congr_fun h (v _)).symm.trans ?_
  change e.linearMapAt ℝ ((extChartAt I p).symm z) (v _) = _
  rw [e.coe_linearMapAt_of_mem hx]

theorem mfderivWithin_symm_chartVector (p : c.total) {z : cobordismSpace (k + 1)}
    (hz : z ∈ (extChartAt (cobordismModel (k + 1)) p).target) :
    mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) (cobordismModel (k + 1))
        (extChartAt (cobordismModel (k + 1)) p).symm (range (cobordismModel (k + 1))) z
        (chartVector v p z) =
      v ((extChartAt (cobordismModel (k + 1)) p).symm z) :=
  DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz)
    (v ((extChartAt (cobordismModel (k + 1)) p).symm z))

theorem mem_orthant_of_global {X : cobordismSpace (k + 1) → cobordismSpace (k + 1)}
    (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hface : ∀ w, (∀ i, 0 ≤ faceCoordinate k i w) → ∀ i, faceCoordinate k i w = 0 →
      0 ≤ faceCoordinate k i (X w))
    {γ : ℝ → cobordismSpace (k + 1)} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (X (γ t)) (Icc 0 T) t)
    (h0 : ∀ i, 0 ≤ faceCoordinate k i (γ 0)) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ faceCoordinate k i (γ t) := by
  obtain ⟨L, hL⟩ := hX.lipschitzWith_of_hasCompactSupport hXc (by simp)
  refine mem_orthant_of_hasDerivWithinAt (ℓ := faceCoordinate k) (ν := faceVector k) hL hγ h0
    (fun s hs i hi => ?_)
  have hℓ : ∀ j, faceCoordinate k j
      (γ s - ∑ m, min 0 (faceCoordinate k m (γ s)) • faceVector k m) =
      faceCoordinate k j (γ s) - min 0 (faceCoordinate k j (γ s)) := by
    intro j
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, faceCoordinate_faceVector, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine hface _ (fun j => ?_) i ?_
  · rw [hℓ]
    exact sub_nonneg.mpr (min_le_right _ _)
  · rw [hℓ, min_eq_right (le_of_lt hi), sub_self]

theorem exists_local_flow (hv : IsSmoothField v) (htan : IsBoundaryTangent v) (p : c.total) :
    ∃ U : Set c.total, IsOpen U ∧ p ∈ U ∧ ∃ ε > (0 : ℝ), ∃ Φ : c.total → ℝ → c.total,
      ContMDiffOn ((cobordismModel (k + 1)).prod 𝓘(ℝ)) (cobordismModel (k + 1)) ∞
        (fun z => Φ z.1 z.2) (U ×ˢ Ioo (-ε) ε) ∧
      (∀ x ∈ U, Φ x 0 = x) ∧
      ∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε, HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) (Φ x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Φ x t))) := by
  set I := cobordismModel (k + 1) with hI
  set φ := extChartAt I p with hφ
  set z₀ := φ p
  set X := chartVector v p
  have hrange₂ : range I = {w | 0 ≤ faceCoordinate k 0 w ∧ 0 ≤ faceCoordinate k 1 w} := by
    rw [range_cobordismModel]
    exact Set.ext fun w => Fin.forall_fin_two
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
  have hh : ContDiffOn ℝ ∞ h {w | 0 ≤ faceCoordinate k 0 w ∧ 0 ≤ faceCoordinate k 1 w} := by
    rw [← hrange₂]
    intro w hw
    by_cases hwb : w ∈ ball z₀ r
    · have ht : φ.target ∈ 𝓝[range I] w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hwb),
          self_mem_nhdsWithin] with y hy hyr using hgood y hy hyr
      exact χ.contDiff.contDiffWithinAt.smul
        ((contDiffOn_chartVector hv p w (hgood w hwb hw)).mono_of_mem_nhdsWithin ht)
    · have hw' : w ∉ closedBall z₀ (r / 2) := fun hc =>
        hwb (closedBall_subset_ball (by linarith) hc)
      have he : h =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with y hy using hout y hy
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨g, hg, heq⟩ := exists_contDiff_quadrant_extension (faceCoordinate k 0)
    (faceCoordinate k 1) (faceVector k 0) (faceVector k 1)
    (by simp [faceCoordinate_faceVector]) (by simp [faceCoordinate_faceVector])
    (by simp [faceCoordinate_faceVector]) h hh (isCompact_closedBall z₀ (r / 2)) hout
  set Xt : cobordismSpace (k + 1) → cobordismSpace (k + 1) := fun w => χ w • g w
  have hXt : ContDiff ℝ ∞ Xt := χ.contDiff.smul hg
  have hXtc : HasCompactSupport Xt := by
    refine HasCompactSupport.intro (isCompact_closedBall z₀ (r / 2)) fun w hw => ?_
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hw))
    simp [Xt, this]
  have hXtval : ∀ w ∈ range I, Xt w = χ w • (χ w • X w) := by
    intro w hw
    have h₂ : g w = h w := heq (hrange₂ ▸ hw)
    simp [Xt, h, h₂]
  have hXtface : ∀ w, (∀ i, 0 ≤ faceCoordinate k i w) → ∀ i, faceCoordinate k i w = 0 →
      faceCoordinate k i (Xt w) = 0 := by
    intro w hw i hi
    have hwr : w ∈ range I := by
      rw [range_cobordismModel]
      exact hw
    rw [hXtval w hwr]
    by_cases hχw : χ w = 0
    · simp [hχw]
    have hwb : w ∈ ball z₀ r := by
      refine ball_subset_ball (by linarith : r / 2 ≤ r) (mem_ball.mpr ?_)
      by_contra hc
      exact hχw (χ.zero_of_le_dist (not_lt.mp hc))
    rw [map_smul, map_smul, htan p w (hgood w hwb hwr) i hi]
    simp
  obtain ⟨Ψ, hΨ, hΨ0, hΨd⟩ := Whitney.exists_global_flow hXt hXtc
  have inv : ∀ w ∈ range I, ∀ t : ℝ, Ψ w t ∈ range I := by
    intro w hw t
    rw [range_cobordismModel] at hw ⊢
    rcases le_total 0 t with ht | ht
    · exact mem_orthant_of_global hXt hXtc (fun y hy i hi => (hXtface y hy i hi).ge)
        (γ := Ψ w) (T := t) (fun s _ => (hΨd w s).hasDerivWithinAt)
        (by rw [hΨ0]; exact hw) t ⟨ht, le_rfl⟩
    · have hd : ∀ s : ℝ, HasDerivAt (fun s => Ψ w (-s)) (-Xt (Ψ w (-s))) s := by
        intro s
        have h := (hΨd w (-s)).scomp s (hasDerivAt_neg s)
        rwa [neg_one_smul] at h
      have hneg : ContDiff ℝ ∞ fun y => -Xt y := hXt.neg
      have h := mem_orthant_of_global (X := fun y => -Xt y) hneg hXtc.neg
        (fun y hy i hi => by rw [map_neg, hXtface y hy i hi, neg_zero]) (γ := fun s => Ψ w (-s)) (T := -t)
        (fun s _ => (hd s).hasDerivWithinAt) (by rw [neg_zero, hΨ0]; exact hw) (-t)
        ⟨neg_nonneg.mpr ht, le_rfl⟩
      simpa using h
  obtain ⟨M, hM⟩ := hXt.continuous.bounded_above_of_compact_support hXtc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀)
  have hspeed : ∀ w t, ‖Ψ w t - w‖ ≤ M * |t| := by
    intro w t
    have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Ψ w) (f' := fun s => Xt (Ψ w s)) (C := M)
      (fun s _ => (hΨd w s).hasDerivWithinAt) (fun s _ => hM _) (mem_univ 0) (mem_univ t)
    rwa [hΨ0, sub_zero, Real.norm_eq_abs] at h
  set ε := r / (8 * (M + 1)) with hε'
  have hε : 0 < ε := by positivity
  set U := φ.source ∩ φ ⁻¹' ball z₀ (r / 8)
  have hUo : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hxr : ∀ x ∈ U, φ x ∈ range I := fun x hx =>
    extChartAt_target_subset_range p (φ.map_source hx.1)
  have near : ∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε, Ψ (φ x) t ∈ ball z₀ (r / 4) := by
    intro x hx t ht
    have h₁ : ‖Ψ (φ x) t - φ x‖ ≤ r / 8 := by
      refine (hspeed (φ x) t).trans ?_
      have h₂ : |t| ≤ ε := (abs_lt.mpr ht).le
      refine (mul_le_mul (by linarith : M ≤ M + 1) h₂ (abs_nonneg _) (by linarith)).trans_eq ?_
      rw [hε']
      field_simp
    have h₃ : ‖φ x - z₀‖ < r / 8 := by
      have := hx.2
      rwa [mem_preimage, mem_ball, dist_eq_norm] at this
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (Ψ (φ x) t) (φ x) z₀
    linarith
  have tgt : ∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε, Ψ (φ x) t ∈ φ.target := fun x hx t ht =>
    hgood _ (ball_subset_ball (by linarith) (near x hx t ht)) (inv _ (hxr x hx) t)
  have hXX : ∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε, Xt (Ψ (φ x) t) = X (Ψ (φ x) t) := by
    intro x hx t ht
    have h1 : χ (Ψ (φ x) t) = 1 :=
      χ.one_of_mem_closedBall (ball_subset_closedBall (near x hx t ht))
    rw [hXtval _ (inv _ (hxr x hx) t), h1, one_smul, one_smul]
  set Φ : c.total → ℝ → c.total := fun x t => φ.symm (Ψ (φ x) t)
  refine ⟨U, hUo, ⟨mem_extChartAt_source p, mem_ball_self (by linarith)⟩, ε, hε, Φ, ?_, ?_, ?_⟩
  · have h₁ : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, cobordismSpace (k + 1) × ℝ) ∞
        (fun z : c.total × ℝ => (φ z.1, z.2)) (U ×ˢ Ioo (-ε) ε) := by
      have ha : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, cobordismSpace (k + 1)) ∞
          (fun z : c.total × ℝ => φ z.1) (U ×ˢ Ioo (-ε) ε) :=
        (contMDiffOn_extChartAt (I := I) (x := p)).comp contMDiffOn_fst fun z hz => by
          rw [mem_preimage, ← extChartAt_source I]
          exact hz.1.1
      exact ha.prodMk_space contMDiffOn_snd
    have h₂ := hΨ.contMDiff.comp_contMDiffOn h₁
    exact (contMDiffOn_extChartAt_symm p).comp h₂ fun z hz => tgt z.1 hz.1 z.2 hz.2
  · intro x hx
    change φ.symm (Ψ (φ x) 0) = x
    rw [hΨ0]
    exact φ.left_inv hx.1
  · intro x hx t ht
    have hwt := tgt x hx t ht
    have hγ : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, cobordismSpace (k + 1)) (Ψ (φ x)) univ t
        (ContinuousLinearMap.toSpanSingleton ℝ (Xt (Ψ (φ x) t))) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr
        (hΨd (φ x) t).hasDerivWithinAt.hasFDerivWithinAt
    have hsymm := (mdifferentiableWithinAt_extChartAt_symm (I := I) hwt).hasMFDerivWithinAt
    have hcomp := hsymm.comp t hγ (fun s _ => show s ∈ Ψ (φ x) ⁻¹' range I from
      inv _ (hxr x hx) s)
    refine (hasMFDerivWithinAt_univ.mp hcomp).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) I φ.symm (range I) (Ψ (φ x) t)
      ((1 : ℝ) • Xt (Ψ (φ x) t)) = (1 : ℝ) • v (φ.symm (Ψ (φ x) t))
    rw [one_smul, one_smul, hXX x hx t ht]
    exact mfderivWithin_symm_chartVector p hwt

theorem exists_uniform_local_flow (hv : IsSmoothField v) (htan : IsBoundaryTangent v) :
    ∃ ε > (0 : ℝ), ∀ x : c.total, ∃ U : Set c.total, IsOpen U ∧ x ∈ U ∧
      ∃ Φ : c.total → ℝ → c.total,
      ContMDiffOn ((cobordismModel (k + 1)).prod 𝓘(ℝ)) (cobordismModel (k + 1)) ∞
        (fun z => Φ z.1 z.2) (U ×ˢ Ioo (-ε) ε) ∧
      (∀ x ∈ U, Φ x 0 = x) ∧
      ∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε, HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) (Φ x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Φ x t))) := by
  choose U hUo hmem ε hε Φ hΦ h0 hd using exists_local_flow hv htan
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
  obtain ⟨e, he, hle⟩ : ∃ e > (0 : ℝ), ∀ p ∈ s, e ≤ ε p := by
    have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p ∈ s, e ≤ ε p := by
      rw [eventually_all_finset]
      intro p _
      filter_upwards [Ioo_mem_nhdsGT (hε p)] with e he using he.2.le
    obtain ⟨e, h₁, h₂⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨e, h₂, h₁⟩
  refine ⟨e, he, fun x => ?_⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hsub : Ioo (-e) e ⊆ Ioo (-ε p) (ε p) :=
    Ioo_subset_Ioo (neg_le_neg (hle p hp)) (hle p hp)
  exact ⟨U p, hUo p, hx, Φ p, (hΦ p).mono (prod_mono_right hsub), h0 p,
    fun y hy t ht => hd p y hy t (hsub ht)⟩

theorem hasMFDerivAt_comp_add {γ : ℝ → c.total} {s t : ℝ}
    (h : HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) γ (t + s)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ (t + s))))) :
    HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) (fun r => γ (r + s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ (t + s)))) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => r + s) t (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id t).add_const s)
  exact (h.comp t h₁).congr_mfderiv (ContinuousLinearMap.comp_id _)

theorem isMIntegralCurveOn_Ici_piecewise {γ δ : ℝ → c.total} {a : ℝ}
    (hγ : ∀ t ∈ Icc 0 a, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) γ (Icc 0 a) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))))
    (hδ : IsMIntegralCurveOn δ v (Ici 0)) (ha : 0 ≤ a) (h : γ a = δ 0) :
    IsMIntegralCurveOn (fun t => if t ≤ a then γ t else δ (t - a)) v (Ici 0) := by
  set η : ℝ → c.total := fun t => if t ≤ a then γ t else δ (t - a)
  intro T hT
  have h₁ : IsMIntegralCurveOn η v (Icc 0 a) :=
    UnitField.isMIntegralCurveOn_congr hγ fun u hu => ite_eq_left hu.2
  have h₂ : IsMIntegralCurveOn η v (Icc a (max (T + 1) (a + 1))) := by
    have hs : IsMIntegralCurveOn (fun s => δ (s - a)) v (Icc a (max (T + 1) (a + 1))) := by
      have h := hδ.comp_add (-a)
      refine IsMIntegralCurveOn.mono (s := {t | t + -a ∈ Ici (0 : ℝ)}) ?_ fun u hu => ?_
      · exact h
      · change 0 ≤ u + -a
        linarith [hu.1]
    refine UnitField.isMIntegralCurveOn_congr hs fun u hu => ?_
    change (if u ≤ a then γ u else δ (u - a)) = δ (u - a)
    split_ifs with hua
    · obtain rfl : u = a := le_antisymm hua hu.1
      rw [sub_self, h]
    · rfl
  have h₃ := UnitField.isMIntegralCurveOn_adjacent h₁ h₂ ha
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  have hT' : T ∈ Icc 0 (max (T + 1) (a + 1)) :=
    ⟨hT, (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)⟩
  refine (h₃ T hT').mono_of_mem_nhdsWithin ?_
  have hlt : T < max (T + 1) (a + 1) := (lt_add_one T).trans_le (le_max_left _ _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
    with u hu hud using ⟨hu, le_of_lt hud⟩

theorem exists_forward_curve (hv : IsSmoothField v) (htan : IsBoundaryTangent v) (x : c.total) :
    ∃ γ : ℝ → c.total, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ici 0) := by
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local_flow hv htan
  have hstep : ∀ y : c.total, ∃ γ : ℝ → c.total, γ 0 = y ∧ ∀ t ∈ Icc 0 (ε / 2),
      HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) := by
    intro y
    obtain ⟨U, -, hy, Φ, -, h0, hd⟩ := hloc y
    exact ⟨Φ y, h0 y hy, fun t ht => hd y hy t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  choose γ h0 hd using hstep
  have hτ : 0 < ε / 2 := half_pos hε
  have key : ∀ n : ℕ, ∀ y, ∃ η : ℝ → c.total, η 0 = y ∧
      ∀ t ∈ Icc 0 (n * (ε / 2)), HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) η
        (Icc 0 (n * (ε / 2))) t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (η t))) := by
    intro n
    induction n with
    | zero =>
      intro y
      refine ⟨γ y, h0 y, fun t ht => ?_⟩
      rw [Nat.cast_zero, zero_mul, Icc_self] at ht ⊢
      obtain rfl : t = 0 := ht
      exact (hd y 0 ⟨le_rfl, hτ.le⟩).hasMFDerivWithinAt
    | succ n ih =>
      intro y
      obtain ⟨η, hη0, hη⟩ := ih (γ y (ε / 2))
      refine ⟨fun t => if t ≤ ε / 2 then γ y t else η (t - ε / 2),
        (ite_eq_left hτ.le).trans (h0 y), ?_⟩
      have hn : (0 : ℝ) ≤ n * (ε / 2) := mul_nonneg (Nat.cast_nonneg n) hτ.le
      have e : ((n + 1 : ℕ) : ℝ) * (ε / 2) = ε / 2 + n * (ε / 2) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [e]
      refine UnitField.isMIntegralCurveOn_adjacent (d := ε / 2) ?_ ?_ hτ.le
        (le_add_of_nonneg_right hn)
      · refine UnitField.isMIntegralCurveOn_congr (γ := γ y) (fun t ht => ?_)
          fun u hu => ite_eq_left hu.2
        exact (hd y t ht).hasMFDerivWithinAt
      · have hs : IsMIntegralCurveOn (fun s => η (s - ε / 2)) v
            (Icc (ε / 2) (ε / 2 + n * (ε / 2))) := by
          have h : IsMIntegralCurveOn η v (Icc 0 (n * (ε / 2))) := hη
          refine IsMIntegralCurveOn.mono
            (s := {t | t + -(ε / 2) ∈ Icc 0 (n * (ε / 2))}) (h.comp_add (-(ε / 2)))
            fun u hu => ?_
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        refine UnitField.isMIntegralCurveOn_congr hs fun u hu => ?_
        split_ifs with h
        · obtain rfl : u = ε / 2 := le_antisymm h hu.1
          rw [sub_self, hη0]
        · rfl
  choose η hη0 hη using key
  have agree : ∀ n m : ℕ, n ≤ m → EqOn (η n x) (η m x) (Icc 0 (n * (ε / 2))) := by
    intro n m hnm
    have hn : (0 : ℝ) ≤ n * (ε / 2) := mul_nonneg (Nat.cast_nonneg n) hτ.le
    have hm : (0 : ℝ) ≤ m * (ε / 2) := mul_nonneg (Nat.cast_nonneg m) hτ.le
    have hle : (n : ℝ) * (ε / 2) ≤ m * (ε / 2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) hτ.le
    have ext : ∀ j : ℕ, ∃ ζ : ℝ → c.total,
        IsMIntegralCurveOn ζ v (Ici 0) ∧ EqOn ζ (η j x) (Icc 0 (j * (ε / 2))) := by
      intro j
      have hj : (0 : ℝ) ≤ j * (ε / 2) := mul_nonneg (Nat.cast_nonneg j) hτ.le
      have build : ∀ y, ∃ δ : ℝ → c.total, δ 0 = y ∧ IsMIntegralCurveOn δ v (Ici 0) := by
        intro y
        set S : ℕ → c.total := fun N => (fun z => γ z (ε / 2))^[N] y with hS
        set δ : ℝ → c.total := fun t =>
          γ (S ⌊t / (ε / 2)⌋₊) (t - ⌊t / (ε / 2)⌋₊ * (ε / 2)) with hδ
        have piece : ∀ N : ℕ, EqOn δ (fun t => γ (S N) (t - N * (ε / 2)))
            (Icc (N * (ε / 2)) ((N + 1) * (ε / 2))) := by
          intro N t ht
          have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have ht0 : 0 ≤ t := (mul_nonneg hN hτ.le).trans ht.1
          rcases ht.2.lt_or_eq with hlt | heq
          · have hf : ⌊t / (ε / 2)⌋₊ = N := by
              rw [Nat.floor_eq_iff (div_nonneg ht0 hτ.le)]
              exact ⟨(le_div_iff₀ hτ).mpr ht.1, (div_lt_iff₀ hτ).mpr hlt⟩
            simp only [hδ, hf]
          · have hf : ⌊t / (ε / 2)⌋₊ = N + 1 := by
              rw [heq, mul_div_cancel_right₀ _ hτ.ne', ← Nat.cast_add_one, Nat.floor_natCast]
            have e₁ : t - ((N + 1 : ℕ) : ℝ) * (ε / 2) = 0 := by
              rw [heq, Nat.cast_add_one, sub_self]
            have e₂ : t - (N : ℝ) * (ε / 2) = ε / 2 := by
              rw [heq]
              ring
            have e₃ : S (N + 1) = γ (S N) (ε / 2) :=
              Function.iterate_succ_apply' (fun z => γ z (ε / 2)) N y
            simp only [hδ, hf, e₁, e₂, h0, e₃]
        have cur : ∀ N : ℕ, IsMIntegralCurveOn δ v (Icc (N * (ε / 2)) ((N + 1) * (ε / 2))) := by
          intro N
          refine UnitField.isMIntegralCurveOn_congr
            (γ := fun t => γ (S N) (t - N * (ε / 2))) (fun t ht => ?_) (piece N)
          have hmem : t + -(N * (ε / 2)) ∈ Icc (0 : ℝ) (ε / 2) :=
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact (hasMFDerivAt_comp_add (s := -(N * (ε / 2)))
            (hd (S N) _ hmem)).hasMFDerivWithinAt
        have upto : ∀ N : ℕ, IsMIntegralCurveOn δ v (Icc 0 ((N + 1) * (ε / 2))) := by
          intro N
          induction N with
          | zero => simpa using cur 0
          | succ N ih =>
            have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
            have h := cur (N + 1)
            rw [Nat.cast_add_one] at h ⊢
            exact UnitField.isMIntegralCurveOn_adjacent ih h (by positivity)
              (mul_le_mul_of_nonneg_right (by linarith) hτ.le)
        refine ⟨δ, ?_, fun t ht => ?_⟩
        · simp [hδ, S, h0]
        · obtain ⟨N, hN⟩ := exists_nat_gt (t / (ε / 2))
          have htN : t < (N + 1) * (ε / 2) :=
            (div_lt_iff₀ hτ).mp (hN.trans (lt_add_one _))
          refine (upto N t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin ?_
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN)]
            with u hu hud using ⟨hu, le_of_lt hud⟩
      obtain ⟨δ, hδ0, hδ⟩ := build (η j x (j * (ε / 2)))
      refine ⟨_, isMIntegralCurveOn_Ici_piecewise (hη j x) hδ hj hδ0.symm, fun u hu => ?_⟩
      exact ite_eq_left hu.2
    obtain ⟨ζ₁, c₁, e₁⟩ := ext n
    obtain ⟨ζ₂, c₂, e₂⟩ := ext m
    intro t ht
    have h := eqOn_Ici_of_isMIntegralCurveOn hv c₁ c₂ (by
      rw [e₁ ⟨le_rfl, hn⟩, e₂ ⟨le_rfl, hm⟩, hη0, hη0]) ht.1
    rwa [e₁ ht, e₂ ⟨ht.1, ht.2.trans hle⟩] at h
  set δ : ℝ → c.total := fun t => η (⌊t / (ε / 2)⌋₊ + 1) x t with hδ
  have hfl : ∀ t : ℝ, 0 ≤ t → t ∈ Icc 0 (((⌊t / (ε / 2)⌋₊ + 1 : ℕ) : ℝ) * (ε / 2)) := by
    intro t ht
    refine ⟨ht, ?_⟩
    rw [Nat.cast_add_one]
    exact (div_le_iff₀ hτ).mp (Nat.lt_floor_add_one _).le
  have same : ∀ N : ℕ, EqOn δ (η N x) (Icc 0 (N * (ε / 2))) := by
    intro N t ht
    set m := ⌊t / (ε / 2)⌋₊ + 1
    rcases le_total m N with h | h
    · exact agree m N h (hfl t ht.1)
    · exact (agree N m h ht).symm
  refine ⟨δ, ?_, fun t ht => ?_⟩
  · exact hη0 _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (t / (ε / 2))
  have htN : t < N * (ε / 2) := (div_lt_iff₀ hτ).mp hN
  have h : IsMIntegralCurveOn δ v (Icc 0 (N * (ε / 2))) :=
    UnitField.isMIntegralCurveOn_congr (hη N x) (same N)
  refine (h t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN)]
    with u hu hud using ⟨hu, le_of_lt hud⟩

theorem isSmoothField_neg (hv : IsSmoothField v) : IsSmoothField fun x => -v x :=
  fun x => (hv x).neg_section

theorem isBoundaryTangent_neg (htan : IsBoundaryTangent v) :
    IsBoundaryTangent fun x => -v x := by
  intro p z hz i hi
  have h : chartVector (fun x => -v x) p z = -chartVector v p z := map_neg _ _
  rw [h, map_neg, htan p z hz i hi, neg_zero]

theorem exists_integral_curve (hv : IsSmoothField v) (htan : IsBoundaryTangent v) (x : c.total) :
    ∃ γ : ℝ → c.total, γ 0 = x ∧ IsMIntegralCurve γ v := by
  obtain ⟨γ₁, h10, h1⟩ := exists_forward_curve hv htan x
  obtain ⟨γ₂, h20, h2⟩ := exists_forward_curve (isSmoothField_neg hv)
    (isBoundaryTangent_neg htan) x
  set γ : ℝ → c.total := fun t => if 0 ≤ t then γ₁ t else γ₂ (-t)
  have hrev : IsMIntegralCurveOn (fun s => γ₂ (-s)) v (Iic 0) := by
    have h := h2.comp_mul (-1)
    have hf : ((-1 : ℝ) • fun x => -v x) = v := by
      funext y
      simp
    rw [hf] at h
    have e : (γ₂ ∘ fun t => t * -1) = fun s => γ₂ (-s) := by
      funext s
      simp
    rw [e] at h
    refine h.mono fun t (ht : t ≤ 0) => ?_
    change 0 ≤ t * -1
    linarith
  have a : IsMIntegralCurveOn γ v (Ici 0) :=
    UnitField.isMIntegralCurveOn_congr h1 fun t ht => ite_eq_left ht
  have b : IsMIntegralCurveOn γ v (Iic 0) := by
    refine UnitField.isMIntegralCurveOn_congr hrev fun t (ht : t ≤ 0) => ?_
    change (if 0 ≤ t then γ₁ t else γ₂ (-t)) = γ₂ (-t)
    split_ifs with h
    · obtain rfl : t = 0 := le_antisymm ht h
      rw [neg_zero, h10, h20]
    · rfl
  refine ⟨γ, (ite_eq_left le_rfl).trans h10, fun t => ?_⟩
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (b t h.le).hasMFDerivAt (Iic_mem_nhds h)
  · have hu := (a 0 self_mem_Ici).union (b 0 self_mem_Iic)
    rw [union_comm, Iic_union_Ici] at hu
    exact hasMFDerivWithinAt_univ.mp hu
  · exact (a t h.le).hasMFDerivAt (Ici_mem_nhds h)

theorem eq_of_isMIntegralCurve (hv : IsSmoothField v) {γ₁ γ₂ : ℝ → c.total}
    (h₁ : IsMIntegralCurve γ₁ v) (h₂ : IsMIntegralCurve γ₂ v) (h : γ₁ 0 = γ₂ 0) : γ₁ = γ₂ := by
  funext t
  rcases le_total 0 t with ht | ht
  · exact eqOn_Ici_of_isMIntegralCurveOn hv (h₁.isMIntegralCurveOn _)
      (h₂.isMIntegralCurveOn _) h ht
  have flip : ∀ γ : ℝ → c.total, IsMIntegralCurve γ v →
      IsMIntegralCurveOn (γ ∘ (· * (-1 : ℝ))) ((-1 : ℝ) • v) (Ici 0) := fun γ hγ =>
    (hγ.comp_mul (-1)).isMIntegralCurveOn _
  have hs : IsSmoothField ((-1 : ℝ) • v) := ContMDiff.const_smul_section (a := (-1 : ℝ)) hv
  have e := eqOn_Ici_of_isMIntegralCurveOn hs (flip γ₁ h₁) (flip γ₂ h₂) (by simpa using h)
    (show 0 ≤ -t by linarith)
  simpa using e

theorem eqOn_Icc_of_isMIntegralCurveOn (hv : IsSmoothField v) (htan : IsBoundaryTangent v)
    {γ δ : ℝ → c.total} {a : ℝ} (ha : 0 ≤ a) (hγ : IsMIntegralCurveOn γ v (Icc 0 a))
    (hδ : IsMIntegralCurve δ v) (h0 : γ 0 = δ 0) : EqOn γ δ (Icc 0 a) := by
  obtain ⟨ζ, hζ0, hζ⟩ := exists_forward_curve hv htan (γ a)
  have h₁ := isMIntegralCurveOn_Ici_piecewise hγ hζ ha hζ0.symm
  intro t ht
  have h := eqOn_Ici_of_isMIntegralCurveOn hv h₁ (hδ.isMIntegralCurveOn _) (by
    rw [ite_eq_left ha]
    exact h0) ht.1
  beta_reduce at h
  rwa [ite_eq_left ht.2] at h

theorem exists_flow (hv : IsSmoothField v) (htan : IsBoundaryTangent v) :
    ∃ Φ : ℝ → c.total → c.total,
      ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Φ) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      ∀ x, IsMIntegralCurve (fun t => Φ t x) v := by
  choose G hG0 hG using exists_integral_curve hv htan
  set Φ : ℝ → c.total → c.total := fun t x => G x t with hΦdef
  have hgroup : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x := by
    intro s t x
    have h₂ : IsMIntegralCurve (fun r => G x (r + t)) v := fun r =>
      hasMFDerivAt_comp_add (hG x (r + t))
    have h := eq_of_isMIntegralCurve hv (hG (G x t)) h₂ (by simp [hG0])
    exact congrFun h s
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local_flow hv htan
  have small : ContMDiffOn (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
      (uncurry Φ) (Ioo (-(ε / 2)) (ε / 2) ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
    obtain ⟨U, hUo, hx, Ψ, hΨ, hΨ0, hΨd⟩ := hloc x₀
    have agree : ∀ x ∈ U, ∀ t ∈ Ioo (-(ε / 2)) (ε / 2), Φ t x = Ψ x t := by
      intro x hxU t ht
      have hsub : ∀ u ∈ Icc (-(ε / 2)) (ε / 2), u ∈ Ioo (-ε) ε := fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcur : IsMIntegralCurveOn (Ψ x) v (Icc (-(ε / 2)) (ε / 2)) := fun u hu =>
        (hΨd x hxU u (hsub u hu)).hasMFDerivWithinAt
      have h0 : Ψ x 0 = G x 0 := by rw [hΨ0 x hxU, hG0]
      have join : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ u ∈ Icc 0 (ε / 2), Ψ x (σ * u) = G x (σ * u) := by
        intro σ hσ u hu
        have hw : IsSmoothField (σ • v) := ContMDiff.const_smul_section (a := σ) hv
        have hwt : IsBoundaryTangent (σ • v) := by
          rcases hσ with rfl | rfl
          · rwa [one_smul]
          · have e : ((-1 : ℝ) • v) = fun y => -v y := funext fun y => neg_one_smul ℝ (v y)
            rw [e]
            exact isBoundaryTangent_neg htan
        have c₁ : ∀ r ∈ Icc (0 : ℝ) (ε / 2),
            HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) (Ψ x ∘ (· * σ)) (Icc 0 (ε / 2)) r
              ((1 : ℝ →L[ℝ] ℝ).smulRight ((σ • v) ((Ψ x ∘ (· * σ)) r))) := by
          refine IsMIntegralCurveOn.mono (hcur.comp_mul σ) fun r hr => ?_
          change r * σ ∈ Icc (-(ε / 2)) (ε / 2)
          rcases hσ with rfl | rfl
          · exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
          · exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
        obtain ⟨δ, hδ0, hδ⟩ := exists_forward_curve hw hwt ((Ψ x ∘ (· * σ)) (ε / 2))
        have c₂ := isMIntegralCurveOn_Ici_piecewise c₁ hδ (half_pos hε).le hδ0.symm
        have c₃ : IsMIntegralCurveOn (G x ∘ (· * σ)) (σ • v) (Ici 0) :=
          ((hG x).comp_mul σ).isMIntegralCurveOn _
        have h := eqOn_Ici_of_isMIntegralCurveOn hw c₂ c₃ (by
          rw [ite_eq_left (half_pos hε).le]
          simp [h0]) hu.1
        beta_reduce at h
        rw [ite_eq_left hu.2] at h
        rw [mul_comm]
        exact h
      change G x t = Ψ x t
      rcases le_total 0 t with h | h
      · have := join 1 (Or.inl rfl) t ⟨h, ht.2.le⟩
        rw [one_mul] at this
        exact this.symm
      · have := join (-1) (Or.inr rfl) (-t) ⟨by linarith, by linarith [ht.1]⟩
        rw [neg_one_mul, neg_neg] at this
        exact this.symm
    have hswap : ContMDiffOn (𝓘(ℝ).prod (cobordismModel (k + 1)))
        ((cobordismModel (k + 1)).prod 𝓘(ℝ)) ∞ (fun z : ℝ × c.total => (z.2, z.1))
        (Ioo (-(ε / 2)) (ε / 2) ×ˢ U) := (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn
    have h := hΨ.comp hswap fun z hz =>
      show (z.2, z.1) ∈ U ×ˢ Ioo (-ε) ε from
        ⟨hz.2, ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩⟩
    have hn : Ioo (-(ε / 2)) (ε / 2) ×ˢ U ∈ 𝓝 (t₀, x₀) :=
      prod_mem_nhds (isOpen_Ioo.mem_nhds ht₀) (hUo.mem_nhds hx)
    refine ((h.contMDiffAt hn).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hn] with z hz
    exact agree z.2 hz.2 z.1 hz.1
  have hslice : ∀ t : ℝ, |t| < ε / 2 →
      ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (Φ t) := by
    intro t ht x
    have h : ContMDiffAt (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
        (uncurry Φ) (t, x) := small.contMDiffAt
      (prod_mem_nhds (isOpen_Ioo.mem_nhds (abs_lt.mp ht)) univ_mem)
    exact h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hall : ∀ t : ℝ, ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (Φ t) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / (ε / 2))
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg _) (half_pos hε).le) hn
    have hs : |t / n| < ε / 2 := by
      rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, mul_comm]
      exact (div_lt_iff₀ (half_pos hε)).mp hn
    have iter : ∀ m : ℕ, ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
        (Φ (m * (t / n))) := by
      intro m
      induction m with
      | zero =>
        have e : Φ ((0 : ℕ) * (t / n)) = id := by
          funext x
          simp [hΦdef, hG0]
        rw [e]
        exact contMDiff_id
      | succ m ih =>
        have e : Φ ((m + 1 : ℕ) * (t / n)) = Φ (t / n) ∘ Φ (m * (t / n)) := by
          funext x
          rw [comp_apply, hgroup]
          congr 1
          rw [Nat.cast_add_one]
          ring
        rw [e]
        exact (hslice _ hs).comp ih
    have h := iter n
    rwa [mul_div_cancel₀ _ hn0.ne'] at h
  refine ⟨Φ, ?_, fun x => hG0 x, hgroup, hG⟩
  rintro ⟨t₀, x₀⟩
  have h₁ : ContMDiffAt (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
      (uncurry Φ) (0, Φ t₀ x₀) := small.contMDiffAt
    (prod_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, half_pos hε⟩) univ_mem)
  have h₂ : ContMDiffAt (𝓘(ℝ).prod (cobordismModel (k + 1)))
      (𝓘(ℝ).prod (cobordismModel (k + 1))) ∞
      (fun z : ℝ × c.total => (z.1 - t₀, Φ t₀ z.2)) (t₀, x₀) := by
    refine ContMDiffAt.prodMk ?_ ((hall t₀).contMDiffAt.comp _ contMDiffAt_snd)
    exact ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp _ contMDiffAt_fst
  have h₃ := h₁.comp_of_eq h₂ (by simp)
  refine h₃.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  change Φ z.1 z.2 = Φ (z.1 - t₀) (Φ t₀ z.2)
  rw [hgroup, sub_add_cancel]

end Novikov.SmoothCobordism.Rearrange
