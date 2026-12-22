module

public import Novikov.WallSurgery.Immersion.CellStep

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

namespace Parametrisation

theorem contDiffOn_extChartAt_toFun [IsManifold (closedModel n) ∞ M] (c : Parametrisation n M)
    (y : M) :
    IsOpen (c.toFun ⁻¹' (extChartAt (closedModel n) y).source) ∧
      ContDiffOn ℝ ∞ (fun z => extChartAt (closedModel n) y (c.toFun z))
        (c.toFun ⁻¹' (extChartAt (closedModel n) y).source) := by
  refine ⟨(isOpen_extChartAt_source y).preimage c.contMDiff.continuous,
    contMDiffOn_iff_contDiffOn.1 ?_⟩
  refine (contMDiffOn_extChartAt (x := y)).comp c.contMDiff.contMDiffOn fun w hw => ?_
  rw [← extChartAt_source (closedModel n)]
  exact hw

theorem contDiffOn_inv_extChartAt [IsManifold (closedModel n) ∞ M] (c : Parametrisation n M)
    (y : M) :
    ∃ D : Set (Fin n → ℝ), IsOpen D ∧
      (∀ z, z ∈ (extChartAt (closedModel n) y).source → z ∈ range c.toFun →
        extChartAt (closedModel n) y z ∈ D) ∧
      ContDiffOn ℝ ∞ (fun w => c.inv ((extChartAt (closedModel n) y).symm w)) D := by
  set φ := extChartAt (closedModel n) y with hφ
  have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ φ.symm φ.target :=
    contMDiffOn_extChartAt_symm y
  have hDo : IsOpen (φ.target ∩ φ.symm ⁻¹' range c.toFun) :=
    h1.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target y) c.isOpen_range
  refine ⟨_, hDo, fun z hz hr => ⟨φ.map_source hz, ?_⟩, contMDiffOn_iff_contDiffOn.1
    (c.contMDiffOn_inv.comp (h1.mono inter_subset_left) fun w hw => hw.2)⟩
  change φ.symm (φ z) ∈ range c.toFun
  rw [φ.left_inv hz]
  exact hr

theorem continuousOn_tangentMap_inv [IsManifold (closedModel n) ∞ M] (c : Parametrisation n M) :
    ContinuousOn (fun q : TangentBundle (closedModel n) M =>
      tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv q) {q | q.proj ∈ range c.toFun} := by
  have h := c.contMDiffOn_inv.continuousOn_tangentMapWithin (by simp) c.isOpen_range.uniqueMDiffOn
  refine h.congr fun q hq => ?_
  have d : MDifferentiableAt (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv q.proj :=
    c.mdifferentiableAt_inv hq
  exact (tangentMapWithin_eq_tangentMap (c.isOpen_range.uniqueMDiffWithinAt hq) d).symm

def ball (c : Parametrisation n M) (a : 𝔼 n) {R : ℝ} (hR : 0 < R) : Parametrisation n M := by
  set β := OpenPartialHomeomorph.univBall (0 : 𝔼 n) R with hβ
  have hβs : β.source = univ := OpenPartialHomeomorph.univBall_source 0 R
  have hβt : β.target = Metric.ball 0 R := OpenPartialHomeomorph.univBall_target 0 hR
  have hβm : ∀ z, β z ∈ Metric.ball (0 : 𝔼 n) R := fun z => hβt ▸ β.map_source (hβs ▸ mem_univ z)
  have hβc : ContDiff ℝ ∞ β := OpenPartialHomeomorph.contDiff_univBall
  have hβi : ContDiffOn ℝ ∞ β.symm (Metric.ball 0 R) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hrange : range (fun z => c.toFun (a + β z)) =
      range c.toFun ∩ (fun y => c.inv y - a) ⁻¹' Metric.ball 0 R := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      change c.inv (c.toFun (a + β z)) - a ∈ Metric.ball (0 : 𝔼 n) R
      rw [c.left_inv, add_sub_cancel_left]
      exact hβm z
    · rintro ⟨h1, h2⟩
      refine ⟨β.symm (c.inv y - a), ?_⟩
      change c.toFun (a + β (β.symm (c.inv y - a))) = y
      rw [β.right_inv (hβt.symm ▸ h2), add_sub_cancel, c.right_inv h1]
  refine ⟨fun z => c.toFun (a + β z), fun y => β.symm (c.inv y - a), ?_, ?_, ?_, fun z => ?_⟩
  · rw [hrange]
    exact (c.contMDiffOn_inv.continuousOn.sub continuousOn_const).isOpen_inter_preimage
      c.isOpen_range Metric.isOpen_ball
  · exact c.contMDiff.comp (contDiff_const.add hβc).contMDiff
  · refine hβi.contMDiffOn.comp (f := fun y => c.inv y - a) ?_ fun y hy => ?_
    · have h1 : ContMDiffOn (closedModel n) 𝓘(ℝ, 𝔼 n) ∞ c.inv
          (range fun z => c.toFun (a + β z)) :=
        c.contMDiffOn_inv.mono (hrange.symm ▸ inter_subset_left)
      exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn h1
    · rw [hrange] at hy
      exact hy.2
  · rw [c.left_inv, add_sub_cancel_left, β.left_inv (hβs ▸ mem_univ z)]

theorem ball_toFun (c : Parametrisation n M) (a : 𝔼 n) {R : ℝ} (hR : 0 < R) (z : 𝔼 n) :
    (c.ball a hR).toFun z = c.toFun (a + OpenPartialHomeomorph.univBall (0 : 𝔼 n) R z) := rfl

theorem univBall_zero_apply {R : ℝ} (hR : 0 < R) (z : 𝔼 n) :
    OpenPartialHomeomorph.univBall (0 : 𝔼 n) R z = R • (√(1 + ‖z‖ ^ 2))⁻¹ • z := by
  rw [OpenPartialHomeomorph.univBall, dite_eq_left hR]
  change R • (√(1 + ‖z‖ ^ 2))⁻¹ • z + 0 = _
  rw [add_zero]

theorem norm_univBall_zero_le {R : ℝ} (hR : 0 < R) (z : 𝔼 n) :
    ‖OpenPartialHomeomorph.univBall (0 : 𝔼 n) R z‖ ≤ R * ‖z‖ := by
  rw [univBall_zero_apply hR, norm_smul, norm_smul, Real.norm_of_nonneg hR.le, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h : 1 ≤ √(1 + ‖z‖ ^ 2) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)) hR.le

theorem image_ball_subset (c : Parametrisation n M) (a : 𝔼 n) {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    (c.ball a hR).toFun '' closedBall 0 ρ ⊆ c.toFun '' closedBall a (R * ρ) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨a + OpenPartialHomeomorph.univBall (0 : 𝔼 n) R z, ?_, rfl⟩
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact (norm_univBall_zero_le hR z).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hR.le)

theorem subset_image_ball (c : Parametrisation n M) (a : 𝔼 n) {R : ℝ} (hR : 0 < R) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    c.toFun '' closedBall a (R * ρ / 2) ⊆ (c.ball a hR).toFun '' Metric.ball 0 ρ := by
  rintro _ ⟨w, hw, rfl⟩
  set β := OpenPartialHomeomorph.univBall (0 : 𝔼 n) R with hβ
  have hβt : β.target = Metric.ball 0 R := OpenPartialHomeomorph.univBall_target 0 hR
  have hw' : ‖w - a‖ ≤ R * ρ / 2 := by rwa [mem_closedBall, dist_eq_norm] at hw
  have hwR : w - a ∈ β.target := by
    rw [hβt, mem_ball_zero_iff]
    exact lt_of_le_of_lt hw' (by nlinarith)
  set z := β.symm (w - a) with hz
  have hz1 : β z = w - a := β.right_inv hwR
  refine ⟨z, ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    have e := congrArg norm hz1
    rw [hβ, univBall_zero_apply hR, norm_smul, norm_smul, Real.norm_of_nonneg hR.le, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at e
    have s0 : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have s2 : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
    have e2 : R * ‖z‖ ≤ R * ρ / 2 * √(1 + ‖z‖ ^ 2) := by
      have e3 : R * ‖z‖ = ‖w - a‖ * √(1 + ‖z‖ ^ 2) := by
        rw [← e]
        field_simp
      rw [e3]
      exact mul_le_mul_of_nonneg_right hw' s0.le
    have e4 : 2 * ‖z‖ ≤ ρ * √(1 + ‖z‖ ^ 2) := by
      refine le_of_mul_le_mul_left ?_ hR
      linarith
    have e5 : (2 * ‖z‖) ^ 2 ≤ (ρ * √(1 + ‖z‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) e4 2
    rw [mul_pow, mul_pow, s2] at e5
    have e6 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    by_contra c0
    have e7 : ρ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hρ.le (not_lt.1 c0) 2
    have e8 : 0 < ρ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e6 (sq_nonneg ‖z‖)]
  · rw [ball_toFun, ← hβ, hz1, add_sub_cancel]

theorem range_ball (c : Parametrisation n M) (a : 𝔼 n) {R : ℝ} (hR : 0 < R) :
    range (c.ball a hR).toFun = c.toFun '' Metric.ball a R := by
  have hβt : (OpenPartialHomeomorph.univBall (0 : 𝔼 n) R).target = Metric.ball 0 R :=
    OpenPartialHomeomorph.univBall_target 0 hR
  have hβs : (OpenPartialHomeomorph.univBall (0 : 𝔼 n) R).source = univ :=
    OpenPartialHomeomorph.univBall_source 0 R
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have h : OpenPartialHomeomorph.univBall (0 : 𝔼 n) R z ∈ Metric.ball (0 : 𝔼 n) R :=
      hβt ▸ (OpenPartialHomeomorph.univBall (0 : 𝔼 n) R).map_source (hβs ▸ mem_univ z)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.1 h
  · rintro ⟨w, hw, rfl⟩
    have h : w - a ∈ (OpenPartialHomeomorph.univBall (0 : 𝔼 n) R).target := by
      rw [hβt, mem_ball_zero_iff, ← dist_eq_norm]
      exact hw
    refine ⟨(OpenPartialHomeomorph.univBall (0 : 𝔼 n) R).symm (w - a), ?_⟩
    rw [ball_toFun, (OpenPartialHomeomorph.univBall (0 : 𝔼 n) R).right_inv h, add_sub_cancel]

theorem exists_centred [IsManifold (closedModel n) ∞ M] (p : M) :
    ∃ c : Parametrisation n M, c.toFun 0 = p := by
  set e := EuclideanSpace.equiv (Fin n) ℝ with he
  set a : 𝔼 n := e.symm (extChartAt (closedModel n) p p) with ha
  have hea : e a = extChartAt (closedModel n) p p := e.apply_symm_apply _
  have h1 : IsOpen (e ⁻¹' (extChartAt (closedModel n) p).target) :=
    (isOpen_extChartAt_target p).preimage e.continuous
  have h2 : a ∈ e ⁻¹' (extChartAt (closedModel n) p).target := by
    change e a ∈ (extChartAt (closedModel n) p).target
    rw [hea]
    exact mem_extChartAt_target p
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 h1 a h2
  obtain ⟨P, hP⟩ := exists_parametrisation (n := n) p a hR hsub
  have h3 : p ∈ range P.toFun := by
    rw [hP]
    refine ⟨mem_extChartAt_source p, ?_⟩
    change a ∈ Metric.ball a R
    exact mem_ball_self hR
  set b := P.inv p with hb
  have hrange : range (fun z => P.toFun (z + b)) = range P.toFun :=
    (add_right_surjective b).range_comp P.toFun
  refine ⟨⟨fun z => P.toFun (z + b), fun y => P.inv y - b, ?_, ?_, ?_, fun z => ?_⟩, ?_⟩
  · rw [hrange]
    exact P.isOpen_range
  · exact P.contMDiff.comp (contDiff_id.add contDiff_const).contMDiff
  · rw [hrange]
    exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn P.contMDiffOn_inv
  · rw [P.left_inv, add_sub_cancel_right]
  · change P.toFun (0 + b) = p
    rw [zero_add, hb, P.right_inv h3]

end Parametrisation

end Novikov.WallSurgery
