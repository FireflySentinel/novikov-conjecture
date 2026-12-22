module

public import Novikov.WallSurgery.Tori.Normal.CollarZone

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval NNReal Topology.Homotopy

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ}

def edgeRad (s : ℝ) : ℝ := 1 - s / (4 * (1 + s))

def edgeTime (r : ℝ) : ℝ := 4 * (1 - r) / (4 * r - 3)

theorem edgeRad_mem {s : ℝ} (hs : 0 ≤ s) : 3 / 4 < edgeRad s ∧ edgeRad s ≤ 1 := by
  have h : (0 : ℝ) < 4 * (1 + s) := by positivity
  unfold edgeRad
  constructor
  · have h₁ : s / (4 * (1 + s)) < 1 / 4 := by
      rw [div_lt_iff₀ h]
      linarith
    linarith
  · have h₁ : 0 ≤ s / (4 * (1 + s)) := div_nonneg hs h.le
    linarith

theorem edgeTime_nonneg {r : ℝ} (hr : 3 / 4 < r) (h1 : r ≤ 1) : 0 ≤ edgeTime r := by
  have h : 0 ≤ 4 * r - 3 := by linarith
  exact div_nonneg (by linarith) h

theorem edgeTime_edgeRad {s : ℝ} (hs : 0 ≤ s) : edgeTime (edgeRad s) = s := by
  have h1 : (1 : ℝ) + s ≠ 0 := by positivity
  have e : 4 * edgeRad s - 3 = (1 + s)⁻¹ := by
    unfold edgeRad
    field_simp
    ring
  unfold edgeTime
  rw [e, div_inv_eq_mul]
  unfold edgeRad
  field_simp
  ring

theorem edgeRad_edgeTime {r : ℝ} (hr : 3 / 4 < r) : edgeRad (edgeTime r) = r := by
  have h1 : 4 * r - 3 ≠ 0 := by
    have : 0 < 4 * r - 3 := by linarith
    exact this.ne'
  have h2 : 1 + edgeTime r = (4 * r - 3)⁻¹ := by
    unfold edgeTime
    field_simp
    ring
  unfold edgeRad
  rw [h2]
  unfold edgeTime
  field_simp
  ring

theorem continuous_edgeRad {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} (hf : Continuous f)
    (h : ∀ z, 0 ≤ f z) : Continuous fun z => edgeRad (f z) := by
  refine continuous_const.sub (hf.div (continuous_const.mul (continuous_const.add hf)) fun z => ?_)
  have h0 := h z
  positivity

theorem continuous_edgeTime {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} (hf : Continuous f)
    (h : ∀ z, 3 / 4 < f z) : Continuous fun z => edgeTime (f z) := by
  refine (continuous_const.mul (continuous_const.sub hf)).div
    ((continuous_const.mul hf).sub continuous_const) fun z => ?_
  have h0 := h z
  have : 0 < 4 * f z - 3 := by linarith
  exact this.ne'

def edgePoint (z : HandleSphere k × Torus n × ℝ≥0) : Target k n :=
  (discPoint (edgeRad (z.2.2 : ℝ) • (z.1 : EuclideanSpace ℝ (Fin k))), z.2.1)

theorem coe_edgePoint (z : HandleSphere k × Torus n × ℝ≥0) :
    ((edgePoint z).1 : EuclideanSpace ℝ (Fin k)) =
      edgeRad (z.2.2 : ℝ) • (z.1 : EuclideanSpace ℝ (Fin k)) := by
  have h := edgeRad_mem (s := (z.2.2 : ℝ)) z.2.2.2
  refine discPoint_of_le ?_
  rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg (le_trans (by norm_num) h.1.le)]
  exact h.2

theorem norm_edgePoint (z : HandleSphere k × Torus n × ℝ≥0) :
    ‖((edgePoint z).1 : EuclideanSpace ℝ (Fin k))‖ = edgeRad (z.2.2 : ℝ) := by
  have h := edgeRad_mem (s := (z.2.2 : ℝ)) z.2.2.2
  rw [coe_edgePoint, norm_smul, norm_coe_sphere, mul_one,
    Real.norm_of_nonneg (le_trans (by norm_num) h.1.le)]

theorem continuous_edgePoint : Continuous (edgePoint (k := k) (n := n)) := by
  have h : Continuous fun z : HandleSphere k × Torus n × ℝ≥0 => edgeRad (z.2.2 : ℝ) :=
    continuous_edgeRad (NNReal.continuous_coe.comp (continuous_snd.comp continuous_snd))
      fun z => z.2.2.2
  exact (continuous_discPoint.comp (h.smul (continuous_subtype_val.comp continuous_fst))).prodMk
    (continuous_fst.comp continuous_snd)

def edgeLift (z : HandleSphere k × Torus n × ℝ≥0) : outerTarget k n (3 / 4) :=
  ⟨edgePoint z, show 3 / 4 < ‖((edgePoint z).1 : EuclideanSpace ℝ (Fin k))‖ by
    rw [norm_edgePoint]
    exact (edgeRad_mem z.2.2.2).1⟩

theorem norm_pos_outer (q : outerTarget k n (3 / 4)) :
    0 < ‖(q.1.1 : EuclideanSpace ℝ (Fin k))‖ :=
  lt_trans (by norm_num : (0 : ℝ) < 3 / 4) q.2

def edgeInv (q : outerTarget k n (3 / 4)) : HandleSphere k × Torus n × ℝ≥0 :=
  (⟨‖(q.1.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (q.1.1 : EuclideanSpace ℝ (Fin k)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_pos_outer q).ne']⟩, q.1.2,
    ⟨edgeTime ‖(q.1.1 : EuclideanSpace ℝ (Fin k))‖,
      edgeTime_nonneg q.2 (norm_coe_disc_le _)⟩)

theorem continuous_edgeInv : Continuous (edgeInv (k := k) (n := n)) := by
  have hnc : Continuous fun q : outerTarget k n (3 / 4) =>
      ‖(q.1.1 : EuclideanSpace ℝ (Fin k))‖ :=
    continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have h₁ : Continuous fun q : outerTarget k n (3 / 4) =>
      ‖(q.1.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (q.1.1 : EuclideanSpace ℝ (Fin k)) :=
    (hnc.inv₀ fun q => (norm_pos_outer q).ne').smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have h₂ : Continuous fun q : outerTarget k n (3 / 4) =>
      edgeTime ‖(q.1.1 : EuclideanSpace ℝ (Fin k))‖ := continuous_edgeTime hnc fun q => q.2
  exact (h₁.subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).prodMk (h₂.subtype_mk _))

theorem edgeInv_edgeLift (z : HandleSphere k × Torus n × ℝ≥0) : edgeInv (edgeLift z) = z := by
  have hn : ‖((edgeLift z).1.1 : EuclideanSpace ℝ (Fin k))‖ = edgeRad (z.2.2 : ℝ) :=
    norm_edgePoint z
  have hr := edgeRad_mem (s := (z.2.2 : ℝ)) z.2.2.2
  refine Prod.ext (Subtype.ext ?_) (Prod.ext rfl (NNReal.eq ?_))
  · have h₁ : ((edgeLift z).1.1 : EuclideanSpace ℝ (Fin k)) =
        edgeRad (z.2.2 : ℝ) • (z.1 : EuclideanSpace ℝ (Fin k)) := coe_edgePoint z
    have h₂ : ((edgeInv (edgeLift z)).1 : EuclideanSpace ℝ (Fin k)) =
        ‖((edgeLift z).1.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ •
          ((edgeLift z).1.1 : EuclideanSpace ℝ (Fin k)) := rfl
    rw [h₂, hn, h₁]
    exact inv_smul_smul₀ (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hr.1).ne' _
  · have h₂ : ((edgeInv (edgeLift z)).2.2 : ℝ) =
        edgeTime ‖((edgeLift z).1.1 : EuclideanSpace ℝ (Fin k))‖ := rfl
    rw [h₂, hn]
    exact edgeTime_edgeRad z.2.2.2

theorem edgeLift_edgeInv (q : outerTarget k n (3 / 4)) : edgeLift (edgeInv q) = q := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  have h₁ : ((edgeLift (edgeInv q)).1.1 : EuclideanSpace ℝ (Fin k)) =
      edgeRad ((edgeInv q).2.2 : ℝ) • ((edgeInv q).1 : EuclideanSpace ℝ (Fin k)) :=
    coe_edgePoint _
  have h₂ : ((edgeInv q).2.2 : ℝ) = edgeTime ‖(q.1.1 : EuclideanSpace ℝ (Fin k))‖ := rfl
  have h₃ : ((edgeInv q).1 : EuclideanSpace ℝ (Fin k)) =
      ‖(q.1.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (q.1.1 : EuclideanSpace ℝ (Fin k)) := rfl
  rw [h₁, h₂, h₃, edgeRad_edgeTime q.2]
  exact smul_inv_smul₀ (norm_pos_outer q).ne' _

def edgeHomeomorph : HandleSphere k × Torus n × ℝ≥0 ≃ₜ outerTarget k n (3 / 4) where
  toFun := edgeLift
  invFun := edgeInv
  left_inv := edgeInv_edgeLift
  right_inv := edgeLift_edgeInv
  continuous_toFun := continuous_edgePoint.subtype_mk _
  continuous_invFun := continuous_edgeInv

theorem isOpenEmbedding_edgePoint : IsOpenEmbedding (edgePoint (k := k) (n := n)) :=
  (isOpen_outerTarget k n (3 / 4)).isOpenEmbedding_subtypeVal.comp edgeHomeomorph.isOpenEmbedding

end Novikov.WallSurgery.Tori
