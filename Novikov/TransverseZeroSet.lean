module

public import Novikov.SectionTransversality
public import Novikov.ProjectionSmoothing
public import Novikov.RegularZeroSet
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Module MeasureTheory
open scoped ContDiff Topology

namespace Novikov

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n k : ℕ}

theorem exists_transverse_regularSection (hE : finrank ℝ E = n + k) (U : Set E) (hU : IsOpen U)
    (P : E → V →L[ℝ] V) (v : E → V) (hP : ContinuousOn P U) (hv : ContinuousOn v U)
    (hPP : ∀ x ∈ U, P x * P x = P x) (hPn : ∀ x ∈ U, ‖P x‖ ≤ 1)
    (hrank : ∀ x ∈ U, finrank ℝ (LinearMap.range (P x : V →ₗ[ℝ] V)) = k)
    (hPv : ∀ x ∈ U, P x (v x) = v x) (hvn : ∀ x ∈ U, ‖v x‖ ≤ 1)
    (C₁ C₂ W : Set E) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hW : IsOpen W)
    (hC : C₁ ⊆ interior C₂) (hCW : C₂ ⊆ W)
    (hPW : ContDiffOn ℝ ∞ P (W ∩ U)) (hvW : ContDiffOn ℝ ∞ v (W ∩ U))
    (hreg : ∀ x ∈ C₁ ∩ U, P x (v x) = 0 → ∀ y, P x y = y →
      ∃ h, fderiv ℝ (fun z => P z (v z)) x h = y) :
    ∃ S : RegularSection E V n k, S.domain = U ∧ (∀ z : S.ZeroSet, ‖v z.1‖ < 1 / 2) ∧
      EqOn S.projection P (C₂ ∩ U) ∧ EqOn S.vector v (C₁ ∩ U) ∧
      ∀ x ∈ U, ‖S.projection x - P x‖ < 1 := by
  obtain ⟨P', v', hP', hv', hPP', hPv', hPc, hvc, hrank', hPe, hve⟩ :=
    exists_smooth_projectionSection U hU P v hP hv hPP hPn hPv hvn C₂ W hC₂ hW hCW hPW hvW
      (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨ρ, hρs, hρc, hρr⟩ := hC₁.isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hρ0 (x : E) : 0 ≤ ρ x := (hρr ⟨x, rfl⟩).1
  have hρ1 (x : E) : ρ x ≤ 1 := (hρr ⟨x, rfl⟩).2
  have hρz {x : E} (hx : x ∈ C₁) : ρ x = 0 := by
    by_contra h
    have h' : x ∈ C₁ᶜ := hρs ▸ mem_support.mpr h
    exact h' hx
  have hρmem {x : E} (hx : ρ x = 0) : x ∈ C₁ := by
    by_contra h
    have h' : x ∈ support ρ := by rwa [hρs]
    exact h' hx
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  have hreg' : ∀ x ∈ U, ρ x = 0 → P' x (v' x) = 0 → ∀ y, P' x y = y →
      ∃ h, fderiv ℝ (fun z => P' z (v' z)) x h = y := by
    intro x hx h0 hz y hy
    have hx₁ := hρmem h0
    have hx₂ : x ∈ C₂ := interior_subset (hC hx₁)
    have he : (fun z => P' z (v' z)) =ᶠ[𝓝 x] fun z => P z (v z) := by
      filter_upwards [isOpen_interior.mem_nhds (hC hx₁), hU.mem_nhds hx] with z hz hzU
      have hz₂ : z ∈ C₂ ∩ U := ⟨interior_subset (s := C₂) hz, hzU⟩
      rw [hPe hz₂, hve hz₂]
    rw [he.fderiv_eq]
    rw [hPe ⟨hx₂, hx⟩] at hz hy
    rw [hve ⟨hx₂, hx⟩] at hz
    exact hreg x ⟨hx₁, hx⟩ hz y hy
  have hae := ae_regular_weightedProjectionSection μ U hU P' v' ρ hP' hv' hρc.contDiffOn
    (fun x _ => hρ0 x) hPP' hreg'
  obtain ⟨s, hs, hsn⟩ : ∃ s : V, (∀ x ∈ U, P' x (v' x + ρ x • s) = 0 → ∀ y, P' x y = y →
      ∃ h, fderiv ℝ (fun z => P' z (v' z + ρ z • s)) x h = y) ∧ ‖s‖ < 1 / 16 := by
    by_contra h
    push Not at h
    have h₁ : μ (Metric.ball (0 : V) (1 / 16)) = 0 := by
      refine measure_mono_null (fun s hs => ?_) (ae_iff.mp hae)
      exact fun hreg => absurd (mem_ball_zero_iff.mp hs) (not_lt.mpr (h s hreg))
    exact (Metric.measure_ball_pos μ (0 : V) (by norm_num : (0 : ℝ) < 1 / 16)).ne' h₁
  have hPn' (x) (hx : x ∈ U) : ‖P' x‖ ≤ 2 := by
    have h := norm_le_norm_add_norm_sub' (P' x) (P x)
    linarith [hPn x hx, hPc x hx]
  have hsmall (x) (hx : x ∈ U) (hz : P' x (v' x + ρ x • s) = 0) : ‖v x‖ < 1 / 2 := by
    have h₁ : v' x = -(P' x (ρ x • s)) := by
      rw [map_add, hPv' x hx] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have h₀ : ‖ρ x • s‖ ≤ ‖s‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hρ0 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 x)
    have h₂ : ‖v' x‖ ≤ 2 * ‖s‖ := by
      rw [h₁, norm_neg]
      exact ((P' x).le_opNorm _).trans
        (mul_le_mul (hPn' x hx) h₀ (norm_nonneg _) zero_le_two)
    have h₃ := norm_le_norm_add_norm_sub' (v x) (v' x)
    rw [norm_sub_rev] at h₃
    linarith [hvc x hx]
  let S : RegularSection E V n k :=
    { domain := U
      isOpen_domain := hU
      projection := P'
      vector := fun x => v' x + ρ x • s
      contDiffOn_projection := hP'
      contDiffOn_vector := hv'.add (hρc.contDiffOn.smul contDiffOn_const)
      projection_idem := hPP'
      finrank_range := fun x hx => (hrank' x hx).trans (hrank x hx)
      finrank_domain := hE
      regular := hs }
  refine ⟨S, rfl, fun z => hsmall z.1 z.2.1 z.2.2, hPe, fun x hx => ?_,
    fun x hx => lt_trans (hPc x hx) (by norm_num)⟩
  change v' x + ρ x • s = v x
  rw [hρz hx.1, zero_smul, add_zero]
  exact hve ⟨interior_subset (hC hx.1), hx.2⟩

end Novikov
