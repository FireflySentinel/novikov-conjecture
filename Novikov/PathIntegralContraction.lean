module

public import Novikov.PathFullMotionBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function MeasureTheory
open scoped BigOperators ContDiff NNReal

theorem integrateForm_interior (S : Finset ℤ) (j : ℤ) (f : LocalForm) (hf : Gr.GCD 0 f) (v : ℤ→ℝ) :
    Gr.interior S (integrateForm j f v) = integrateForm j (fun w => Gr.interior S (f w)) v := by
  ext I
  rw [Gr.interior_apply,Gr.sum_apply]
  change (∑ i ∈ S, Gr.ins i (integrateForm j f v) I) =
    timeIntegral j (fun w => Gr.interior S (f w) I) v
  have he (w : ℤ→ℝ) : Gr.interior S (f w) I = ∑ i ∈ S, Gr.ins i (f w) I := by
    rw [Gr.interior_apply,Gr.sum_apply]
  simp_rw [he]
  unfold timeIntegral
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Gr.ins_apply]
    by_cases h : i∈I
    · rw [ite_eq_left h]
      simp [Gr.ins_apply,h]
    · rw [ite_eq_right h]
      simp_rw [Gr.ins_apply,ite_eq_right h]
      change (-1:ℤ)^((insert i I).filter (· < i)).card • (∫ t in (0:ℝ)..v j, f (update v j t) (insert i I)) =
        ∫ t in (0:ℝ)..v j, (-1:ℤ)^((insert i I).filter (· < i)).card • f (update v j t) (insert i I)
      simp only [zsmul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
  · intro i hi
    have H := update_cont ((gcd_ins i hf) I) j v
    exact H.intervalIntegrable _ _

theorem chartAxes_succ (n : ℕ) : chartAxes (n+1) = insert (n:ℤ) (chartAxes n) := by
  ext i
  simp [chartAxes]

variable {G : Type*} [Group G]

theorem regular_curvatureIntegral_fullContraction_bound (R : RegularPathConnection G) :
    ∃ B : ℝ, 0 ≤ B  ∧  ∀ τ n labels (v : Fin n→ℝ), validCutCoordinates v →
    ∀ u : ℝ≥0, ∀ I,
      |Gr.interior (chartAxes n)
        (curvatureIntegral (n:ℤ)
          (pulledConnectionCoeff (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1)))
          (update (cutCoordinates v) (n:ℤ) (u:ℝ))) I|  ≤  B*(u:ℝ) := by
  obtain ⟨B,hB,h⟩ := regular_fullContractions_bound R
  refine ⟨B,hB,?_⟩
  intro τ n labels v hv u I
  let j : ℤ := n
  let a := (R.connection τ).coeff (n+1) (Fin.snoc labels 1)
  let Ω := Gr.d ((R.connection τ).form (n+1) (Fin.snoc labels 1))
  let w := update (cutCoordinates v) j (u:ℝ)
  have hΩ : Gr.GCD 0 Ω := (Gr.GCD.oneForm ((R.connection τ).smooth (n+1) (Fin.snoc labels 1))).d (by simp)
  have he : curvatureIntegral j (pulledConnectionCoeff (chartAxes n) j a) =
      integrateForm j (motionVertical (chartAxes n) j Ω) :=
    curvatureIntegral_motionVertical _ _ _ ((R.connection τ).smooth (n+1) (Fin.snoc labels 1))
  change |Gr.interior (chartAxes n) (curvatureIntegral j (pulledConnectionCoeff _ _ _) w) I| ≤ _
  rw [he,integrateForm_interior (chartAxes n) j _ (motion_vertical_smooth _ _ hΩ) w]
  change |timeIntegral j (fun z => Gr.interior (chartAxes n) (motionVertical (chartAxes n) j Ω z) I) w| ≤ _
  unfold timeIntegral
  rw [show w j=(u:ℝ) by simp [w]]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(u:ℝ)) (C:=B)
    (f := fun s => Gr.interior (chartAxes n) (motionVertical (chartAxes n) j Ω (update w j s)) I) (by
      intro s hs
      rw [Set.uIoc_of_le (NNReal.coe_nonneg u)] at hs
      let t : ℝ≥0 := ⟨s,hs.1.le⟩
      let p : Chart G n := ⟨labels,v,hv.1,hv.2⟩
      let p' := p.append 1 t
      have hcoord : moveCuts (chartAxes n) j (update w j s) = cutCoordinates p'.cuts := by
        unfold w j p'
        rw [update_idem]
        exact FullChart.coordinates_append p 1 t
      rw [Real.norm_eq_abs,interior_motionVertical _ _ (by simp [chartAxes,j]),hcoord,← chartAxes_succ]
      rw [Gr.omitAxis_apply]
      by_cases hI : j∈I
      · rw [ite_eq_left hI,abs_zero]; exact hB
      · rw [ite_eq_right hI,Gr.ins_apply,ite_eq_right hI,abs_zsmul]
        simp only [abs_pow,abs_neg,abs_one,one_pow,one_smul]
        exact (h τ (n+1) (Fin.snoc labels 1) p'.cuts ⟨p'.ordered,p'.nonpos⟩ (insert j I)).2)
  simpa [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg u)] using H

end Novikov.PathCalculus
