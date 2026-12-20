module

public import Novikov.PathProductDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function MeasureTheory
open scoped ContDiff BigOperators

theorem form_coordinate_derivs_smooth (l : List ℤ) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) :
    Gr.CD ∞ (formCoordinateDerivs l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd (by simp) i

theorem formCoordinateDerivs_timeIntegral (j : ℤ) (l : List ℤ) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) :
    ∃ r : List ℤ, r.length≤l.length ∧
      (formCoordinateDerivs l (timeIntegral j f) = timeIntegral j (formCoordinateDerivs r f) ∨
       formCoordinateDerivs l (timeIntegral j f) = formCoordinateDerivs r f) := by
  induction l with
  | nil => exact ⟨[],le_rfl,Or.inl rfl⟩
  | cons i l ih =>
    obtain ⟨r,hr,h|h⟩ := ih
    · rw [formCoordinateDerivs,h]
      by_cases hi : i=j
      · subst i
        exact ⟨r,by simp [Nat.le_succ_of_le hr],Or.inr (funext (pd_timeIntegral_time j ((form_coordinate_derivs_smooth r f hf).of_le (by simp))))⟩
      · refine ⟨i::r,by simpa using hr,Or.inl ?_⟩
        exact funext (pd_timeIntegral_other j hi ((form_coordinate_derivs_smooth r f hf).of_le (by simp)))
    · exact ⟨i::r,by simpa using hr,Or.inr (by rw [formCoordinateDerivs,h]; rfl)⟩

theorem formCoordinateDerivs_timeIntegral_bound (j : ℤ) (l : List ℤ) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f)
    (v : ℤ→ℝ) (hv : 0≤v j) (T B : ℝ) (hT : v j≤T) (hB : 0≤B)
    (h : ∀ r : List ℤ, r.length≤l.length → ∀ t∈Set.Icc 0 (v j), |formCoordinateDerivs r f (update v j t)|≤B) :
    |formCoordinateDerivs l (timeIntegral j f) v|≤B*max 1 T := by
  obtain ⟨r,hr,he|he⟩ := formCoordinateDerivs_timeIntegral j l f hf
  · rw [he]
    let g := formCoordinateDerivs r f
    unfold timeIntegral
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=v j) (C:=B)
      (f:=fun t=>g (update v j t)) (by
        intro t ht
        rw [Set.uIoc_of_le hv] at ht
        exact Real.norm_eq_abs _ ▸ h r hr t ⟨ht.1.le,ht.2⟩)
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hv] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hT.trans (le_max_right _ _)) hB)
  · rw [he]
    have hh := h r hr (v j) ⟨hv,le_rfl⟩
    rw [update_eq_self] at hh
    exact hh.trans (le_mul_of_one_le_right hB (le_max_left _ _))

end Novikov.PathCalculus
