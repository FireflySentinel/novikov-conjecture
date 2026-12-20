module

public import Novikov.PathDerivativeProductBound
public import Novikov.PathFixedn

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

theorem gpd_evaluation_other {i j : ℤ} (h : i ≠ j) (u : ℝ) (f : LocalForm) :
    Gr.gpd i (evalAtTime j u f) = evalAtTime j u (Gr.gpd i f) := by
  funext v; ext I
  simp only [Gr.gpd_apply,evalAtTime,Gr.pd,update_of_ne h]
  congr 1
  funext t
  rw [update_comm h]

theorem gpd_ins_eq (i j : ℤ) (f : LocalForm) :
    Gr.gpd i (fun v=>Gr.ins j (f v)) = fun v=>Gr.ins j (Gr.gpd i f v) := by
  funext v; ext I
  simp only [Gr.gpd_apply,Gr.ins_apply]
  by_cases h : j∈I
  · simp [h,Gr.pd_const]
  · simp only [h,ite_false,zsmul_eq_mul]
    unfold Gr.pd
    rw [deriv_const_mul_field]

theorem gpd_axisExtraction (e : AxisExtraction) (i : ℤ) (hi : i ≠ e.axis) (f : LocalForm) :
    Gr.gpd i (e.apply f) = e.apply (Gr.gpd i f) := by
  cases he : e.vertical
  · have he' : e.apply f = horizontal e.axis (evalAtTime e.axis e.time f) := by funext v; simp [AxisExtraction.apply,he,horizontal,evalAtTime]
    rw [he']
    funext v
    rw [gpd_horizontal,gpd_evaluation_other hi]
    simp [AxisExtraction.apply,he,evalAtTime]
  · have he' : e.apply f = fun v=>Gr.ins e.axis (evalAtTime e.axis e.time f v) := by funext v; simp [AxisExtraction.apply,he,evalAtTime]
    rw [he',gpd_ins_eq,gpd_evaluation_other hi]
    funext v
    simp [AxisExtraction.apply,he,evalAtTime]

theorem gpd_extractList (l : List AxisExtraction) (i : ℤ) (hi : ∀ e∈l,i ≠ e.axis) (f : LocalForm) :
    Gr.gpd i (extractList l f) = extractList l (Gr.gpd i f) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change Gr.gpd i (e.apply (extractList l f))=e.apply (extractList l (Gr.gpd i f))
    rw [gpd_axisExtraction e i (hi e (by simp)),ih (fun a ha=>hi a (by simp [ha]))]

theorem localDerivs_extractList (r : List ℤ) (l : List AxisExtraction) (h : ∀ i∈r, ∀ e∈l,i ≠ e.axis) (f : LocalForm) :
    localDerivs r (extractList l f) = extractList l (localDerivs r f) := by
  induction r with
  | nil => rfl
  | cons i r ih => rw [localDerivs,ih (fun j hj=>h j (by simp [hj])),gpd_extractList l i (h i (by simp))]; rfl

end Novikov.PathCalculus
