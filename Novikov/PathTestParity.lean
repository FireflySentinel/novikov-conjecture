module

public import Novikov.PathLinear

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped BigOperators

variable {G : Type*} [Group G]

theorem evaluateDifferentialForm_parity {n k : ℕ} (f : Gr ℝ)
    (v : Fin k → Fin n → ℝ) :
    evaluateDifferentialForm (Gr.bar f) v = (-1 : ℤ)^k • evaluateDifferentialForm f v := by
  unfold evaluateDifferentialForm
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs with h
  · simp only [Gr.bar_apply,h,zsmul_eq_mul]
    ring
  · exact (smul_zero _).symm

omit [Group G] in
theorem chartCompatibleOn_parity {a b : ℝ} {f : ChartFamily G} (h : chartCompatibleOn a b f) :
    chartCompatibleOn a b (parityOperator f) := by
  intro r p q U hU hv he z hz k v
  simp only [ChartPlot.pullbackValue,parityOperator_def,evaluateDifferentialForm_parity]
  exact congrArg ((-1:ℤ)^k • ·) (h r p q U hU hv he z hz k v)

theorem formCoordinateDerivs_sign (l : List ℤ) (a : ℤ) (f : (ℤ → ℝ) → ℝ) (v : ℤ → ℝ) :
    formCoordinateDerivs l (fun w => a • f w) v = a • formCoordinateDerivs l f v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    unfold formCoordinateDerivs Gr.pd
    simp_rw [ih,zsmul_eq_mul]
    exact deriv_const_mul_field _

def TestForm.parity (f : TestForm G) : TestForm G where
  charts := parityOperator f.charts
  smooth := fun n labels => (f.smooth n labels).bar
  finiteAxes := by
    intro n labels v I h
    simp only [parityOperator_def,Gr.bar_apply,f.finiteAxes _ _ _ _ h,smul_zero]
  finiteDependence := by
    intro n labels v w h
    exact congrArg Gr.bar (f.finiteDependence n labels v w h)
  degree := by
    obtain ⟨d,hd⟩ := f.degree
    exact ⟨d,fun n labels v I h => by simp only [parityOperator_def,Gr.bar_apply,hd _ _ _ _ h,smul_zero]⟩
  compatible := chartCompatibleOn_parity f.compatible
  leftLocal := by
    obtain ⟨e,he,he',h⟩ := f.leftLocal
    exact ⟨e,he,he',chartCompatibleOn_parity h⟩
  coordinateBound := by
    intro j
    obtain ⟨C,hC,h⟩ := f.coordinateBound j
    refine ⟨C,hC,fun n labels v hv I l hl => ?_⟩
    simp only [parityOperator_def,Gr.bar_apply,formCoordinateDerivs_sign,abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul]
    exact h n labels v hv I l hl

def ChartTestValue.parity (x : ChartTestValue G) : ChartTestValue G :=
  {x with form := x.form.parity}

end Novikov.PathCalculus
