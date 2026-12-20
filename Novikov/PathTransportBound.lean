module

public import Novikov.PathTraceAbsolute
public import Novikov.PathTests

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function MeasureTheory
open scoped BigOperators NNReal

variable {G : Type*} [Group G]

theorem pulledConnectionCoeff_vertical (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ) :
    pulledConnectionCoeff S j c v j = motionVertical S j (fun w => Gr.oneForm (c w)) v ∅ := by
  rw [← vertical_motionPullback S j _ v]
  have he : motionPullback S j (fun w => Gr.oneForm (c w)) = fun w => Gr.oneForm (pulledConnectionCoeff S j c w) :=
    funext (motion_pullback_oneForm S j c)
  rw [he]
  unfold vertical
  simp [Gr.ins_apply,Finset.filter_singleton]

theorem regular_interval_bounds (R : RegularPathConnection G) :
    ∃ B : ℝ, 0 ≤ B  ∧  ∀ τ n labels (v : Fin n → ℝ), validCutCoordinates v →
      ∀ u : ℝ≥0,
        let c := pulledConnectionCoeff (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1))
        let w := update (cutCoordinates v) (n:ℤ) (u:ℝ)
        transportWeight (n:ℤ) c w  ≤  Real.exp (B * (u:ℝ))  ∧ 
        ∀ I, |curvatureIntegral (n:ℤ) c w I|  ≤  B * (u:ℝ) := by
  obtain ⟨B,hB,h⟩ := R.uniformMotionDerivs 0
  refine ⟨B,hB,?_⟩
  intro τ n labels v hv u
  let j : ℤ := n
  let a := (R.connection τ).coeff (n+1) (Fin.snoc labels 1)
  let c := pulledConnectionCoeff (chartAxes n) j a
  let w := update (cutCoordinates v) j (u:ℝ)
  change transportWeight j c w  ≤  _  ∧  _
  have hc (s : ℝ) (hs : 0 ≤ s) : |c (update (cutCoordinates v) j s) j|  ≤  B := by
    have H := h τ n labels v hv s hs ∅ [] rfl
    change |pulledConnectionCoeff (chartAxes n) j a (update (cutCoordinates v) j s) j|  ≤  B
    rw [pulledConnectionCoeff_vertical]
    change |motionVertical (chartAxes n) (n:ℤ) ((R.connection τ).form (n+1) (Fin.snoc labels 1)) (update (cutCoordinates v) (n:ℤ) s) ∅| ≤ B
    exact H.2.1
  refine ⟨?_,?_⟩
  · unfold transportWeight logarithmicTransport timeIntegral
    rw [Real.exp_le_exp,show w j = (u:ℝ) by simp [w]]
    have hb : ‖∫ t in (0:ℝ)..(u:ℝ), c (update w j t) j‖  ≤  B * (u:ℝ) := by
      have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (u:ℝ)) (C := B)
        (f := fun t => c (update w j t) j) (by
          intro t ht
          rw [Set.uIoc_of_le (NNReal.coe_nonneg u)] at ht
          simpa [w,Function.update_idem,Real.norm_eq_abs] using hc t ht.1.le)
      simpa [abs_of_nonneg (NNReal.coe_nonneg u)] using H
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
  · intro I
    rw [curvatureIntegral_motionVertical (chartAxes n) j a ((R.connection τ).smooth (n+1) (Fin.snoc labels 1))]
    change |timeIntegral j (fun z => motionVertical (chartAxes n) j (Gr.d (fun y => Gr.oneForm (a y))) z I) w|  ≤  _
    unfold timeIntegral
    rw [show w j = (u:ℝ) by simp [w]]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(u:ℝ)) (C:=B)
      (f := fun s => motionVertical (chartAxes n) j (Gr.d (fun y => Gr.oneForm (a y))) (update w j s) I) (by
        intro s hs
        rw [Set.uIoc_of_le (NNReal.coe_nonneg u)] at hs
        have H' := h τ n labels v hv s hs.1.le I [] rfl
        rw [Real.norm_eq_abs,show update w j s = update (cutCoordinates v) j s by simp [w,Function.update_idem]]
        change |motionVertical (chartAxes n) (n:ℤ) (Gr.d ((R.connection τ).form (n+1) (Fin.snoc labels 1))) (update (cutCoordinates v) (n:ℤ) s) I| ≤ B
        exact H'.2.2.2)
    simpa [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg u)] using H

def FullChart.transportStep (C : ChartConnection G) (c : FullChart G) : SingleLetter G → ℝ
  | .interval _ u => transportWeight c.1
      (pulledConnectionCoeff (chartAxes c.1) c.1 (C.coeff (c.1+1) (Fin.snoc c.2.labels 1)))
      (update (cutCoordinates c.2.cuts) c.1 (u:ℝ))
  | _ => 1

def FullChart.transportProduct (C : ChartConnection G) (c : FullChart G) : List (SingleLetter G) → ℝ
  | [] => 1
  | a::l => c.transportStep C a * (c.next a).transportProduct C l

theorem FullChart.transportStepCoeff_eq (C : ChartConnection G) (c : FullChart G) (a : SingleLetter G) :
    c.transportStepCoeff C.coeff a = c.transportStep C a := by
  cases a <;> rfl

theorem FullChart.transportProductCoeff_eq (C : ChartConnection G) (c : FullChart G) (l : List (SingleLetter G)) :
    c.transportProductCoeff C.coeff l = c.transportProduct C l := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    simp only [transportProductCoeff,transportProduct,transportStepCoeff_eq,ih]

theorem FullChart.transportStep_nonneg (C : ChartConnection G) (c : FullChart G) (a : SingleLetter G) :
    0 ≤ c.transportStep C a := by cases a  <;> simp [FullChart.transportStep,transportWeight,Real.exp_nonneg]

theorem FullChart.transportProduct_nonneg (C : ChartConnection G) (c : FullChart G) (l : List (SingleLetter G)) :
    0 ≤ c.transportProduct C l := by
  induction l generalizing c with
  | nil => simp [transportProduct]
  | cons a l ih => exact mul_nonneg (transportStep_nonneg C c a) (ih _)

theorem regular_transportProduct_bound (R : RegularPathConnection G) :
    ∃ B : ℝ, 0 ≤ B  ∧  ∀ τ (c : FullChart G) (l : List (SingleLetter G)),
      c.transportProduct (R.connection τ) l  ≤  Real.exp (B*elapsed l) := by
  obtain ⟨B,hB,h⟩ := regular_interval_bounds R
  refine ⟨B,hB,?_⟩
  intro τ c l
  induction l generalizing c with
  | nil => simp [FullChart.transportProduct,elapsed]
  | cons a l ih =>
    have hstep : c.transportStep (R.connection τ) a  ≤  Real.exp (B*a.duration) := by
      cases a with
      | translate g => simp [FullChart.transportStep,SingleLetter.duration]
      | curvature => simp [FullChart.transportStep,SingleLetter.duration]
      | interval k u =>
        exact (h τ c.1 c.2.labels c.2.cuts ⟨c.2.ordered,c.2.nonpos⟩ u).1
    calc
      _  ≤  Real.exp (B*a.duration) * Real.exp (B*elapsed l) :=
        mul_le_mul hstep (ih (c.next a)) (FullChart.transportProduct_nonneg _ _ _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; simp [elapsed,mul_add]

end Novikov.PathCalculus
