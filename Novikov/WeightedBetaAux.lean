module

public import Novikov.Curvature.ConnectionContinuity
public import Novikov.PathTraceAbsolute
public import Novikov.PathFactorEstimates
public import Novikov.PathFullMotionBound

@[expose] public section

open MeasureTheory Set Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov.CurvatureParameters

noncomputable section

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem absoluteOmega_coefficient_continuous_raw (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : Set.Icc (0:ℝ) 1) (I : Finset ℤ) :
    Continuous (fun s : ℝ=>Gr.d ((p.connection τ).form d b) (fun i=>cutCoordinates v i-s) I) := by
  let F := Gr.d ((p.connection τ).form d b)
  have hF : Gr.GCD ∞ F := Gr.GCD.d (fun J=>p.form_coefficient_smooth τ d b J) (by simp)
  have hcut : Continuous (fun z : Fin d→ℝ=>F (cutCoordinates z) I) := by
    simpa only [formCoordinateDerivs] using (formCoordinateDerivs_cut_smooth [] _ (hF I)).continuous
  have hshift : Continuous (fun s : ℝ=>fun i : Fin d=>v i-s) :=
    continuous_pi fun i=>continuous_const.sub continuous_id
  have he (s : ℝ) : F (fun i=>cutCoordinates v i-s) =
      F (cutCoordinates (fun i=>v i-s)) := by
    apply chartFiniteDependence_d (p.connection_finiteDependence τ) d b
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    let j : Fin d := ⟨i.toNat,by omega⟩
    have hj : (j.val:ℤ)=i := by dsimp [j]; omega
    rw [← hj,cutCoordinates_axis,cutCoordinates_axis]
  change Continuous (fun s : ℝ=>F (fun i=>cutCoordinates v i-s) I)
  simp_rw [he]
  exact hcut.comp hshift

theorem absoluteBeta_continuous_raw (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : Set.Icc (0:ℝ) 1) (i : ℤ) :
    Continuous (fun s : ℝ=> -(Gr.interior (chartAxes d)
      (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {i}) := by
  simp only [Gr.interior_apply,Gr.sum_apply]
  apply Continuous.neg
  apply continuous_finsetSum
  intro j hj
  simp only [Gr.ins_apply]
  by_cases h : j∈({i} : Finset ℤ)
  · simp only [h,ite_true]
    exact continuous_const
  · simp only [h,ite_false,zsmul_eq_mul]
    exact continuous_const.mul (p.absoluteOmega_coefficient_continuous_raw b v τ _)

theorem absoluteIntegratedBeta_support_raw (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : Set.Icc (0:ℝ) 1) (a c : ℝ) :
    supportedOn (chartAxes d) (Gr.oneForm fun i=>∫ s in a..c,
      -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {i}) := by
  intro I hI
  by_cases hcard : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hcard
    have hzero (s : ℝ) :
        (Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {i}=0 :=
      supportedOn_interior (chartFiniteAxes_d (p.connection_finiteAxes τ) (p.connection_finiteDependence τ) d b _) _ _ hI
    simp [hzero]
  · exact Gr.oneForm_of_card_ne _ hcard

theorem absoluteIntegratedBeta_contraction_zero_raw (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : Set.Icc (0:ℝ) 1) (a c : ℝ) :
    Gr.interior (chartAxes d) (Gr.oneForm fun i=>∫ s in a..c,
      -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {i})=0 := by
  let F (s : ℝ) := Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s)
  let β (s : ℝ) (i : ℤ) := -(Gr.interior (chartAxes d) (F s)) {i}
  have hsum (s : ℝ) : ∑ i∈chartAxes d,β s i=0 := by
    have hΩ : PathCalculus.FormDegree 2 (F s) :=
      PathCalculus.FormDegree.d (fun w=>PathCalculus.FormDegree.oneForm ((p.connection τ).coeff d b w)) _
    have hβ : PathCalculus.FormDegree 1 (-Gr.interior (chartAxes d) (F s)) := by
      simpa using (hΩ.interior (chartAxes d)).neg
    have he : -(Gr.interior (chartAxes d) (F s))=Gr.oneForm (β s) := hβ.oneForm_repr
    have hz := congrArg (Gr.interior (chartAxes d)) he
    rw [map_neg,interior_square,neg_zero,Gr.interior_oneForm] at hz
    have hz' := congrArg (fun f : Gr ℝ=>f ∅) hz
    simpa [Gr.scalar_apply] using hz'.symm
  change Gr.interior (chartAxes d) (Gr.oneForm fun i=>∫ s in a..c,β s i)=0
  rw [Gr.interior_oneForm,← intervalIntegral.integral_finsetSum]
  · simp [hsum]
    ext I
    simp [Gr.scalar_apply]
  · intro i hi
    exact (p.absoluteBeta_continuous_raw b v τ i).intervalIntegrable a c

end

end Novikov.CurvatureParameters
