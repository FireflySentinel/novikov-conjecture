module

public import Novikov.PathDifferentialTime
public import Novikov.ChartFaceDifferential
public import Novikov.PathCutoffIBP
public import Novikov.PathGeneralConvergence

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Set MeasureTheory IntegratedWords
open scoped NNReal ContDiff Topology

variable {G : Type*} [Group G]

theorem actual_contextMultiplierIBP_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p q : List (ExpandedOperator G)) (s : Side) (k : IntervalKind) (hk : k = .K ∨ k = .L)
    (φ : ℝ→ℝ) (hφ : ContDiffOn ℝ ∞ φ (Ici 0)) (T : ℝ) (hT : 0≤T)
    (hSup : ∀ t>T,φ t=0) (x y : ChartTestValue G) :
    (∫ t in Ici (0:ℝ), φ t * contextTimeDerivativeValue (R.connection τ) p q s k (Real.toNNReal t) x y) =
      -(φ 0 * (if k=.K then expandedPairValue (R.connection τ) (p++q) x y
        ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ else 0)) -
      ∫ t in Ici (0:ℝ), derivWithin φ (Ici 0) t * contextRealIntervalValue (R.connection τ) p q s k t x y
         ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let F := fun t=>contextRealIntervalValue C p q s k t x y f g
  let B := T+1
  have hB : 0<B := by unfold B; linarith
  have hTB : T<B := by unfold B; linarith
  have hF : ContDiff ℝ ∞ F := contextRealIntervalValue_smooth C p q s k x y f g
  have hdφtail (t : ℝ) (ht : B<t) : derivWithin φ (Ici 0) t=0 := by
    have he : φ =ᶠ[𝓝 t] fun _=>0 := by
      filter_upwards [Ioi_mem_nhds (hTB.trans ht)] with r hr
      exact hSup r hr
    have hw : φ =ᶠ[𝓝[Ici 0] t] fun _=>0 := he.filter_mono nhdsWithin_le_nhds
    rw [hw.derivWithin_eq (hSup t (hTB.trans ht))]
    simp
  have hIBP := halfLine_integration_by_parts φ F B hB (hφ.of_le (by simp))
      (hF.of_le (by simp)) (hSup B hTB) (fun t ht=>hSup t (hTB.trans ht)) hdφtail
  have hActual : (∫ t in Ici (0:ℝ), φ t • deriv F t) =
       ∫ t in Ici (0:ℝ), φ t*contextTimeDerivativeValue C p q s k (Real.toNNReal t) x y := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    have he := actual_contextTimeDerivative_all C p q s k hk (Real.toNNReal t) x y f g
    rw [Real.coe_toNNReal _ ht] at he
    change HasDerivAt F _ t at he
    change φ t • deriv F t = _
    rw [he.deriv]
    rfl
  rw [hActual] at hIBP
  have hzero : F 0 = if k = .K then expandedPairValue C (p++q) x y f g else 0 := by
    have he := contextRealIntervalValue_eq C p q s k hk (0:ℝ≥0) x y f g
    change F 0 = _ at he
    rw [he]
    rcases hk with rfl|rfl
    · rw [ite_eq_left rfl,actual_contextK_zero_all R τ s p q x y]
      simp [smoothContextPairValue,expandedPairValue,C,f,g]
    · simp only [reduceCtorEq,ite_false]
      exact actual_contextL_zero C p q s x y f g
  rw [hzero] at hIBP
  simpa only [smul_eq_mul,F,C,f,g] using hIBP

end Novikov.PathCalculus
