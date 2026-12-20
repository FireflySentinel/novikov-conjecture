module

public import Novikov.TerminalMeasurable
public import Novikov.BumpWedge

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling MeasureTheory Function Set Filter IntegratedWords
open scoped Classical ContDiff

theorem aemeasurable_of_cover {X J : Type*} [MeasurableSpace X] [Countable J]
    {μ : Measure X} (f : X → ℝ) (U : J → Set X) (g : J → X → ℝ)
    (hU : ∀ j, MeasurableSet (U j)) (hg : ∀ j, Measurable (g j))
    (h : ∀ᵐ x ∂μ, (f x ≠ 0 → ∃ j, x ∈ U j) ∧ ∀ j, x ∈ U j → f x = g j x) :
    AEMeasurable f μ := by
  apply NullMeasurable.aemeasurable
  intro S hS
  have h₀ : MeasurableSet ((⋃ j, U j)ᶜ ∩ (fun _ : X => (0 : ℝ)) ⁻¹' S) :=
    (MeasurableSet.iUnion hU).compl.inter (measurable_const hS)
  have h₁ : MeasurableSet (⋃ j, U j ∩ (g j ⁻¹' S)) :=
    MeasurableSet.iUnion fun j => (hU j).inter (hg j hS)
  refine (h₀.union h₁).nullMeasurableSet.congr ?_
  filter_upwards [h] with x hx
  apply propext
  simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_preimage]
  constructor
  · rintro (⟨hn,hs⟩|⟨j,hj,hs⟩)
    · rwa [of_not_not (mt hx.1 hn)]
    · rwa [hx.2 j hj]
  · intro hs
    by_cases hu : ∃ j, x ∈ U j
    · obtain ⟨j,hj⟩ := hu
      exact Or.inr ⟨j,hj,by rwa [← hx.2 j hj]⟩
    · exact Or.inl ⟨hu,by rwa [← of_not_not (mt hx.1 hu)]⟩

variable {G : Type*} [Group G] {m : ℕ}
    (q : IntegratedWord m) (g : Fin (m+1) → G) (t : Side)
    (C : ChartConnection G) (i : RowIndex G)

def testValue (F : TestForm G) (u : Times m) : ℝ :=
  let w := expandedParamWord q.word g
  wordSign q 0 g t * match t with
    | .x => i.eval (evaluateParamFirst C w u F.charts)
    | .y => i.eval (evaluateParamSecond C w u F.charts)

theorem testValue_continuous (F : TestForm G) : Continuous (testValue q g t C i F) := by
  let w := expandedParamWord q.word g
  have h := expandedParamWord_smooth q.word g
  cases t with
  | x =>
    have h₁ := evaluateParamFirst_smooth C w h (JointChartSmooth.fixed F.smooth)
    exact continuous_const.mul ((h₁ i.1.1 i.chart.labels i.monomial).parameter
      (cutCoordinates i.chart.cuts)).continuous
  | y =>
    have h₂ := evaluateParamSecond_smooth C w h (JointChartSmooth.fixed F.smooth)
    exact continuous_const.mul ((h₂ i.1.1 i.chart.labels i.monomial).parameter
      (cutCoordinates i.chart.cuts)).continuous

theorem testValue_eq (F : TestForm G) (hC : Invariant C) (hq : NormalWord q.word)
    (u : Times m) (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u) :
    testValue q g t C i F u = i.eval ((kernelSide q u g hu ht t).operator C F.charts) := by
  have h := signed_word_eval g hu ht t hq hC i F
  have hs : wordSign q u g t * wordSign q u g t = 1 := by unfold wordSign; split <;> norm_num
  have hw := expandedParamWord_nonneg q.word g u hu
  rw [testValue.eq_def,wordSign_constant q g t 0 u]
  cases t with
  | x =>
    dsimp only
    rw [evaluateParamFirst_eq C _ _ hw,expandedParamWord_specialize]
    rw [expandedSide,run_first,smoothFirstWord_eval] at h
    rw [h,← mul_assoc,hs,one_mul]
  | y =>
    dsimp only
    rw [evaluateParamSecond_eq C _ _ hw,expandedParamWord_specialize]
    rw [expandedSide,run_second,smoothSecondWord_eval] at h
    rw [h,← mul_assoc,hs,one_mul]

variable (w : SmoothedWord G) (I : Finset ℤ) (f : RowIndex G → ℝ)

def monomialTerm : ℝ :=
  ∑ J : w.Monomial, if (w.output J).monomial = I then w.rowCoefficient C i J * f (w.output J) else 0

theorem monomialTerm_eq (J : w.Monomial) (h : (w.output J).monomial = I) :
    monomialTerm C i w I f = w.rowCoefficient C i J * f (w.output J) := by
  unfold monomialTerm
  rw [Finset.sum_eq_single J,ite_eq_left h]
  · intro K _ he
    exact ite_eq_right fun hK => he (w.output_injective (RowIndex.ext
      ((w.output_path K).trans (w.output_path J).symm) (hK.trans h.symm)))
  · simp

theorem monomialTerm_support (h : monomialTerm C i w I f ≠ 0) :
    ∃ j : SelectorIndex G, w.path ∈ selectorPaths j ∧ j.1.2.2.map (axisIndex j.1.1) = I := by
  by_contra! hn
  apply h
  refine Finset.sum_eq_zero fun J _ => ite_eq_right fun he => ?_
  obtain ⟨j,hj,hv⟩ := exists_selector (w.output J)
  have hm := (selectorMonomial j _ hj).mp hv
  rw [w.output_path] at hj
  exact hn j hj (hm.symm.trans he)

theorem monomialTerm_select (hw : w.valid)
    (j : SelectorIndex G) (hj : w.path ∈ selectorPaths j)
    (hI : j.1.2.2.map (axisIndex j.1.1) = I) (e : Path G × Finset ℤ → ℝ)
    (he : ∀ k : RowIndex G, e (k.path,k.monomial) =
      f k / differentialProduct (selectorTests j) k) :
    monomialTerm C i w I f =
      i.eval (w.operator C (bumpWedgeTest (selectorTests j)).charts) * e (w.path,I) := by
  rw [w.evaluate C i _ hw,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J _
  rw [bumpWedgeTest_eval]
  have hs := selectorMonomial j (w.output J) (by rwa [w.output_path])
  rw [hI] at hs
  by_cases h : (w.output J).monomial = I
  · rw [ite_eq_left h,← h,← w.output_path J,he,mul_assoc,mul_div_cancel₀ _ (hs.mpr h)]
  · rw [ite_eq_right h,not_ne_iff.mp (mt hs.mp h),mul_zero,zero_mul]

end Novikov.PathCalculus
