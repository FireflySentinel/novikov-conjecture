module

public import Novikov.SelectedCoefficient

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling MeasureTheory Function Set Filter IntegratedWords
open scoped Classical

variable {G : Type*} [Group G] [Countable G] {m : ℕ}
    (q : IntegratedWord m) (g : Fin (m+1) → G) (t : Side)
    (C : ChartConnection G) (i : RowIndex G)

def longTimes (u : Times m) :=
  u ∈ orthant m ∧ ∀ s, 2 ≤ IntegratedWords.sideTime q s u

theorem longTimes_measurable : MeasurableSet {u | longTimes q u} := by
  have h (s : Side) : Continuous (IntegratedWords.sideTime q s) := by
    apply continuous_finsetSum
    intro j _
    by_cases e : q.intervalSide j = s
    · simpa [e] using (continuous_apply j : Continuous (fun u : Times m => u j))
    · simp only [e,ite_false]
      exact continuous_const
  have e : {u | longTimes q u} = orthant m ∩
      ({u | 2 ≤ IntegratedWords.sideTime q .x u} ∩ {u | 2 ≤ IntegratedWords.sideTime q .y u}) := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2 .x,h.2 .y⟩,
      fun h => ⟨h.1,fun s => by cases s; exact h.2.1; exact h.2.2⟩⟩
  rw [e]
  exact (orthant_measurable _).inter ((isClosed_le continuous_const (h .x)).measurableSet.inter
    (isClosed_le continuous_const (h .y)).measurableSet)

def monomialAt (I : Finset ℤ) (f : RowIndex G → ℝ) (u : Times m) :=
  if h : longTimes q u then monomialTerm C i (kernelSide q u g h.1 h.2 t) I f else 0

theorem monomialAt_aemeasurable (hC : Invariant C) (hq : NormalWord q.word)
    (I : Finset ℤ) (f : RowIndex G → ℝ) (hf : Measurable f) :
    AEMeasurable (monomialAt q g t C i I f) (volume.restrict (orthant m)) := by
  have he (j : SelectorIndex G) := (RowIndex.embedding (G:=G)).exists_measurable_extend
    (hf.div (differentialProduct_measurable (selectorTests j))) (fun _ => ⟨0⟩)
  choose e hm he using he
  let U (j : SelectorIndex G) :=
    {u | longTimes q u} ∩ (endpoint q g t ⁻¹' selectorPaths j) ∩
      { _u : Times m | j.1.2.2.map (axisIndex j.1.1) = I }
  let R (j : SelectorIndex G) (u : Times m) :=
    testValue q g t C i (bumpWedgeTest (selectorTests j)) u * e j (endpoint q g t u,I)
  have hu (j : SelectorIndex G) : MeasurableSet (U j) :=
    ((longTimes_measurable q).inter
      (endpoint_measurable q g t (selectorPaths_measurable j))).inter (MeasurableSet.const _)
  have hr (j : SelectorIndex G) : Measurable (R j) :=
    (testValue_continuous _ _ _ _ _ _).measurable.mul
      ((hm j).comp ((endpoint_measurable q g t).prodMk measurable_const))
  apply aemeasurable_of_cover _ U R hu hr
  filter_upwards [regularTimes_ae m] with u hreg
  constructor
  · intro hn
    unfold monomialAt at hn
    split at hn
    next h =>
      obtain ⟨j,hj,heq⟩ := monomialTerm_support C i _ I f hn
      exact ⟨j,⟨h,hj⟩,heq⟩
    · exact (hn rfl).elim
  · rintro j ⟨⟨h,hj⟩,hI⟩
    change longTimes q u at h
    rw [monomialAt,dite_eq_left h]
    unfold R
    rw [testValue_eq _ _ _ _ _ _ hC hq _ h.1 h.2,endpoint_eq q g t u h.1 h.2]
    exact monomialTerm_select C i _ I f (kernelSide_valid g h.1 h.2 hreg t)
      j hj hI (e j) (congrFun (he j))

omit [Countable G] in
theorem monomialSum {w : SmoothedWord G} (hw : w.path.jumps.card ≤ m)
    (f : RowIndex G → ℝ) :
    ∑ I ∈ (chartAxes m).powerset, monomialTerm C i w I f =
      ∑ J : w.Monomial, w.rowCoefficient C i J * f (w.output J) := by
  unfold monomialTerm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hJ : (w.output J).monomial ∈ (chartAxes m).powerset := by
    rw [Finset.mem_powerset]
    apply (w.output J).monomial_axes.trans
    have h : (w.output J).1.1 ≤ m := by rw [← RowIndex.card_jumps,w.output_path]; exact hw
    exact Finset.Ico_subset_Ico le_rfl (by exact_mod_cast h)
  simp [hJ]

def sideSample (weight : RowIndex G → ℝ) (U : Set (RowIndex G)) (u : Times m) :=
  if h : longTimes q u then (kernelSide q u g h.1 h.2 t).weightedRows C weight i U else 0

theorem sideSample_aemeasurable (hC : Invariant C) (hq : NormalWord q.word)
    (weight : RowIndex G → ℝ) (hw : Measurable weight) (U : Set (RowIndex G)) (hU : MeasurableSet U) :
    AEMeasurable (sideSample q g t C i weight U) (volume.restrict (orthant m)) := by
  let f := U.indicator (fun j => weight j / weight i)
  have hf : Measurable f := (hw.div_const _).indicator hU
  have he : sideSample q g t C i weight U = fun u =>
      ∑ I ∈ (chartAxes m).powerset, monomialAt q g t C i I f u := by
    funext u
    by_cases h : longTimes q u
    · simp only [sideSample,monomialAt,dite_eq_left h]
      rw [monomialSum C i (kernelSide_jumps g h.1 h.2 t) f]
      unfold SmoothedWord.weightedRows Sampling.atomicRow
      simp only [_root_.sum_apply]
      refine Finset.sum_congr rfl fun J _ => ?_
      by_cases hz : (kernelSide q u g h.1 h.2 t).output J ∈ U <;>
        simp [hU,hz,f,SmoothedWord.weightedRowCoefficient,mul_div_assoc]
    · simp [sideSample,monomialAt,h]
  rw [he]
  exact Finset.aemeasurable_fun_sum _ fun I _ => monomialAt_aemeasurable q g t C i hC hq I f hf

end Novikov.PathCalculus
