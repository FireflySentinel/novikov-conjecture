module

public import NovikovDefinitions.ProjectionMesh
public import NovikovDefinitions.KernelEstimates

public import Novikov.KernelSample
public import Novikov.WordMeasure

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Function Set
open scoped Matrix.Norms.Operator ENNReal Classical

variable {G X : Type*} [Group G] {N : ℕ} {l : RawSeries} (x : WordPoint G l)









theorem WordPoint.scalar_norm :
    ‖x.scalar‖ₑ = ‖x.1.term.multiplier x.2‖ₑ := by
  simp only [← ofReal_norm,Real.norm_eq_abs,scalar,abs_mul,abs_wordSign,mul_one]

omit [Group G] in
theorem WordPoint.active_of_ne (h : ∀ t, HasSideSupport l t 2) (hu : x.2 ∈ orthant x.1.1)
    (hm : x.1.term.multiplier x.2 ≠ 0) : x.active :=
  ⟨hu,fun t => smoothSupport_of_both h x.1.term_mem t _ hu hm⟩

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (p : Matrix d d (CutAlgebra α)) (s : PositionField G N) (r : ℝ) (b : Option Side)





theorem absoluteTerm_le :
    absoluteTerm x C weight p s r b ≤ absoluteTerm x C weight p s r none := by
  by_cases hx : x.active
  · simp only [absoluteTerm,dite_eq_left hx,reduceCtorEq,ite_false,rowProduct]
    gcongr <;> apply SmoothedWord.rowNorm_mono <;> exact fun _ _ => trivial
  · simp [absoluteTerm,hx]

variable (cells : X → Set (RowIndex G)) (points : X → RowIndex G)

theorem sampleTerm_inCells (hC : ∀ j, MeasurableSet (cells j))
    (hsmall : s.sample.smallCells r cells points) :
    (sampleTerm x C weight p s cells points).inCells (s.sample.onSample points) r := by
  unfold sampleTerm
  split
  · exact sampledWord_inCells _ _ _ _ _ _ _ _ _ _ hC hsmall
  · refine ⟨fun _ _ => entry_zero _,?_,?_⟩ <;> simp [emptySummand]

variable [Fintype X]

def sampleCost (F : SampleSummand α X d) : ℝ :=
  match b with
  | none => F.weight
  | some .x => F.leftWeight (s.sample.onSample points) r
  | some .y => F.rightWeight (s.sample.onSample points) r

omit [DecidableEq d] in
theorem sampleCost_nonneg (F : SampleSummand α X d) :
    0 ≤ sampleCost s r b points F := by
  have := blockNorm_nonneg F.a
  match b with
  | none => exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) this
  | some .x => exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) this
  | some .y => exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) this

theorem sampleCost_bound (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells)) :
    ENNReal.ofReal (sampleCost s r b points (sampleTerm x C weight p s cells points)) ≤
      absoluteTerm x C weight p s r b := by
  unfold absoluteTerm sampleTerm
  by_cases h : x.active
  · rw [dite_eq_left h,dite_eq_left h]
    let w := x.side h .x
    let z := x.side h .y
    match b with
    | none =>
      simpa only [reduceCtorEq,ite_false,rowProduct,x.scalar_norm,sampleCost,w,z] using
        sampledWord_bound s w z C weight cells points p x.increments x.scalar hC hd
    | some .x =>
      simpa only [Option.some.injEq,reduceCtorEq,ite_true,ite_false,rowProduct,x.scalar_norm,sampleCost,w,z] using
        sampledWord_left_bound s r w z C weight cells points p x.increments x.scalar hC hd
    | some .y =>
      simpa only [Option.some.injEq,reduceCtorEq,ite_true,ite_false,rowProduct,x.scalar_norm,sampleCost,w,z] using
        sampledWord_right_bound s r w z C weight cells points p x.increments x.scalar hC hd
  · rw [dite_eq_right h,dite_eq_right h]
    match b with
    | none => simp [sampleCost,SampleSummand.weight,emptySummand]
    | some .x => simp [sampleCost,SampleSummand.leftWeight,emptySummand]
    | some .y => simp [sampleCost,SampleSummand.rightWeight,emptySummand]

theorem lintegral_sampleCost_le (l : RawSeries)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells)) :
    (∫⁻ x, ‖sampleCost s r b points (sampleTerm x C weight p s cells points)‖ₑ ∂wordMeasure G l) ≤
      absoluteSum C weight p s r b l := by
  refine lintegral_mono fun x => ?_
  rw [← ofReal_norm,Real.norm_of_nonneg (sampleCost_nonneg _ _ _ _ _)]
  exact sampleCost_bound _ _ _ _ _ _ _ _ _ hC hd

end Novikov.PathCalculus
