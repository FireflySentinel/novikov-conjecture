module

public import Novikov.DenseRowNorm
public import Novikov.SampleMeasurable

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling MeasureTheory Function Set Filter IntegratedWords
open scoped Classical ENNReal

variable {G : Type*} [Group G] [Countable G] {N m : ℕ} {l : RawSeries}
    (C : ChartConnection G) (d : G → G → ℝ) (κ ζ : ℝ) (n : ℕ)
    (s : PositionField G N) (r : ℝ) (b : Option Side)
    (q : IntegratedWord m) (g : Fin (m+1) → G) (t : Side)

local notation "wt" => RowIndex.weight κ ζ n (pathVariation d)

def sideNorm (u : Times m) : ℝ≥0∞ :=
  if h : longTimes q u then
    (kernelSide q u g h.1 h.2 t).rowNorm C wt
      (fun i => s.keepRow r b t (List.ofFn g).prod i (endpoint q g t u)) else 0

theorem sideNorm_aemeasurable (hC : Invariant C) (hq : NormalWord q.word) :
    AEMeasurable (sideNorm C d κ ζ n s r b q g t) (volume.restrict (orthant m)) := by
  obtain ⟨D,hD,hDense⟩ := exists_row_dense s
  have h (a : RowLabel G) : Countable (D a) := (hD a).to_subtype
  have e : sideNorm C d κ ζ n s r b q g t = fun u =>
      ⨆ (k : RowLabel G) (v : D k), if s.keepRow r b t (List.ofFn g).prod
        ⟨k,v.val⟩ (endpoint q g t u) then sideMass C wt ⟨k,v.val⟩ q g t u else 0 := by
    funext u
    by_cases hu : longTimes q u
    · simp only [sideNorm,sideMass,dite_eq_left hu]
      exact rowNorm_dense s r b t _ _ _ C d κ ζ n D (fun k => hDense k _ _ _ _ _)
    · simp [sideNorm,sideMass,hu]
  rw [e]
  refine AEMeasurable.iSup fun k => AEMeasurable.iSup fun v => ?_
  exact (sideMass_aemeasurable C wt _ q g t hC hq (pathWeight_measurable _ _ _ _)).indicator
    (s.measurable_keepRow r b t _ _ q g)

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {D : Type} [Fintype D] [DecidableEq D] (p : Matrix D D (CutAlgebra α))

omit [Countable G] in
theorem absoluteTerm_eq (x : WordPoint G l) :
    absoluteTerm x C wt p s r b =
      ‖x.1.term.multiplier x.2‖ₑ * sideNorm C d κ ζ n s r b x.1.term x.1.2.2 .x x.2 *
        sideNorm C d κ ζ n s r b x.1.term x.1.2.2 .y x.2 *
        ENNReal.ofReal (blockNorm (wordBlock p x.increments)) := by
  by_cases h : x.active
  · have hu : longTimes x.1.term x.2 := h
    match b with
    | none | some .x | some .y =>
      simp only [absoluteTerm,sideNorm,dite_eq_left h,dite_eq_left hu,rowProduct,
        PositionField.keepRow,ne_eq,Option.some.injEq,reduceCtorEq,not_false_eq_true,
        not_true_eq_false,true_or,false_or,ite_true,ite_false]
      all_goals rfl
  · have hu : ¬longTimes x.1.term x.2 := h
    simp [absoluteTerm,sideNorm,h,hu]

theorem absoluteTerm_aemeasurable (hC : Invariant C)
    (hl : IsAdmissible l) (hq : ∀ m, ∀ q ∈ l m, NormalWord q.word) :
    AEMeasurable (fun x => absoluteTerm x C wt p s r b) (wordMeasure G l) := by
  apply AEStronglyMeasurable.aemeasurable
  apply aestronglyMeasurable_wordMeasure_iff.mpr
  intro i
  obtain ⟨T,c,K,_,_,_,hs⟩ := hl
  have hm : AEStronglyMeasurable i.term.multiplier (volume.restrict (orthant i.1)) :=
    (hs _ _ i.term_mem).2.1.continuousOn.aestronglyMeasurable (orthant_measurable _)
  have hy := fun a => sideNorm_aemeasurable C d κ ζ n s r b i.term i.2.2 a hC (hq _ _ i.term_mem)
  simp_rw [absoluteTerm_eq]
  exact (((hm.aemeasurable.enorm.mul (hy .x)).mul (hy .y)).mul
    (aemeasurable_const (b:=ENNReal.ofReal (blockNorm (wordBlock p (List.ofFn i.2.2)))))).aestronglyMeasurable

end Novikov.PathCalculus
