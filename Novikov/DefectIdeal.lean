module

public import NovikovDefinitions.DefectWords

public import Novikov.DefectProducts
public import Novikov.PathGeneralConvergence

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus

def RawPerm (a b : RawSeries) : Prop := ∀ m,(a m).Perm (b m)

theorem RawPerm.refl (a : RawSeries) : RawPerm a a := fun _=>List.Perm.refl _

theorem RawPerm.symm {a b : RawSeries} (h : RawPerm a b) : RawPerm b a := fun m=>(h m).symm

theorem RawPerm.trans {a b c : RawSeries} (h : RawPerm a b) (h' : RawPerm b c) : RawPerm a c := fun m=>(h m).trans (h' m)

theorem RawPerm.add {a b c d : RawSeries} (h : RawPerm a b) (h' : RawPerm c d) : RawPerm (sumRaw a c) (sumRaw b d) :=
  fun m=>(h m).append (h' m)

theorem rawPerm_mul_add_left (a b c : RawSeries) : RawPerm (mulRaw (sumRaw a b) c) (sumRaw (mulRaw a c) (mulRaw b c)) := by
  intro m
  unfold mulRaw sumRaw
  simp only [List.flatMap_append]
  exact (List.flatMap_append_perm ..).symm

theorem rawPerm_mul_add_right (a b c : RawSeries) : RawPerm (mulRaw a (sumRaw b c)) (sumRaw (mulRaw a b) (mulRaw a c)) := by
  intro m
  unfold mulRaw sumRaw
  simp only [List.map_append]
  refine (List.Perm.flatMap_left _ (fun t ht=>(List.flatMap_append_perm ..).symm)).trans ?_
  exact (List.flatMap_append_perm ..).symm

theorem rawPerm_mul_four (a b c d : RawSeries) :
    RawPerm (mulRaw (sumRaw a b) (sumRaw c d))
      (sumRaw (sumRaw (mulRaw a c) (mulRaw a d)) (sumRaw (mulRaw b c) (mulRaw b d))) :=
  (rawPerm_mul_add_left a b (sumRaw c d)).trans
    ((rawPerm_mul_add_right a c d).add (rawPerm_mul_add_right b c d))

theorem rawPerm_defectSquare (a : RawSeries) :
    RawPerm (mulRaw (sumRaw differentialRaw a) (sumRaw differentialRaw a))
      (sumRaw (mulRaw differentialRaw differentialRaw)
        (sumRaw (sumRaw (endpointRaw a .x true) (endpointRaw a .x false))
          (sumRaw (sumRaw (endpointRaw a .y true) (endpointRaw a .y false)) (mulRaw a a)))) := by
  apply (rawPerm_mul_four differentialRaw a differentialRaw a).trans
  have hL := rawPerm_mul_add_left (sideDifferentialRaw .x) (sideDifferentialRaw .y) a
  have hR := rawPerm_mul_add_right a (sideDifferentialRaw .x) (sideDifferentialRaw .y)
  rw [← differentialRaw_eq,endpointRaw_leftMul,endpointRaw_leftMul] at hL
  rw [← differentialRaw_eq,endpointRaw_rightMul,endpointRaw_rightMul] at hR
  apply ((RawPerm.refl _).add hL |>.add (hR.add (RawPerm.refl _))).trans
  intro m
  simp only [sumRaw,List.append_assoc]
  let D := mulRaw differentialRaw differentialRaw m
  let X := endpointRaw a .x true m
  let X' := endpointRaw a .x false m
  let Y := endpointRaw a .y true m
  let Y' := endpointRaw a .y false m
  let A := mulRaw a a m
  change (D++(X++(Y++(X'++(Y'++A))))).Perm (D++(X++(X'++(Y++(Y'++A)))))
  have h : (Y++(X'++(Y'++A))).Perm (X'++(Y++(Y'++A))) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=Y) (l₂:=X')).append_right (Y'++A)
  exact (h.append_left X).append_left D

def DefectDifferential : RawSeries := sumRaw differentialRaw AW.1

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem evaluateSeries_rawPerm (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    {a b : RawSeries} (hab : RawPerm a b) (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p a x y h=evaluateSeries C α p b x y h := by
  unfold evaluateSeries
  apply tsum_congr
  intro m
  exact ((hab m).map _).sum_eq

omit [CompleteSpace A] in
theorem evaluateSeries_sum_summable (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a b : RawSeries) (x y : ChartTestValue G) (h : G)
    (ha : SeriesSummable C α p x y h a) (hb : SeriesSummable C α p x y h b) :
    SeriesSummable C α p x y h (sumRaw a b) ∧ evaluateSeries C α p (sumRaw a b) x y h =
      evaluateSeries C α p a x y h+evaluateSeries C α p b x y h := by
  unfold SeriesSummable evaluateSeries sumRaw at *
  simp only [List.map_append,List.sum_append]
  exact ⟨ha.add hb,ha.tsum_add hb⟩

omit [CompleteSpace A] in
theorem zeroTimeRaw_summable (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l : List {w : OperatorWord // wordIntervals w=0}) (x y : ChartTestValue G) (h : G) :
    SeriesSummable C α p x y h (zeroTimeRaw l) := by
  unfold SeriesSummable
  apply summable_of_ne_finset_zero (s:={0})
  intro m hm
  have hm' : m≠0 := by simpa using hm
  simp [zeroTimeRaw,hm']

variable [Countable G]

theorem defectSquare_evaluation (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p (mulRaw DefectDifferential DefectDifferential) x y h =
      evaluateSeries (R.connection τ) α p (squareError .x) x y h +
        evaluateSeries (R.connection τ) α p (squareError .y) x y h := by
  let C := R.connection τ
  rw [DefectDifferential,evaluateSeries_rawPerm C α p (rawPerm_defectSquare AW.1)]
  have hs (s : Side) (l : Bool) := endpointRaw_summable R τ α p AW AW_noDifferential s l x y h
  have hD := zeroTimeRaw_summable C α p [doubleDifferentialLetters .x .x,doubleDifferentialLetters .x .y,doubleDifferentialLetters .y .x,doubleDifferentialLetters .y .y] x y h
  change SeriesSummable C α p x y h differentialSquareRaw at hD
  rw [differentialSquareRaw_eq] at hD
  have hw := regular_noDifferential_series_summable R τ α p x y h (AW.mul AW) (AW_noDifferential.mul AW_noDifferential)
  change SeriesSummable C α p x y h (mulRaw AW.1 AW.1) at hw
  have hx := evaluateSeries_sum_summable C α p _ _ x y h (hs .x true) (hs .x false)
  have hy := evaluateSeries_sum_summable C α p _ _ x y h (hs .y true) (hs .y false)
  have hyw := evaluateSeries_sum_summable C α p _ _ x y h hy.1 hw
  have hxyw := evaluateSeries_sum_summable C α p _ _ x y h hx.1 hyw.1
  have ht := evaluateSeries_sum_summable C α p _ _ x y h hD hxyw.1
  rw [ht.2,hxyw.2,hyw.2,hx.2,hy.2]
  have hf := actual_defect_square R τ α p hp x y h
  dsimp only at hf
  rw [endpointRaw_leftMul,endpointRaw_rightMul,endpointRaw_leftMul,endpointRaw_rightMul] at hf
  simpa only [add_assoc] using hf

theorem defectContraction_evaluation (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p (sumRaw (mulRaw DefectDifferential Ak.1) (mulRaw Ak.1 DefectDifferential)) x y h -
      evaluateSeries (R.connection τ) α p oneRaw x y h =
    evaluateSeries (R.connection τ) α p (contractionError .x) x y h +
      evaluateSeries (R.connection τ) α p (contractionError .y) x y h := by
  let C := R.connection τ
  have hl := rawPerm_mul_add_left differentialRaw AW.1 Ak.1
  have hr := rawPerm_mul_add_right Ak.1 differentialRaw AW.1
  have hl' := rawPerm_mul_add_left (sideDifferentialRaw .x) (sideDifferentialRaw .y) Ak.1
  have hr' := rawPerm_mul_add_right Ak.1 (sideDifferentialRaw .x) (sideDifferentialRaw .y)
  rw [← differentialRaw_eq,endpointRaw_leftMul,endpointRaw_leftMul] at hl'
  rw [← differentialRaw_eq,endpointRaw_rightMul,endpointRaw_rightMul] at hr'
  have hp' := (hl.trans (hl'.add (RawPerm.refl _))).add (hr.trans (hr'.add (RawPerm.refl _)))
  rw [DefectDifferential,evaluateSeries_rawPerm C α p hp']
  have hs (s : Side) (l : Bool) := endpointRaw_summable R τ α p Ak Ak_noDifferential s l x y h
  have hw := regular_noDifferential_series_summable R τ α p x y h (AW.mul Ak) (AW_noDifferential.mul Ak_noDifferential)
  have hw' := regular_noDifferential_series_summable R τ α p x y h (Ak.mul AW) (Ak_noDifferential.mul AW_noDifferential)
  change SeriesSummable C α p x y h (mulRaw AW.1 Ak.1) at hw
  change SeriesSummable C α p x y h (mulRaw Ak.1 AW.1) at hw'
  have hL := evaluateSeries_sum_summable C α p _ _ x y h (hs .x true) (hs .y true)
  have hR := evaluateSeries_sum_summable C α p _ _ x y h (hs .x false) (hs .y false)
  have hLW := evaluateSeries_sum_summable C α p _ _ x y h hL.1 hw
  have hRW := evaluateSeries_sum_summable C α p _ _ x y h hR.1 hw'
  have hT := evaluateSeries_sum_summable C α p _ _ x y h hLW.1 hRW.1
  rw [hT.2,hLW.2,hRW.2,hL.2,hR.2]
  have hf := actual_defect_contraction R τ α p hp x y h
  dsimp only at hf
  rw [endpointRaw_leftMul,endpointRaw_rightMul,endpointRaw_leftMul,endpointRaw_rightMul] at hf
  dsimp only [C] at *
  linear_combination (norm := abel) hf

omit [Countable G] in
theorem actual_Achi_selfAdjoint (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : Ser) (ha : SeriesBound a 2) (hs : sa a) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p (starRaw (Achi a ha)) x y h =
      evaluateSeries (R.connection τ) α p (Achi a ha) x y h := by
  let s : AdmissibleSeries := ⟨Achi a ha,Achi_admissible a ha⟩
  let t : AdmissibleSeries := ⟨starRaw s.1,starRaw_admissible s.2⟩
  exact evaluateSeries_coeff_eq _ α p x y h _ _ (fun m u _=>OperatorAdjoint.coeffEval_Achi_sa a ha hs m u)
    (regular_general_series_integrable R τ α p x y h t)
    (regular_general_series_integrable R τ α p x y h s)

omit [Countable G] in
theorem actual_Achi_odd (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : Ser) (ha : SeriesBound a 2) (ho : odd a) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p (parityRaw (Achi a ha)) x y h =
      -evaluateSeries (R.connection τ) α p (Achi a ha) x y h := by
  let s : AdmissibleSeries := ⟨Achi a ha,Achi_admissible a ha⟩
  let t : AdmissibleSeries := ⟨parityRaw s.1,parityRaw_admissible s.2⟩
  let z : AdmissibleSeries := ⟨negRaw s.1,negRaw_admissible s.2⟩
  rw [← evaluateSeries_negRaw]
  exact evaluateSeries_coeff_eq _ α p x y h _ _ (fun m u _=> (coeffEval_Achi_odd a ha ho m u).trans (coeffEval_negRaw _ m u).symm)
    (regular_general_series_integrable R τ α p x y h t)
    (regular_general_series_integrable R τ α p x y h z)

theorem DefectDifferential_admissible : IsAdmissible DefectDifferential :=
  sumRaw_admissible (zeroTimeRaw_admissible _) AW.2

end Novikov.PathCalculus
