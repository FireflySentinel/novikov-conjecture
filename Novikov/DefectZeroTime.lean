module

public import NovikovDefinitions.DefectWords

public import Novikov.ActualDefect

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Novikov.Formal Novikov.Formal.Ser PowerSeries

def curvatureLetters (s : Side) : {w : OperatorWord // wordIntervals w=0} := ⟨[⟨.O,s⟩],rfl⟩

def doubleDifferentialLetters (s t : Side) : {w : OperatorWord // wordIntervals w=0} := ⟨[⟨.D,s⟩,⟨.D,t⟩],rfl⟩

def curvatureRaw : RawSeries := zeroTimeRaw [curvatureLetters .x,curvatureLetters .y]

def differentialSquareRaw : RawSeries := zeroTimeRaw [doubleDifferentialLetters .x .x,doubleDifferentialLetters .x .y,
    doubleDifferentialLetters .y .x,doubleDifferentialLetters .y .y]

theorem zeroTimeRaw_admissible (l : List {w : OperatorWord // wordIntervals w=0}) :
    IsAdmissible (zeroTimeRaw l) := by
  let c := (l.map fun w => wordExceptions w.1+wordWeight w.1).sum
  refine ⟨0,c,fun _=>max 1 l.length,by norm_num,fun _=>by positivity,?_,?_⟩
  · intro m j
    by_cases hm : m=0
    · subst m
      simp [zeroTimeRaw]
    · simp [zeroTimeRaw,hm]
  intro m q hq
  by_cases hm : m=0
  · subst m
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (by simpa only [zeroTimeRaw,dite_true] using hq)
    have hsum : wordExceptions w.1+wordWeight w.1 ≤ c := by
      unfold c
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨w,hw,rfl⟩)
    refine ⟨?_,contDiff_const.contDiffOn,?_,?_⟩
    · change wordExceptions w.1≤c ∧ wordWeight w.1≤wordIntervals w.1+c
      omega
    · intro u hu ht; simp [totalTime] at ht
    · intro l u hu
      have he : l=[] := by cases l with | nil=>rfl | cons i l=>exact Fin.elim0 i
      simp [he,coordDerivs]
  · simp [zeroTimeRaw,hm] at hq

theorem curvatureRaw_noDifferential : NoDifferentialSeries curvatureRaw := by
  intro m q hq
  by_cases hm : m=0
  · subst m
    simp [curvatureRaw,zeroTimeRaw,curvatureLetters] at hq
    rcases hq with rfl|rfl <;> simp [noDifferentialWord]
  · simp [curvatureRaw,zeroTimeRaw,hm] at hq

theorem oneRaw_noDifferential : NoDifferentialSeries oneRaw := by
  intro m q hq
  by_cases hm : m=0
  · subst m
    simp [oneRaw] at hq
    subst q
    simp [noDifferentialWord]
  · simp [oneRaw,hm] at hq

theorem coeffEval_Achi_oo_eq (m : ℕ) (u : Times m) :
    coeffEval (Achi oo bound_const_oo m) u=coeffEval (curvatureRaw m) u := by
  rw [coeffEval_Achi]
  by_cases hm : m=0
  · subst m
    have hu : totalTime u=0 := by simp [totalTime]
    simp [oo,PowerSeries.coeff_C,curvatureRaw,zeroTimeRaw,curvatureLetters,coeffEval,operatorWordOf,
      cutoff_one (by norm_num : (0:ℝ)≤6),hu,Word.gen,substitutionHom,subGen,localChoices]
  · simp [oo,PowerSeries.coeff_C,hm,curvatureRaw,zeroTimeRaw,coeffEval]

theorem coeffEval_Achi_one_eq (m : ℕ) (u : Times m) :
    coeffEval (Achi 1 (SeriesBound_weaken bound_const_one (by decide)) m) u=coeffEval (oneRaw m) u := by
  rw [coeffEval_Achi]
  by_cases hm : m=0
  · subst m
    have hu : totalTime u=0 := by simp [totalTime]
    simp [PowerSeries.coeff_one,oneRaw,coeffEval,operatorWordOf,cutoff_one (by norm_num : (0:ℝ)≤6),hu]
  · simp [PowerSeries.coeff_one,hm,oneRaw,coeffEval]

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem evaluate_Achi_oo_eq (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p (Achi oo bound_const_oo) x y h =
      evaluateSeries (R.connection τ) α p curvatureRaw x y h := by
  apply evaluateSeries_coeff_eq _ α p x y h _ _ (fun m u _=>coeffEval_Achi_oo_eq m u)
  · exact regular_noDifferential_series_integrable R τ α p x y h ⟨Achi oo bound_const_oo,Achi_admissible oo bound_const_oo⟩ (Achi_noDifferential oo bound_const_oo)
  · exact regular_noDifferential_series_integrable R τ α p x y h ⟨_,zeroTimeRaw_admissible _⟩ curvatureRaw_noDifferential

theorem evaluate_Achi_one_eq (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p (Achi 1 (SeriesBound_weaken bound_const_one (by decide))) x y h =
      evaluateSeries (R.connection τ) α p oneRaw x y h := by
  apply evaluateSeries_coeff_eq _ α p x y h _ _ (fun m u _=>coeffEval_Achi_one_eq m u)
  · exact regular_noDifferential_series_integrable R τ α p x y h ⟨Achi 1 (SeriesBound_weaken bound_const_one (by decide)),Achi_admissible _ _⟩ (Achi_noDifferential 1 (SeriesBound_weaken bound_const_one (by decide)))
  · exact regular_noDifferential_series_integrable R τ α p x y h ⟨_,oneRaw_admissible⟩ oneRaw_noDifferential

theorem orthant_zero : orthant 0 = Set.univ := by
  ext u
  simp [orthant]

theorem zeroTimes_volume : (volume : Measure (Times 0)) Set.univ=1 := by
  rw [← Set.pi_univ]
  rw [MeasureTheory.volume_pi_pi]
  simp

theorem integral_zeroTimes (f : Times 0→A) : (∫ u in orthant 0,f u)=f 0 := by
  rw [orthant_zero,setIntegral_univ,integral_unique]
  simp [Measure.real,zeroTimes_volume]
  congr 1

def singleIncrement (h : G) : Fin (0+1)→G := fun _=>h

omit [CompleteSpace A] in
theorem evaluateTerm_zero_other (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord 0) (g : Fin (0+1)→G) (h : G) (hg : g≠singleIncrement h)
    (x y : ChartTestValue G) : evaluateTerm C α p q 0 g x y h=0 := by
  have he : List.ofFn g=[g 0] := by simp [List.ofFn_succ]
  have hne : g 0≠h := by
    intro h0
    apply hg
    funext i
    rw [Fin.eq_zero i,h0]
    rfl
  unfold evaluateTerm coefficientAt
  rw [he,groupCoefficient_single]
  simp [hne]

omit [CompleteSpace A] in
theorem evaluateTerm_zero_single (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord 0) (h : G) (x y : ChartTestValue G) :
    evaluateTerm C α p q 0 (singleIncrement h) x y h =
      ((wordScalar C q.word (0:Times 0) (singleIncrement h) x y:ℝ):ℂ) • p h := by
  unfold evaluateTerm wordScalar expandedPairValue coefficientAt
  rw [show List.ofFn (singleIncrement h)=[h] by simp [List.ofFn_succ,singleIncrement],groupCoefficient_single]
  simp

theorem evaluateIntegratedWord_zeroTime (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord 0) (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p q x y h =
      ((q.multiplier 0 * wordScalar C q.word (0:Times 0) (singleIncrement h) x y:ℝ):ℂ) • p h := by
  unfold evaluateIntegratedWord
  rw [integral_zeroTimes,tsum_eq_single (singleIncrement h) (fun g hg=>evaluateTerm_zero_other C α p q g h hg x y),
    evaluateTerm_zero_single,Complex.ofReal_mul,mul_smul]

theorem evaluateSeries_zeroTimeRaw (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l : List {w : OperatorWord // wordIntervals w=0}) (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p (zeroTimeRaw l) x y h =
      (l.map fun w=>((wordScalar C w.1 (0:Times 0) (singleIncrement h) x y:ℝ):ℂ) • p h).sum := by
  unfold evaluateSeries
  rw [tsum_eq_single 0]
  · simp only [zeroTimeRaw,dite_true,List.map_map,Function.comp_def,evaluateIntegratedWord_zeroTime,one_mul]
  · intro m hm
    simp [zeroTimeRaw,hm]

theorem wordScalar_zeroTime_DD (C : ChartConnection G) (h : G) (x y : ChartTestValue G) (s : Side) :
    wordScalar C (doubleDifferentialLetters s s).1 (0:Times 0) (singleIncrement h) x y =
      wordScalar C (curvatureLetters s).1 (0:Times 0) (singleIncrement h) x y := by
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  have he := actual_contextBracket C s (.differential s) [.translation h] [] x y f g
  simp only [TimedOperator.odd,ite_true,smoothBracketValue] at he
  rw [← smoothContextPairValue_eq] at he
  have hs (w : TimedWord) : smoothContextPairValue C [.translation h] [] w x y f g =
      expandedPairValue C (.translation h::w.map ExpandedOperator.letter) x y f g := by
    simp [smoothContextPairValue,expandedPairValue]
  simp only [hs] at he
  change wordScalar C (doubleDifferentialLetters s s).1 (0:Times 0) (singleIncrement h) x y -
    (-1)*wordScalar C (doubleDifferentialLetters s s).1 (0:Times 0) (singleIncrement h) x y =
    2*wordScalar C (curvatureLetters s).1 (0:Times 0) (singleIncrement h) x y at he
  linarith

theorem wordScalar_zeroTime_mixed (C : ChartConnection G) (h : G) (x y : ChartTestValue G) :
    wordScalar C (doubleDifferentialLetters .x .y).1 (0:Times 0) (singleIncrement h) x y +
      wordScalar C (doubleDifferentialLetters .y .x).1 (0:Times 0) (singleIncrement h) x y = 0 := by
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  have he := actual_contextBracket C .x (.differential .y) [.translation h] [] x y f g
  simp only [TimedOperator.odd,ite_true,smoothBracketValue,show Side.x≠Side.y by decide,ite_false] at he
  change wordScalar C (doubleDifferentialLetters .x .y).1 (0:Times 0) (singleIncrement h) x y -
    (-1)*wordScalar C (doubleDifferentialLetters .y .x).1 (0:Times 0) (singleIncrement h) x y = 0 at he
  linarith

theorem evaluate_differentialSquareRaw (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p differentialSquareRaw x y h = evaluateSeries C α p curvatureRaw x y h := by
  rw [differentialSquareRaw,curvatureRaw,evaluateSeries_zeroTimeRaw,evaluateSeries_zeroTimeRaw]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,wordScalar_zeroTime_DD]
  have hm := wordScalar_zeroTime_mixed C h x y
  have he : (((wordScalar C (doubleDifferentialLetters .x .y).1 (0:Times 0) (singleIncrement h) x y:ℝ):ℂ) +
      ((wordScalar C (doubleDifferentialLetters .y .x).1 (0:Times 0) (singleIncrement h) x y:ℝ):ℂ)) = 0 := by exact_mod_cast hm
  rw [← add_assoc,← add_assoc,add_assoc (((wordScalar C (curvatureLetters .x).1 (0:Times 0) (singleIncrement h) x y:ℝ):ℂ) • p h),← add_smul,he,zero_smul,add_zero]

theorem evaluate_oneRaw (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p oneRaw x y h =
      (((x.evaluate (translationOperator h x.form.charts) * y.evaluate (translationOperator h⁻¹ y.form.charts)):ℝ):ℂ) • p h := by
  have he : oneRaw=zeroTimeRaw [⟨[],rfl⟩] := by
    funext m
    by_cases hm : m=0 <;> simp [oneRaw,zeroTimeRaw,hm]
  rw [he,evaluateSeries_zeroTimeRaw]
  simp [wordScalar,expandedWord_eq,expandAssignedAux,expandWordAux,timeAssignmentAux,evaluateFirst,evaluateSecond,expandedPairValue,singleIncrement,applyFirst,applySecond]

end Novikov.PathCalculus
