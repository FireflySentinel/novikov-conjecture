module

public import Novikov.EndpointSeries

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Novikov.Formal Novikov.Formal.Ser

theorem coeffEval_negRaw (a : RawSeries) (m : ℕ) (u : Times m) :
    coeffEval (negRaw a m) u = -coeffEval (a m) u := by
  unfold negRaw
  induction a m with
  | nil => simp [coeffEval]
  | cons q L ih =>
    change -q.multiplier u • operatorWordOf q.word + coeffEval (L.map fun q=>{q with multiplier:=fun u=>-q.multiplier u}) u =
      -(q.multiplier u • operatorWordOf q.word+coeffEval L u)
    rw [ih,neg_smul,neg_add]

theorem coeffEval_endpointRaw (a : RawSeries) (m : ℕ) (u : Times m) (s : Side) (left : Bool) :
    coeffEval (endpointRaw a s left m) u =
      if left then FreeAlgebra.ι ℝ ⟨.D,s⟩ * coeffEval (a m) u
      else coeffEval (a m) u * FreeAlgebra.ι ℝ ⟨.D,s⟩ := by
  unfold endpointRaw
  induction a m with
  | nil => cases left <;> simp [coeffEval]
  | cons q L ih =>
    simp only [List.map_cons,coeffEval,List.sum_cons,endpointWord]
    change q.multiplier u • operatorWordOf (if left then ⟨.D,s⟩::q.word else q.word++[⟨.D,s⟩]) + coeffEval (L.map fun q=>endpointWord q s left) u =
      if left then _* (q.multiplier u • operatorWordOf q.word+coeffEval L u) else (q.multiplier u • operatorWordOf q.word+coeffEval L u)*_
    rw [ih]
    cases left
    · simp only [Bool.false_eq_true,ite_false,operatorWordOf, List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,add_mul,smul_mul_assoc]
    · simp only [ite_true,operatorWordOf_cons,mul_add,mul_smul_comm]

theorem endpointRaw_neg (a : RawSeries) (s : Side) (left : Bool) :
    endpointRaw (negRaw a) s left = negRaw (endpointRaw a s left) := by
  funext m
  simp only [endpointRaw,negRaw,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro q hq
  rfl

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instNormedAlgebraRealActualDefect : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [CompleteSpace A] in
theorem evaluateSeries_negRaw (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : RawSeries) (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p (negRaw a) x y h = -evaluateSeries C α p a x y h := by
  have he {m : ℕ} (q : IntegratedWord m) :
      evaluateIntegratedWord C α p {q with multiplier:=fun u=>-q.multiplier u} x y h =
      -evaluateIntegratedWord C α p q x y h := by
    simp only [evaluateIntegratedWord_eq]
    simp only [neg_smul,integral_neg]
  unfold evaluateSeries negRaw
  simp only [List.map_map,Function.comp_def,he]
  have hs (m : ℕ) : ((a m).map fun q=> -evaluateIntegratedWord C α p q x y h).sum = -((a m).map fun q=>evaluateIntegratedWord C α p q x y h).sum := by
    induction a m with
    | nil => simp
    | cons q L ih => simp only [List.map_cons,List.sum_cons,ih,neg_add]
  rw [tsum_congr hs,tsum_neg]

theorem evaluate_Achi_oddEndpoint (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : Ser) (ha : SeriesBound a 2) (ho : odd a) (s : Side) (left : Bool) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    evaluateSeries C α p (endpointRaw (parityRaw (Achi a ha)) s left) x y h =
      -evaluateSeries C α p (endpointRaw (Achi a ha) s left) x y h := by
  dsimp only
  let C := R.connection τ
  let S : AdmissibleSeries := ⟨Achi a ha,Achi_admissible a ha⟩
  let U : AdmissibleSeries := ⟨_,parityRaw_admissible S.2⟩
  let V : AdmissibleSeries := ⟨_,negRaw_admissible S.2⟩
  have hd := Achi_noDifferential a ha
  rw [← evaluateSeries_negRaw,← endpointRaw_neg]
  apply evaluateSeries_coeff_eq C α p x y h _ _ _ (endpointRaw_integrable R τ α p U hd.parity s left x y h)
    (endpointRaw_integrable R τ α p V hd.neg s left x y h)
  intro m u hu
  rw [coeffEval_endpointRaw,coeffEval_endpointRaw,coeffEval_Achi_odd a ha ho,coeffEval_negRaw]

variable [Countable G]

theorem actual_Achi_anticommutator (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (a : Ser) (ha : SeriesBound a 2) (ho : odd a) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let s := Achi a ha
    (evaluateSeries C α p (endpointRaw s .x true) x y h+evaluateSeries C α p (endpointRaw s .x false) x y h)+
    (evaluateSeries C α p (endpointRaw s .y true) x y h+evaluateSeries C α p (endpointRaw s .y false) x y h) =
      (∑' m,bracketFiberLayer C α p s m x y h) := by
  dsimp only
  let C := R.connection τ
  have he := actual_Achi_endpointBracket R τ α p hp a ha x y h
  dsimp only at he
  rw [evaluate_Achi_oddEndpoint R τ α p a ha ho .x false,evaluate_Achi_oddEndpoint R τ α p a ha ho .y false,sub_neg_eq_add,sub_neg_eq_add] at he
  have hs := (actual_Achi_bracketFiberSeries R τ α p hp a ha x y h).2
  rw [hs]
  exact he

theorem actual_squareDefect_evaluation (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    evaluateSeries C α p (Achi oo bound_const_oo) x y h +
      ((evaluateSeries C α p (endpointRaw AW.1 .x true) x y h+evaluateSeries C α p (endpointRaw AW.1 .x false) x y h)+
        (evaluateSeries C α p (endpointRaw AW.1 .y true) x y h+evaluateSeries C α p (endpointRaw AW.1 .y false) x y h)) +
      evaluateSeries C α p (mulRaw AW.1 AW.1) x y h =
      evaluateSeries C α p (squareError .x) x y h + evaluateSeries C α p (squareError .y) x y h := by
  dsimp only
  let C := R.connection τ
  have he := actual_squareBracketFiber_errors R τ α p hp x y h
  have hb := actual_Achi_anticommutator R τ α p hp W (SeriesBound_weaken W_bound (by decide)) W_odd x y h
  change (evaluateSeries C α p (endpointRaw AW.1 .x true) x y h+evaluateSeries C α p (endpointRaw AW.1 .x false) x y h)+
    (evaluateSeries C α p (endpointRaw AW.1 .y true) x y h+evaluateSeries C α p (endpointRaw AW.1 .y false) x y h) =
    (∑' m,bracketFiberLayer C α p AW.1 m x y h) at hb
  dsimp only [C] at hb
  dsimp only at he
  rw [hb]
  rw [he]
  exact evaluateSeries_add_noDifferential R τ α p ⟨_,(squareError_representative .x).1⟩ ⟨_,(squareError_representative .y).1⟩
    (squareError_noDifferential .x) (squareError_noDifferential .y) x y h

theorem actual_contractionDefect_evaluation (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    ((evaluateSeries C α p (endpointRaw Ak.1 .x true) x y h+evaluateSeries C α p (endpointRaw Ak.1 .x false) x y h)+
      (evaluateSeries C α p (endpointRaw Ak.1 .y true) x y h+evaluateSeries C α p (endpointRaw Ak.1 .y false) x y h)) +
      evaluateSeries C α p (mulRaw AW.1 Ak.1) x y h + evaluateSeries C α p (mulRaw Ak.1 AW.1) x y h -
      evaluateSeries C α p (Achi 1 (SeriesBound_weaken bound_const_one (by decide))) x y h =
      evaluateSeries C α p (contractionError .x) x y h+evaluateSeries C α p (contractionError .y) x y h := by
  dsimp only
  let C := R.connection τ
  have he := actual_contractionBracketFiber_errors R τ α p hp x y h
  have hb := actual_Achi_anticommutator R τ α p hp k (SeriesBound_weaken k_bound (by decide)) k_odd x y h
  change (evaluateSeries C α p (endpointRaw Ak.1 .x true) x y h+evaluateSeries C α p (endpointRaw Ak.1 .x false) x y h)+
    (evaluateSeries C α p (endpointRaw Ak.1 .y true) x y h+evaluateSeries C α p (endpointRaw Ak.1 .y false) x y h) =
    (∑' m,bracketFiberLayer C α p Ak.1 m x y h) at hb
  dsimp only [C] at hb
  dsimp only at he
  rw [hb,he]
  let P : AdmissibleSeries := ⟨Achi 1 (SeriesBound_weaken bound_const_one (by decide)),Achi_admissible _ _⟩
  let X : AdmissibleSeries := ⟨_,(contractionError_representative .x).1⟩
  let Y : AdmissibleSeries := ⟨_,(contractionError_representative .y).1⟩
  have hx := contractionError_noDifferential .x
  have hy := contractionError_noDifferential .y
  change evaluateSeries C α p (sumRaw P.1 (sumRaw X.1 Y.1)) x y h-evaluateSeries C α p P.1 x y h = _
  have hXY := evaluateSeries_add_noDifferential R τ α p X Y hx hy x y h
  have hP := evaluateSeries_add_noDifferential R τ α p P (X.add Y) (Achi_noDifferential 1 (SeriesBound_weaken bound_const_one (by decide))) (hx.sum hy) x y h
  change evaluateSeries C α p (sumRaw P.1 (sumRaw X.1 Y.1)) x y h = evaluateSeries C α p P.1 x y h + evaluateSeries C α p (sumRaw X.1 Y.1) x y h at hP
  rw [hP,hXY]
  abel

end Novikov.PathCalculus
