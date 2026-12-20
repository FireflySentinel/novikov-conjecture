module

public import Novikov.WordBracketAssembly

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory
open scoped BigOperators

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instNormedAlgebraRealSeriesBracketAssembly : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def layerEvaluation (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    {m : ℕ} (q : List (IntegratedWord m)) (x y : ChartTestValue G) (h : G) : A :=
  (q.map fun w => evaluateIntegratedWord C α p w x y h).sum

omit [CompleteSpace A] in
theorem layerEvaluation_append (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    {m : ℕ} (q r : List (IntegratedWord m)) (x y : ChartTestValue G) (h : G) :
    layerEvaluation C α p (q++r) x y h = layerEvaluation C α p q x y h + layerEvaluation C α p r x y h := by
  simp [layerEvaluation]

omit [CompleteSpace A] in
theorem d0WordLayer_eval {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord m) (x y : ChartTestValue G) (h : G) :
    layerEvaluation C α p ((signedReplacements d0Replacement q.word).attach.map (d0DerivativeWord q)) x y h =
      q.multiplier 0 • ((signedReplacements d0Replacement q.word).map fun r=>evalCutWord C α p r x y h).sum := by
  unfold layerEvaluation
  simp only [List.map_map,Function.comp_def,evaluate_d0DerivativeWord]
  rw [List.attach_map_val (f := fun r : ℝ×OperatorWord => q.multiplier 0 • evalCutWord C α p r x y h)]
  simp only [List.smul_sum,List.map_map,Function.comp_def]

omit [CompleteSpace A] in
theorem d1WordLayer_eval {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord (m+1)) (x y : ChartTestValue G) (h : G) :
    layerEvaluation C α p ((signedReplacements d1Replacement q.word).attach.map (d1DerivativeWord q)) x y h =
      q.multiplier 0 • ((signedReplacements d1Replacement q.word).map fun r=>evalCutWord C α p r x y h).sum := by
  unfold layerEvaluation
  simp only [List.map_map,Function.comp_def,evaluate_d1DerivativeWord]
  rw [List.attach_map_val (f := fun r : ℝ×OperatorWord => q.multiplier 0 • evalCutWord C α p r x y h)]
  simp only [List.smul_sum,List.map_map,Function.comp_def]

omit [CompleteSpace A] in
theorem derivativeErrorLayer_eval {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord m) (x y : ChartTestValue G) (h : G) :
    layerEvaluation C α p ((replacements q.word).attach.map (derivativeErrorWord q)) x y h =
      q.multiplier 0 • ((replacements q.word).map fun r=>evalDerivCutWord C α p r x y h).sum := by
  unfold layerEvaluation
  simp only [List.map_map,Function.comp_def,evaluate_derivativeErrorWord]
  rw [List.attach_map_val (f := fun r : ℝ×OperatorWord => q.multiplier 0 • evalDerivCutWord C α p r x y h)]
  simp only [List.smul_sum,List.map_map,Function.comp_def]

omit [CompleteSpace A] in
theorem d0DerivativeRaw_layer (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : RawSeries) (m : ℕ) (x y : ChartTestValue G) (h : G) :
    layerEvaluation C α p (d0DerivativeRaw s m) x y h =
      ((s m).map fun q => q.multiplier 0 • ((signedReplacements d0Replacement q.word).map fun r=>evalCutWord C α p r x y h).sum).sum := by
  unfold d0DerivativeRaw
  induction s m with
  | nil => rfl
  | cons q L ih =>
    rw [List.flatMap_cons,layerEvaluation_append,d0WordLayer_eval,ih]
    rfl

omit [CompleteSpace A] in
theorem d1DerivativeRaw_layer (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : RawSeries) (m : ℕ) (x y : ChartTestValue G) (h : G) :
    layerEvaluation C α p (d1DerivativeRaw s m) x y h =
      ((s (m+1)).map fun q => q.multiplier 0 • ((signedReplacements d1Replacement q.word).map fun r=>evalCutWord C α p r x y h).sum).sum := by
  unfold d1DerivativeRaw
  induction s (m+1) with
  | nil => rfl
  | cons q L ih =>
    rw [List.flatMap_cons,layerEvaluation_append,d1WordLayer_eval,ih]
    rfl

omit [CompleteSpace A] in
theorem derivativeErrors_layer (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : RawSeries) (m : ℕ) (x y : ChartTestValue G) (h : G) :
    layerEvaluation C α p (derivativeErrors s m) x y h =
      ((s m).map fun q => q.multiplier 0 • ((replacements q.word).map fun r=>evalDerivCutWord C α p r x y h).sum).sum := by
  unfold derivativeErrors
  induction s m with
  | nil => rfl
  | cons q L ih =>
    rw [List.flatMap_cons,layerEvaluation_append,derivativeErrorLayer_eval,ih]
    rfl

theorem d1Replacements_zeroInterval (w : OperatorWord) (h : wordIntervals w=0) :
    signedReplacements d1Replacement w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a.kind.intervalCount+wordIntervals w=0 at h
    have hW : wordIntervals w=0 := by omega
    have hA : a.kind.intervalCount=0 := by omega
    rw [signedReplacements,ih hW]
    rcases a with ⟨k,s⟩
    cases k <;> simp [OperatorKind.intervalCount] at hA
    all_goals rfl

omit [CompleteSpace A] in
theorem d1Layer_zero (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : RawSeries) (x y : ChartTestValue G) (h : G) :
    ((s 0).map fun q => q.multiplier 0 • ((signedReplacements d1Replacement q.word).map fun r=>evalCutWord C α p r x y h).sum).sum=0 := by
  induction s 0 with
  | nil => rfl
  | cons q L ih => simp only [List.map_cons,List.sum_cons,d1Replacements_zeroInterval q.word q.length_eq,List.map_nil,List.sum_nil,smul_zero,zero_add,ih]

theorem formalLetters_of_exceptionZero (w : OperatorWord) (h : wordExceptions w=0) :
    ∀ a∈w,a.kind=.H ∨ a.kind=.Y ∨ a.kind=.O := by
  induction w with
  | nil => simp
  | cons b w ih =>
    change b.kind.exceptional+wordExceptions w=0 at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · have he : a.kind.exceptional=0 := by omega
      rcases a with ⟨k,s⟩
      cases k <;> simp [OperatorKind.exceptional] at he ⊢
    · exact ih (by omega) a ha

theorem Achi_formalLetters (a : Ser) (ha : SeriesBound a 2) :
    ∀ m q,q∈Achi a ha m → ∀ b∈q.word,b.kind=.H ∨ b.kind=.Y ∨ b.kind=.O := by
  intro m q hq
  obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact formalLetters_of_exceptionZero r.1.2 (substitute_spec _ _ r.property).2.2.1

def bracketFiberLayer (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : RawSeries) (m : ℕ) (x y : ChartTestValue G) (h : G) : A :=
  ((s m).map fun q=>q.multiplier 0 • (∑' g : Fin (m+1)→G,totalBracketFiber C α p q.word g x y h)).sum

variable [Countable G]

theorem bracketFiberLayer_eq (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (s : RawSeries) (m : ℕ) (hs : ∀ q,q∈s m → ∀ b∈q.word,b.kind=.H ∨ b.kind=.Y ∨ b.kind=.O)
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    bracketFiberLayer C α p s m x y h =
      layerEvaluation C α p (d0DerivativeRaw s m) x y h +
      ((s m).map fun q=>q.multiplier 0 • ((signedReplacements d1Replacement q.word).map fun r=>evalCutWord C α p r x y h).sum).sum +
      layerEvaluation C α p (derivativeErrors s m) x y h := by
  dsimp only
  rw [d0DerivativeRaw_layer,derivativeErrors_layer]
  unfold bracketFiberLayer
  generalize hLs : s m = L
  rw [hLs] at hs
  clear hLs
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq := (totalBracketFiber_sum R τ α p hp q.word (hs q (by simp)) q.length_eq x y h).2
    simp only [List.map_cons,List.sum_cons,hq,smul_add,ih (fun q hq=>hs q (by simp [hq]))]
    abel

theorem actual_bracketFiberSeries (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (s : RawSeries) (hc : Controlled s) (hw : ∀ m q,q∈s m → ∀ b∈q.word,b.kind=.H ∨ b.kind=.Y ∨ b.kind=.O)
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    Summable (fun m=>bracketFiberLayer C α p s m x y h) ∧
      (∑' m,bracketFiberLayer C α p s m x y h)=evaluateSeries C α p (derivativeRepresentative s) x y h := by
  dsimp only
  let C := R.connection τ
  have hd : NoDifferentialSeries s := by
    intro m q hq b hb hd
    have he := hw m q hq b hb
    rw [hd] at he
    simp at he
  let X := fun m=>layerEvaluation C α p (d0DerivativeRaw s m) x y h
  let Y := fun m=>((s m).map fun q=>q.multiplier 0 • ((signedReplacements d1Replacement q.word).map fun r=>evalCutWord C α p r x y h).sum).sum
  let Z := fun m=>layerEvaluation C α p (derivativeErrors s m) x y h
  have hx : Summable X := regular_noDifferential_series_summable R τ α p x y h
    ⟨_,(d0DerivativeRaw_certificate s hc).admissible⟩ hd.d0Derivative
  have hz : Summable Z := regular_noDifferential_series_summable R τ α p x y h
    ⟨_,(derivativeErrors_certificate s hc).admissible⟩ hd.derivativeError
  have hy' : Summable (fun m=>Y (m+1)) := by
    have he := regular_noDifferential_series_summable R τ α p x y h
      ⟨_,(d1DerivativeRaw_certificate s hc).admissible⟩ hd.d1Derivative
    change Summable (fun m=>layerEvaluation C α p (d1DerivativeRaw s m) x y h) at he
    simp_rw [d1DerivativeRaw_layer] at he
    exact he
  have hy : Summable Y := (summable_nat_add_iff 1).mp hy'
  have he (m : ℕ) : bracketFiberLayer C α p s m x y h = X m+Y m+Z m := bracketFiberLayer_eq R τ α p hp s m (hw m) x y h
  refine ⟨Summable.congr ((hx.add hy).add hz) (fun m=>(he m).symm),?_⟩
  rw [tsum_congr he]
  rw [(hx.add hy).tsum_add hz,hx.tsum_add hy,hy.tsum_eq_zero_add]
  have hzero : Y 0=0 := d1Layer_zero C α p s x y h
  rw [hzero,zero_add]
  unfold evaluateSeries derivativeRepresentative
  change _ = ∑' m,layerEvaluation C α p (sumRaw (sumRaw (d0DerivativeRaw s) (d1DerivativeRaw s)) (derivativeErrors s) m) x y h
  simp only [sumRaw,layerEvaluation_append]
  change _ = ∑' m,(X m + layerEvaluation C α p (d1DerivativeRaw s m) x y h + Z m)
  simp_rw [d1DerivativeRaw_layer]
  change _ = ∑' m,(X m+Y (m+1)+Z m)
  rw [(hx.add hy').tsum_add hz,hx.tsum_add hy']

theorem actual_Achi_bracketFiberSeries (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (a : Ser) (ha : SeriesBound a 2)
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    Summable (fun m=>bracketFiberLayer C α p (Achi a ha) m x y h) ∧
      (∑' m,bracketFiberLayer C α p (Achi a ha) m x y h)=
      evaluateSeries C α p (derivativeRepresentative (Achi a ha)) x y h :=
  actual_bracketFiberSeries R τ α p hp _ (Achi_controlled a ha) (Achi_formalLetters a ha) x y h

omit [Countable G] in
theorem evaluateSeries_add_noDifferential (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a b : AdmissibleSeries)
    (ha : NoDifferentialSeries a.1) (hb : NoDifferentialSeries b.1)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p (sumRaw a.1 b.1) x y h =
      evaluateSeries (R.connection τ) α p a.1 x y h+evaluateSeries (R.connection τ) α p b.1 x y h := by
  have hs := regular_noDifferential_series_summable R τ α p x y h a ha
  have ht := regular_noDifferential_series_summable R τ α p x y h b hb
  unfold SeriesSummable at hs ht
  unfold evaluateSeries sumRaw
  simp only [List.map_append,List.sum_append]
  rw [hs.tsum_add ht]

theorem actual_squareBracketFiber_errors (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    evaluateSeries C α p (Achi oo bound_const_oo) x y h +
      (∑' m,bracketFiberLayer C α p AW.1 m x y h) + evaluateSeries C α p (mulRaw AW.1 AW.1) x y h =
      evaluateSeries C α p (sumRaw (squareError .x) (squareError .y)) x y h := by
  dsimp only
  let C := R.connection τ
  let a : AdmissibleSeries := ⟨_,Achi_admissible oo bound_const_oo⟩
  let b : AdmissibleSeries := ⟨_,derivativeRepresentative_admissible AW.1 AW_controlled⟩
  let c : AdmissibleSeries := AW.mul AW
  have ha := Achi_noDifferential oo bound_const_oo
  have hb := derivativeRepresentative_noDifferential AW_noDifferential
  have hc := AW_noDifferential.mul AW_noDifferential
  have he := evaluate_squareRepresentative R τ α p x y h
  have hbr := (actual_Achi_bracketFiberSeries R τ α p hp W (SeriesBound_weaken W_bound (by decide)) x y h).2
  change (∑' m,bracketFiberLayer C α p AW.1 m x y h)=evaluateSeries C α p b.1 x y h at hbr
  change evaluateSeries C α p (sumRaw a.1 (sumRaw b.1 c.1)) x y h = _ at he
  have hh := evaluateSeries_add_noDifferential R τ α p a (b.add c) ha (hb.sum hc) x y h
  change evaluateSeries C α p (sumRaw a.1 (sumRaw b.1 c.1)) x y h = _ at hh
  rw [hh] at he
  change evaluateSeries C α p a.1 x y h+evaluateSeries C α p (sumRaw b.1 c.1) x y h = _ at he
  rw [evaluateSeries_add_noDifferential R τ α p b c hb hc] at he
  change evaluateSeries C α p a.1 x y h + (∑' m,bracketFiberLayer C α p AW.1 m x y h)+evaluateSeries C α p c.1 x y h = _
  rw [hbr,add_assoc,he]

theorem actual_contractionBracketFiber_errors (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    (∑' m,bracketFiberLayer C α p Ak.1 m x y h) +
      evaluateSeries C α p (mulRaw AW.1 Ak.1) x y h +
      evaluateSeries C α p (mulRaw Ak.1 AW.1) x y h =
      evaluateSeries C α p (sumRaw (Achi 1 (SeriesBound_weaken bound_const_one (by decide)))
        (sumRaw (contractionError .x) (contractionError .y))) x y h := by
  dsimp only
  let C := R.connection τ
  let a : AdmissibleSeries := ⟨_,derivativeRepresentative_admissible Ak.1 Ak_controlled⟩
  let b := AW.mul Ak
  let c := Ak.mul AW
  have ha := derivativeRepresentative_noDifferential Ak_noDifferential
  have hb := AW_noDifferential.mul Ak_noDifferential
  have hc := Ak_noDifferential.mul AW_noDifferential
  have he := evaluate_contractionRepresentative R τ α p x y h
  have hbr := (actual_Achi_bracketFiberSeries R τ α p hp k (SeriesBound_weaken k_bound (by decide)) x y h).2
  change (∑' m,bracketFiberLayer C α p Ak.1 m x y h)=evaluateSeries C α p a.1 x y h at hbr
  change evaluateSeries C α p (sumRaw a.1 (sumRaw b.1 c.1)) x y h = _ at he
  have hh := evaluateSeries_add_noDifferential R τ α p a (b.add c) ha (hb.sum hc) x y h
  change evaluateSeries C α p (sumRaw a.1 (sumRaw b.1 c.1)) x y h = _ at hh
  rw [hh] at he
  change evaluateSeries C α p a.1 x y h+evaluateSeries C α p (sumRaw b.1 c.1) x y h = _ at he
  rw [evaluateSeries_add_noDifferential R τ α p b c hb hc] at he
  change (∑' m,bracketFiberLayer C α p Ak.1 m x y h)+evaluateSeries C α p b.1 x y h+evaluateSeries C α p c.1 x y h = _
  rw [hbr,add_assoc,he]

end Novikov.PathCalculus
