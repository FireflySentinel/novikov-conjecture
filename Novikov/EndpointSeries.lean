module

public import Novikov.PathEndpointDifferentialBound
public import Novikov.SeriesBracketAssembly

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus

def endpointRaw (a : RawSeries) (s : Side) (left : Bool) : RawSeries :=
  fun m => (a m).map (fun q=>endpointWord q s left)

theorem endpointRaw_admissible {a : RawSeries} (ha : IsAdmissible a) (s : Side) (left : Bool) :
    IsAdmissible (endpointRaw a s left) := by
  obtain ⟨T,c,C,hT,hC,hsize,hw⟩ := ha
  refine ⟨T,c+1,C,hT,hC,by simpa [endpointRaw] using hsize,?_⟩
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw m r hr
  exact ⟨endpointWord_syntax r h₁ s left,h₂,h₃,h₄⟩

theorem operatorWordSign_cases (w : OperatorWord) : operatorWordSign w=1 ∨ operatorWordSign w= -1 := by
  have ha := operatorWordSign_bound w
  rcases le_total 0 (operatorWordSign w) with h|h
  · rw [abs_of_nonneg h] at ha; exact Or.inl ha
  · rw [abs_of_nonpos h] at ha; exact Or.inr (by linarith)

theorem parityRaw_admissible {a : RawSeries} (ha : IsAdmissible a) : IsAdmissible (parityRaw a) := by
  obtain ⟨T,c,C,hT,hC,hsize,hw⟩ := ha
  refine ⟨T,c,C,hT,hC,by simpa [parityRaw] using hsize,?_⟩
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw m r hr
  rcases operatorWordSign_cases r.word with hs|hs
  · simpa [hs] using hw m r hr
  · refine ⟨h₁,?_,?_,?_⟩
    · simpa [hs] using h₂.neg
    · intro u hu ht; simp [hs,h₃ u hu ht]
    · intro l u hu; simpa [hs,coordDerivs_neg] using h₄ l u hu

theorem NoDifferentialSeries.parity {a : RawSeries} (ha : NoDifferentialSeries a) : NoDifferentialSeries (parityRaw a) := by
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact ha m r hr

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instNormedAlgebraRealEndpointSeries : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem endpointRaw_integrable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : AdmissibleSeries) (ha : NoDifferentialSeries a.1)
    (s : Side) (left : Bool) (x y : ChartTestValue G) (h : G) :
    SeriesIntegrable (R.connection τ) α p x y h (endpointRaw a.1 s left) := by
  obtain ⟨T,c,C,hT,hC,hsize,hw⟩ := a.2
  obtain ⟨L,hL,hb⟩ := regular_endpointD_fixedCoefficient_bound R τ x y T hT c
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hshape,hcont,hsupp,_⟩ := hw m r hr
  simp_rw [wordKernel_eq (R.connection τ) α p x y h m (endpointWord r s left)]
  exact evaluateIntegratedWord_integrable (R.connection τ) α p (endpointWord r s left) x y h T _
    (fixedCoefficientMajorant_nonneg _ hL _ _ _) (fun u hu g=>hb m r hshape (ha m r hr) u hu g s left) hcont.continuousOn hsupp

theorem endpointRaw_absoluteSummable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : AdmissibleSeries) (ha : NoDifferentialSeries a.1)
    (s : Side) (left : Bool) (x y : ChartTestValue G) (h : G) :
    Summable (fun m=>((endpointRaw a.1 s left m).map fun q=>‖evaluateIntegratedWord (R.connection τ) α p q x y h‖).sum) := by
  obtain ⟨T,c,C,hT,hC,hsize,hw⟩ := a.2
  let b : AdmissibleSeries := ⟨_,endpointRaw_admissible a.2 s left⟩
  apply evaluateSeries_summable_of_supported_coefficient_bound (s:=b)
  intro T hT
  obtain ⟨L,hL,hb⟩ := regular_endpointD_fixedCoefficient_bound R τ x y T hT c
  refine ⟨L,hL,9*(c+1)+2,?_⟩
  intro m q hq u hu g
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact hb m r (hw m r hr).1 (ha m r hr) u hu g s left

theorem endpointRaw_summable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : AdmissibleSeries) (ha : NoDifferentialSeries a.1)
    (s : Side) (left : Bool) (x y : ChartTestValue G) (h : G) :
    SeriesSummable (R.connection τ) α p x y h (endpointRaw a.1 s left) := by
  have hs := endpointRaw_absoluteSummable R τ α p a ha s left x y h
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs
  intro m
  induction endpointRaw a.1 s left m with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

variable [Countable G]

omit [Countable G] in
theorem cutoff_totalBracketFiber_endpoints {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (w : OperatorWord) (hm : wordIntervals w=m) (g : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) :
    let q := cutoffIntegratedWord w hm
    totalBracketFiber C α p w g x y h =
      (wordFiber C α p (endpointWord q .x true) g x y h-operatorWordSign w • wordFiber C α p (endpointWord q .x false) g x y h)+
      (wordFiber C α p (endpointWord q .y true) g x y h-operatorWordSign w • wordFiber C α p (endpointWord q .y false) g x y h) := by
  dsimp only
  unfold totalBracketFiber
  rw [wordFiber_eq,wordFiber_eq,wordFiber_eq,wordFiber_eq]
  simp only [endpointWord,cutoffIntegratedWord,Bool.false_eq_true,ite_true,ite_false]
  let F (s : Side) (left : Bool) := fun u : Times m=>cutoff (totalTime u)*wordScalar C
    (if left then ⟨.D,s⟩::w else w++[⟨.D,s⟩]) u g x y
  have hF (s : Side) (left : Bool) : IntegrableOn (F s left) (orthant m) := cutoff_wordScalar_integrable C _ g x y
  let c := operatorWordSign w
  have he : (∫ u in orthant m, cutoff (totalTime u)*((wordScalar C (⟨.D,.x⟩::w) u g x y-c*wordScalar C (w++[⟨.D,.x⟩]) u g x y)+
      (wordScalar C (⟨.D,.y⟩::w) u g x y-c*wordScalar C (w++[⟨.D,.y⟩]) u g x y))) =
      ∫ u in orthant m,(F .x true u-c*F .x false u)+(F .y true u-c*F .y false u) := by
    congr 1
    funext u
    dsimp [F]
    ring
  rw [he]
  have h₁ := integral_sub (hF .x true) ((hF .x false).const_mul c)
  have h₂ := integral_sub (hF .y true) ((hF .y false).const_mul c)
  have ht := integral_add ((hF .x true).sub ((hF .x false).const_mul c)) ((hF .y true).sub ((hF .y false).const_mul c))
  change (∫ u in orthant m,(F .x true u-c*F .x false u)+(F .y true u-c*F .y false u)) =
    (∫ u in orthant m,F .x true u-c*F .x false u)+(∫ u in orthant m,F .y true u-c*F .y false u) at ht
  rw [ht,h₁,h₂,integral_const_mul,integral_const_mul]
  have hcalc (a b d e c : ℝ) (z : A) :
      (((a-c*b)+(d-c*e):ℝ):ℂ) • z =
        (((a:ℝ):ℂ)•z-c•((b:ℝ):ℂ)•z)+(((d:ℝ):ℂ)•z-c•((e:ℝ):ℂ)•z) := by
    change ((a-c*b)+(d-c*e)) • z = (a•z-c•(b•z))+(d•z-c•(e•z))
    rw [add_smul,sub_smul,sub_smul,mul_smul,mul_smul]
  exact hcalc _ _ _ _ _ _

theorem cutoff_totalBracketFiber_sum_endpoints {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (w : OperatorWord) (hm : wordIntervals w=m)
    (hd : noDifferentialWord w) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let q := cutoffIntegratedWord w hm
    (∑' g : Fin (m+1)→G,totalBracketFiber C α p w g x y h) =
      (evaluateIntegratedWord C α p (endpointWord q .x true) x y h-operatorWordSign w • evaluateIntegratedWord C α p (endpointWord q .x false) x y h)+
      (evaluateIntegratedWord C α p (endpointWord q .y true) x y h-operatorWordSign w • evaluateIntegratedWord C α p (endpointWord q .y false) x y h) := by
  dsimp only
  let C := R.connection τ
  let q := cutoffIntegratedWord w hm
  let c := wordWeight w+wordExceptions w
  have hc : SyntaxBound c q.word := by change wordExceptions w≤wordWeight w+wordExceptions w ∧ wordWeight w≤wordIntervals w+(wordWeight w+wordExceptions w); omega
  obtain ⟨L,hL,hb⟩ := regular_endpointD_fixedCoefficient_bound R τ x y 7 (by norm_num) c
  let F (s : Side) (left : Bool) := fun g : Fin (m+1)→G=>wordFiber C α p (endpointWord q s left) g x y h
  have hF (s : Side) (left : Bool) : Summable (F s left) ∧ evaluateIntegratedWord C α p (endpointWord q s left) x y h = ∑' g,F s left g := by
    have he := evaluateIntegratedWord_groupInterchange_summable_of_bound C α p (endpointWord q s left) x y h 7 _
      (fixedCoefficientMajorant_nonneg _ hL _ _ _)
      (cutoff_smooth.continuous.comp (continuous_finsetSum _ fun i _=>continuous_apply i)).continuousOn (fun _ _ ht=>cutoff_zero ht.le)
      (fun u hu g=>hb m q hc hd u hu g s left)
    exact ⟨he.1.of_norm,he.2⟩
  let a := operatorWordSign w
  change (∑' g : Fin (m+1)→G,totalBracketFiber C α p w g x y h) = _
  have he (g : Fin (m+1)→G) : totalBracketFiber C α p w g x y h = (F .x true g-a•F .x false g)+(F .y true g-a•F .y false g) :=
    cutoff_totalBracketFiber_endpoints C α p w hm g x y h
  rw [tsum_congr he]
  have hx := (hF .x true).1.sub ((hF .x false).1.const_smul a)
  have hy := (hF .y true).1.sub ((hF .y false).1.const_smul a)
  rw [hx.tsum_add hy,(hF .x true).1.tsum_sub ((hF .x false).1.const_smul a),
    (hF .y true).1.tsum_sub ((hF .y false).1.const_smul a),(hF .x false).1.tsum_const_smul,(hF .y false).1.tsum_const_smul]
  rw [← (hF .x true).2,← (hF .x false).2,← (hF .y true).2,← (hF .y false).2]

theorem Achi_multiplier_cutoff (a : Ser) (ha : SeriesBound a 2) (m : ℕ) (q : IntegratedWord m) (hq : q∈Achi a ha m) :
    q.multiplier = fun u=>q.multiplier 0*cutoff (totalTime u) := by
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  funext u
  simp [substituteWord,cutMultiplier,totalTime,cutoff_one (by norm_num : (0:ℝ)≤6)]

omit [CompleteSpace A] [Countable G] in
theorem endpointWord_scaledCutoff {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (hq : q.multiplier = fun u=>q.multiplier 0*cutoff (totalTime u))
    (s : Side) (left : Bool) (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p (endpointWord q s left) x y h =
      q.multiplier 0 • evaluateIntegratedWord C α p (endpointWord (cutoffIntegratedWord q.word q.length_eq) s left) x y h := by
  rw [← evaluateIntegratedWord_scalar]
  have he : endpointWord q s left = {endpointWord (cutoffIntegratedWord q.word q.length_eq) s left with multiplier:=fun u=>q.multiplier 0*(endpointWord (cutoffIntegratedWord q.word q.length_eq) s left).multiplier u} := by
    cases q with
    | mk w hlen φ =>
      cases left <;> simp only [endpointWord,cutoffIntegratedWord] at hq ⊢
      all_goals congr
  rw [he]

theorem bracketFiberLayer_endpoint_eval (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : RawSeries) (m : ℕ)
    (hd : ∀ q,q∈s m → noDifferentialWord q.word) (hmult : ∀ q,q∈s m → q.multiplier=fun u=>q.multiplier 0*cutoff (totalTime u))
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    bracketFiberLayer C α p s m x y h =
      (layerEvaluation C α p (endpointRaw s .x true m) x y h-layerEvaluation C α p (endpointRaw (parityRaw s) .x false m) x y h)+
      (layerEvaluation C α p (endpointRaw s .y true m) x y h-layerEvaluation C α p (endpointRaw (parityRaw s) .y false m) x y h) := by
  dsimp only
  let C := R.connection τ
  have he (q : IntegratedWord m) (hq : q∈s m) :
      q.multiplier 0 • (∑' g : Fin (m+1)→G,totalBracketFiber C α p q.word g x y h) =
      (evaluateIntegratedWord C α p (endpointWord q .x true) x y h-
        evaluateIntegratedWord C α p (endpointWord {q with multiplier:=fun u=>operatorWordSign q.word*q.multiplier u} .x false) x y h)+
      (evaluateIntegratedWord C α p (endpointWord q .y true) x y h-
        evaluateIntegratedWord C α p (endpointWord {q with multiplier:=fun u=>operatorWordSign q.word*q.multiplier u} .y false) x y h) := by
    rw [cutoff_totalBracketFiber_sum_endpoints R τ α p q.word q.length_eq (hd q hq)]
    have hscale (k : Side) : endpointWord {q with multiplier:=fun u=>operatorWordSign q.word*q.multiplier u} k false =
        {endpointWord q k false with multiplier:=fun u=>operatorWordSign q.word*(endpointWord q k false).multiplier u} := rfl
    rw [hscale .x,hscale .y,evaluateIntegratedWord_scalar,evaluateIntegratedWord_scalar,
      endpointWord_scaledCutoff C α p q (hmult q hq) .x true,endpointWord_scaledCutoff C α p q (hmult q hq) .x false,
      endpointWord_scaledCutoff C α p q (hmult q hq) .y true,endpointWord_scaledCutoff C α p q (hmult q hq) .y false]
    simp only [smul_add,smul_sub,smul_smul,mul_comm]
    rfl
  unfold bracketFiberLayer layerEvaluation endpointRaw parityRaw
  simp only [List.map_map,Function.comp_def]
  generalize hL : s m = L
  rw [hL] at he
  clear hL
  induction L with
  | nil => simp
  | cons q L ih =>
    change q.multiplier 0 • (∑' g : Fin (m+1)→G,totalBracketFiber C α p q.word g x y h) + _ = _
    simp only [List.map_cons,List.sum_cons]
    rw [he q (by simp)]
    have hr := ih (fun q hq=>he q (by simp [hq]))
    let E (q : IntegratedWord m) (s : Side) (left : Bool) := evaluateIntegratedWord C α p
      (endpointWord (if left then q else {q with multiplier:=fun u=>operatorWordSign q.word*q.multiplier u}) s left) x y h
    let S (s : Side) (left : Bool) := (L.map fun q=>E q s left).sum
    let B := (L.map fun q=>q.multiplier 0 • (∑' g : Fin (m+1)→G,totalBracketFiber C α p q.word g x y h)).sum
    change B = (S .x true-S .x false)+(S .y true-S .y false) at hr
    change ((E q .x true-E q .x false)+(E q .y true-E q .y false))+B =
      ((E q .x true+S .x true)-(E q .x false+S .x false))+
      ((E q .y true+S .y true)-(E q .y false+S .y false))
    rw [hr]
    abel

theorem actual_Achi_endpointBracket (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (a : Ser) (ha : SeriesBound a 2) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let s := Achi a ha
    (evaluateSeries C α p (endpointRaw s .x true) x y h-evaluateSeries C α p (endpointRaw (parityRaw s) .x false) x y h)+
    (evaluateSeries C α p (endpointRaw s .y true) x y h-evaluateSeries C α p (endpointRaw (parityRaw s) .y false) x y h) =
    evaluateSeries C α p (derivativeRepresentative s) x y h := by
  dsimp only
  let C := R.connection τ
  let s : AdmissibleSeries := ⟨Achi a ha,Achi_admissible a ha⟩
  let t : AdmissibleSeries := ⟨parityRaw s.1,parityRaw_admissible s.2⟩
  have hd := Achi_noDifferential a ha
  have hx := endpointRaw_summable R τ α p s hd .x true x y h
  have hxr := endpointRaw_summable R τ α p t hd.parity .x false x y h
  have hy := endpointRaw_summable R τ α p s hd .y true x y h
  have hyr := endpointRaw_summable R τ α p t hd.parity .y false x y h
  have he := (actual_Achi_bracketFiberSeries R τ α p hp a ha x y h).2
  have hL (m : ℕ) := bracketFiberLayer_endpoint_eval R τ α p s.1 m (hd m) (Achi_multiplier_cutoff a ha m) x y h
  change (∑' m,bracketFiberLayer C α p s.1 m x y h)=_ at he
  rw [tsum_congr hL] at he
  change Summable (fun m=>layerEvaluation C α p (endpointRaw s.1 .x true m) x y h) at hx
  change Summable (fun m=>layerEvaluation C α p (endpointRaw t.1 .x false m) x y h) at hxr
  change Summable (fun m=>layerEvaluation C α p (endpointRaw s.1 .y true m) x y h) at hy
  change Summable (fun m=>layerEvaluation C α p (endpointRaw t.1 .y false m) x y h) at hyr
  rw [(hx.sub hxr).tsum_add (hy.sub hyr),hx.tsum_sub hxr,hy.tsum_sub hyr] at he
  exact he

end Novikov.PathCalculus
