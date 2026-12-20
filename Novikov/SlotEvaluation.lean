module

public import Novikov.ZeroFaceInterchange
public import Novikov.DefectConvergence

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory Set
open scoped NNReal BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instNormedAlgebraRealSlotEvaluation : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def wordFiber {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord m) (g : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) : A :=
  ∫ u in orthant m, ((q.multiplier u:ℝ):ℂ) • evaluateTerm C α p q u g x y h

omit [Countable G] in
theorem wordFiber_eq {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord m) (g : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) :
    wordFiber C α p q g x y h =
      (((∫ u in orthant m, q.multiplier u*wordScalar C q.word u g x y):ℝ):ℂ) • coefficientAt α p (List.ofFn g) h := by
  unfold wordFiber
  let b := coefficientAt α p (List.ofFn g) h
  have he (u : Times m) :
      ((q.multiplier u:ℝ):ℂ) • evaluateTerm C α p q u g x y h =
        (q.multiplier u*wordScalar C q.word u g x y) • b := by
    change ((q.multiplier u:ℝ):ℂ) • ((wordScalar C q.word u g x y:ℝ):ℂ) • b = _
    rw [smul_smul,← Complex.ofReal_mul]
    rfl
  simp_rw [he]
  rw [integral_smul_const]
  rfl

def zeroFaceFiber {n : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord (n+1)) (i : Fin (n+1)) (g : Fin (n+2)→G) (x y : ChartTestValue G) (h : G) : A :=
  ∫ v in orthant n, ((cutoff (totalTime v):ℝ):ℂ) • evaluateTerm C α p q (i.insertNth 0 v) g x y h

omit [Countable G] in
theorem zeroFaceFiber_eq {n : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord (n+1)) (i : Fin (n+1)) (g : Fin (n+2)→G) (x y : ChartTestValue G) (h : G) :
    zeroFaceFiber C α p q i g x y h =
      (((∫ v in orthant n, cutoff (totalTime v)*wordScalar C q.word (i.insertNth 0 v) g x y):ℝ):ℂ) • coefficientAt α p (List.ofFn g) h := by
  unfold zeroFaceFiber
  let b := coefficientAt α p (List.ofFn g) h
  have he (v : Times n) :
      ((cutoff (totalTime v):ℝ):ℂ) • evaluateTerm C α p q (i.insertNth 0 v) g x y h =
        (cutoff (totalTime v)*wordScalar C q.word (i.insertNth 0 v) g x y) • b := by
    change ((cutoff (totalTime v):ℝ):ℂ) • ((wordScalar C q.word (i.insertNth 0 v) g x y:ℝ):ℂ) • b = _
    rw [smul_smul,← Complex.ofReal_mul]
    rfl
  simp_rw [he]
  rw [integral_smul_const]
  rfl

def slotFiber {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : WordSlot) (g : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) : A :=
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  (((∫ u in orthant m, cutoff (totalTime u) *
    (slotBracketAux C .x [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a +
     slotBracketAux C .y [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a)):ℝ):ℂ) • coefficientAt α p (List.ofFn g) h

def cutoffIntegratedWord {m : ℕ} (w : OperatorWord) (hw : wordIntervals w=m) : IntegratedWord m :=
  ⟨w,hw,fun u=>cutoff (totalTime u)⟩

def cutoffDerivativeWord {m : ℕ} (w : OperatorWord) (hw : wordIntervals w=m) : IntegratedWord m :=
  ⟨w,hw,fun u=>deriv cutoff (totalTime u)⟩

theorem wordFiber_noDifferential_summable {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (q : IntegratedWord m)
    (x y : ChartTestValue G) (h : G) (hd : noDifferentialWord q.word)
    (T : ℝ) (hT : 0≤T) (hcont : ContinuousOn q.multiplier (orthant m))
    (hsupp : ∀ u∈orthant m, T<totalTime u → q.multiplier u=0) :
    Summable (fun g : Fin (m+1)→G => wordFiber (R.connection τ) α p q g x y h) ∧
      evaluateIntegratedWord (R.connection τ) α p q x y h =
        ∑' g : Fin (m+1)→G, wordFiber (R.connection τ) α p q g x y h := by
  let c := wordWeight q.word+wordExceptions q.word
  have hc : SyntaxBound c q.word := by unfold SyntaxBound c; omega
  obtain ⟨L,hL,hbound⟩ := regular_noDifferential_fixedCoefficient_bound R x y T hT c
  obtain ⟨hs,he⟩ := evaluateIntegratedWord_groupInterchange_summable_of_bound (R.connection τ) α p q x y h T _
    (fixedCoefficientMajorant_nonneg L (by linarith) _ _ _) hcont hsupp (hbound τ m q hc hd)
  exact ⟨hs.of_norm,he⟩

theorem cutoffWordFiber_noDifferential_summable {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (w : OperatorWord) (hw : wordIntervals w=m)
    (x y : ChartTestValue G) (h : G) (hd : noDifferentialWord w) :
    Summable (fun g : Fin (m+1)→G => wordFiber (R.connection τ) α p (cutoffIntegratedWord w hw) g x y h) ∧
      evaluateIntegratedWord (R.connection τ) α p (cutoffIntegratedWord w hw) x y h =
        ∑' g : Fin (m+1)→G, wordFiber (R.connection τ) α p (cutoffIntegratedWord w hw) g x y h :=
  wordFiber_noDifferential_summable R τ α p _ x y h hd 7 (by norm_num)
    (cutoff_smooth.continuous.comp (continuous_finsetSum _ fun i _=>continuous_apply i)).continuousOn
    (fun _ _ ht => cutoff_zero ht.le)

theorem derivWordFiber_noDifferential_summable {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (w : OperatorWord) (hw : wordIntervals w=m)
    (x y : ChartTestValue G) (h : G) (hd : noDifferentialWord w) :
    Summable (fun g : Fin (m+1)→G => wordFiber (R.connection τ) α p (cutoffDerivativeWord w hw) g x y h) ∧
      evaluateIntegratedWord (R.connection τ) α p (cutoffDerivativeWord w hw) x y h =
        ∑' g : Fin (m+1)→G, wordFiber (R.connection τ) α p (cutoffDerivativeWord w hw) g x y h :=
  wordFiber_noDifferential_summable R τ α p _ x y h hd 7 (by norm_num)
    ((cutoff_smooth.continuous_deriv (by simp)).comp (continuous_finsetSum _ fun i _=>continuous_apply i)).continuousOn
    (fun _ _ ht => cutoff_deriv_zero_of_gt ht)

def slotIntervalWord (a : WordSlot) (k : IntervalKind) : OperatorWord :=
  a.leftWord++[⟨intervalOperatorKind k,a.letter.side⟩]++a.rightWord

theorem slotIntervalWord_length (a : WordSlot) (k : IntervalKind) (ha : a.letter.kind.intervalCount=1) :
    wordIntervals (slotIntervalWord a k) = wordIntervals (a.leftWord++[a.letter]++a.rightWord) := by
  unfold slotIntervalWord
  simp only [wordIntervals_append,show wordIntervals [⟨intervalOperatorKind k,a.letter.side⟩]=1 from intervalOperatorKind_count k,
    show wordIntervals [a.letter]=1 from ha]

theorem slotIntervalWord_noDifferential (a : WordSlot) (k : IntervalKind)
    (hl : noDifferentialWord a.leftWord) (hr : noDifferentialWord a.rightWord) :
    noDifferentialWord (slotIntervalWord a k) := by
  apply noDifferential_append (noDifferential_append hl _) hr
  cases k <;> simp [noDifferentialWord,intervalOperatorKind]

omit [Countable G] in
theorem slotFiber_H_eq {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : WordSlot)
    (ha : a.letter.kind=.H) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (hl : noDifferentialWord a.leftWord) (hr : noDifferentialWord a.rightWord)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let i := intervalPosition a.leftWord a.rightWord a.letter hi hlen
    let qY := cutoffIntegratedWord (slotIntervalWord a .Y) ((slotIntervalWord_length a .Y hi).trans hlen)
    let qK := cutoffIntegratedWord (slotIntervalWord a .K) ((slotIntervalWord_length a .K hi).trans hlen)
    let dK := cutoffDerivativeWord (slotIntervalWord a .K) ((slotIntervalWord_length a .K hi).trans hlen)
    slotFiber C α p a g x y h = a.sign • (wordFiber C α p qY g x y h-zeroFaceFiber C α p qK i g x y h-wordFiber C α p dK g x y h) := by
  dsimp only
  rw [slotFiber,wordFiber_eq,zeroFaceFiber_eq,wordFiber_eq]
  have he := slot_H_integral_allTimes R τ a ha hlen hl hr g x y
  dsimp only at he
  rw [he]
  simp only [cutoffIntegratedWord,cutoffDerivativeWord,slotIntervalWord,intervalOperatorKind]
  have hh (a b c d : ℝ) (z : A) : ((a*(b-c-d):ℝ):ℂ) • z = a • ((b:ℂ)•z-(c:ℂ)•z-(d:ℂ)•z) := by
    change (a*(b-c-d)) • z = a • (b•z-c•z-d•z)
    rw [mul_smul,sub_smul,sub_smul]
  exact hh _ _ _ _ _

def slotCurvatureWord (a : WordSlot) (k : Side) (before : Bool) : OperatorWord :=
  a.leftWord++(if before then [⟨.O,k⟩,⟨.H,a.letter.side⟩] else [⟨.H,a.letter.side⟩,⟨.O,k⟩])++a.rightWord

theorem slotCurvatureWord_length (a : WordSlot) (k : Side) (before : Bool) (ha : a.letter.kind.intervalCount=1) :
    wordIntervals (slotCurvatureWord a k before) = wordIntervals (a.leftWord++[a.letter]++a.rightWord) := by
  unfold slotCurvatureWord
  cases before <;> simp only [Bool.false_eq_true,ite_false,ite_true,wordIntervals_append,show wordIntervals [a.letter]=1 from ha]
  all_goals rfl

theorem slotCurvatureWord_noDifferential (a : WordSlot) (k : Side) (before : Bool)
    (hl : noDifferentialWord a.leftWord) (hr : noDifferentialWord a.rightWord) :
    noDifferentialWord (slotCurvatureWord a k before) := by
  apply noDifferential_append (noDifferential_append hl _) hr
  cases before <;> simp [noDifferentialWord]

omit [Countable G] in
theorem slotFiber_Y_eq {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : WordSlot)
    (ha : a.letter.kind=.Y) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (hl : noDifferentialWord a.leftWord) (hr : noDifferentialWord a.rightWord)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let q := fun (k : Side) (b : Bool) => cutoffIntegratedWord (slotCurvatureWord a k b) ((slotCurvatureWord_length a k b hi).trans hlen)
    let dL := cutoffDerivativeWord (slotIntervalWord a .L) ((slotIntervalWord_length a .L hi).trans hlen)
    slotFiber C α p a g x y h = a.sign • ((wordFiber C α p (q .x true) g x y h-wordFiber C α p (q .x false) g x y h)+
      (wordFiber C α p (q .y true) g x y h-wordFiber C α p (q .y false) g x y h)+
      ((if a.letter.side = .x then -1 else 1) : ℝ) • wordFiber C α p dL g x y h) := by
  dsimp only
  rw [slotFiber,wordFiber_eq,wordFiber_eq,wordFiber_eq,wordFiber_eq,wordFiber_eq]
  have he := slot_Y_integral_allTimes R τ a ha hlen hl hr g x y
  dsimp only at he
  rw [he]
  simp only [cutoffIntegratedWord,cutoffDerivativeWord,slotIntervalWord,slotCurvatureWord,intervalOperatorKind,
    Bool.false_eq_true,ite_false,ite_true]
  have hh (a b c d e f k : ℝ) (z : A) : ((a*((b-c)+(d-e)+k*f):ℝ):ℂ) • z =
      a • (((b:ℂ)•z-(c:ℂ)•z)+((d:ℂ)•z-(e:ℂ)•z)+k • ((f:ℂ)•z)) := by
    change (a*((b-c)+(d-e)+k*f)) • z = a • ((b•z-c•z)+(d•z-e•z)+k • (f•z))
    rw [mul_smul,add_smul,add_smul,sub_smul,sub_smul,mul_smul]
  exact hh _ _ _ _ _ _ _ _

theorem zeroFaceFiber_sum {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : OperatorWord) (hl : noDifferentialWord l) (hr : noDifferentialWord r)
    (hlen : wordIntervals l+wordIntervals r=n) (x y : ChartTestValue G) (h : G) :
    let Q : IntegratedWord (n+1) := cutoffIntegratedWord (l++[⟨.K,s⟩]++r)
      (by rw [wordIntervals_append,wordIntervals_append,show wordIntervals [⟨.K,s⟩]=1 from rfl]; omega)
    let E : IntegratedWord n := cutoffIntegratedWord (l++r) (by simpa only [wordIntervals_append] using hlen)
    let i : Fin (n+1) := ⟨wordIntervals l,by omega⟩
    Summable (fun g : Fin (n+2)→G => zeroFaceFiber (R.connection τ) α p Q i g x y h) ∧
      (∑' g : Fin (n+2)→G, zeroFaceFiber (R.connection τ) α p Q i g x y h) =
      evaluateIntegratedWord (R.connection τ) α p E x y h := by
  dsimp only
  let C := R.connection τ
  let i : Fin (n+1) := ⟨wordIntervals l,by omega⟩
  let Q : IntegratedWord (n+1) := cutoffIntegratedWord (l++[⟨.K,s⟩]++r)
    (by rw [wordIntervals_append,wordIntervals_append,show wordIntervals [⟨.K,s⟩]=1 from rfl]; omega)
  let E : IntegratedWord n := cutoffIntegratedWord (l++r) (by simpa only [wordIntervals_append] using hlen)
  have hd : noDifferentialWord Q.word := noDifferential_append (noDifferential_append hl (by simp [noDifferentialWord])) hr
  have hs := zeroFaceInterchange_summable R τ α p Q i x y h hd
  change Summable (fun g => zeroFaceFiber C α p Q i g x y h) ∧
    (∑' g, zeroFaceFiber C α p Q i g x y h) = evaluateIntegratedWord C α p E x y h
  refine ⟨hs.1.of_norm,?_⟩
  unfold zeroFaceFiber
  rw [← hs.2]
  unfold evaluateIntegratedWord
  apply setIntegral_congr_fun (orthant_measurable n)
  intro v hv
  change ((cutoff (totalTime v):ℝ):ℂ) • (∑' g : Fin (n+2)→G,evaluateTerm C α p Q (i.insertNth 0 v) g x y h) =
    ((cutoff (totalTime v):ℝ):ℂ) • (∑' g : Fin (n+1)→G,evaluateTerm C α p E v g x y h)
  congr 1
  have he := evaluate_K_zeroFace_groupSum R τ s α p hp l r hl hr hlen v hv x y h
  exact he

theorem slotFiber_H_sum {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p) (a : WordSlot)
    (ha : a.letter.kind=.H) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (hl : noDifferentialWord a.leftWord) (hr : noDifferentialWord a.rightWord)
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let qY := cutoffIntegratedWord (slotIntervalWord a .Y) ((slotIntervalWord_length a .Y hi).trans hlen)
    let dK := cutoffDerivativeWord (slotIntervalWord a .K) ((slotIntervalWord_length a .K hi).trans hlen)
    let E : IntegratedWord n := cutoffIntegratedWord (a.leftWord++a.rightWord) (by rw [wordIntervals_append]; rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from hi] at hlen; omega)
    Summable (fun g : Fin (n+2)→G => slotFiber C α p a g x y h) ∧
      (∑' g : Fin (n+2)→G, slotFiber C α p a g x y h) = a.sign •
      (evaluateIntegratedWord C α p qY x y h-evaluateIntegratedWord C α p E x y h-evaluateIntegratedWord C α p dK x y h) := by
  dsimp only
  let C := R.connection τ
  let hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  have hlen' : wordIntervals a.leftWord+wordIntervals a.rightWord=n := by
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from hi] at hlen
    omega
  let i := intervalPosition a.leftWord a.rightWord a.letter hi hlen
  let qY := cutoffIntegratedWord (slotIntervalWord a .Y) ((slotIntervalWord_length a .Y hi).trans hlen)
  let qK := cutoffIntegratedWord (slotIntervalWord a .K) ((slotIntervalWord_length a .K hi).trans hlen)
  let dK := cutoffDerivativeWord (slotIntervalWord a .K) ((slotIntervalWord_length a .K hi).trans hlen)
  let E : IntegratedWord n := cutoffIntegratedWord (a.leftWord++a.rightWord) (by rwa [wordIntervals_append])
  obtain ⟨hY,hYe⟩ := cutoffWordFiber_noDifferential_summable R τ α p (slotIntervalWord a .Y) _ x y h (slotIntervalWord_noDifferential a .Y hl hr)
  obtain ⟨hK,hKe⟩ := derivWordFiber_noDifferential_summable R τ α p (slotIntervalWord a .K) _ x y h (slotIntervalWord_noDifferential a .K hl hr)
  obtain ⟨hF,hFe⟩ := zeroFaceFiber_sum R τ a.letter.side α p hp a.leftWord a.rightWord hl hr hlen' x y h
  have he (g : Fin (n+2)→G) : slotFiber C α p a g x y h = a.sign • (wordFiber C α p qY g x y h-
      zeroFaceFiber C α p qK i g x y h-wordFiber C α p dK g x y h) :=
    slotFiber_H_eq R τ α p a ha hlen hl hr g x y h
  change Summable (fun g => wordFiber C α p qY g x y h) at hY
  change Summable (fun g => wordFiber C α p dK g x y h) at hK
  change Summable (fun g => zeroFaceFiber C α p qK i g x y h) at hF
  refine ⟨(Summable.congr (hY.sub hF |>.sub hK |>.const_smul a.sign) (fun g=> (he g).symm)),?_⟩
  change (∑' g : Fin (n+2)→G,slotFiber C α p a g x y h)=_
  rw [tsum_congr he]
  change (∑' g, a.sign • (wordFiber C α p qY g x y h-zeroFaceFiber C α p qK i g x y h-wordFiber C α p dK g x y h)) = _
  rw [((hY.sub hF).sub hK).tsum_const_smul,(hY.sub hF).tsum_sub hK,hY.tsum_sub hF]
  change (∑' g : Fin (n+2)→G, zeroFaceFiber C α p qK i g x y h)=evaluateIntegratedWord C α p E x y h at hFe
  rw [← hYe,← hKe,hFe]

theorem slotFiber_Y_sum {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : WordSlot)
    (ha : a.letter.kind=.Y) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (hl : noDifferentialWord a.leftWord) (hr : noDifferentialWord a.rightWord)
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let q := fun (k : Side) (b : Bool) => cutoffIntegratedWord (slotCurvatureWord a k b) ((slotCurvatureWord_length a k b hi).trans hlen)
    let dL := cutoffDerivativeWord (slotIntervalWord a .L) ((slotIntervalWord_length a .L hi).trans hlen)
    Summable (fun g : Fin (n+2)→G => slotFiber C α p a g x y h) ∧
      (∑' g : Fin (n+2)→G,slotFiber C α p a g x y h) =
      a.sign • ((evaluateIntegratedWord C α p (q .x true) x y h-evaluateIntegratedWord C α p (q .x false) x y h)+
      (evaluateIntegratedWord C α p (q .y true) x y h-evaluateIntegratedWord C α p (q .y false) x y h)+
      ((if a.letter.side = .x then -1 else 1) : ℝ) • evaluateIntegratedWord C α p dL x y h) := by
  dsimp only
  let C := R.connection τ
  let hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let q := fun (k : Side) (b : Bool) => cutoffIntegratedWord (slotCurvatureWord a k b) ((slotCurvatureWord_length a k b hi).trans hlen)
  let dL := cutoffDerivativeWord (slotIntervalWord a .L) ((slotIntervalWord_length a .L hi).trans hlen)
  let c : ℝ := if a.letter.side=.x then -1 else 1
  have hQ (k : Side) (b : Bool) := cutoffWordFiber_noDifferential_summable R τ α p (slotCurvatureWord a k b)
    ((slotCurvatureWord_length a k b hi).trans hlen) x y h (slotCurvatureWord_noDifferential a k b hl hr)
  obtain ⟨hL,hLe⟩ := derivWordFiber_noDifferential_summable R τ α p (slotIntervalWord a .L) _ x y h (slotIntervalWord_noDifferential a .L hl hr)
  let F (k : Side) (b : Bool) := fun g : Fin (n+2)→G => wordFiber C α p (q k b) g x y h
  let E := fun g : Fin (n+2)→G => wordFiber C α p dL g x y h
  have hF (k : Side) (b : Bool) : Summable (F k b) := (hQ k b).1
  have hE : Summable E := hL
  have he (g : Fin (n+2)→G) : slotFiber C α p a g x y h =
    a.sign • ((F .x true g-F .x false g)+(F .y true g-F .y false g)+c • E g) :=
    slotFiber_Y_eq R τ α p a ha hlen hl hr g x y h
  have hx := (hF .x true).sub (hF .x false)
  have hy := (hF .y true).sub (hF .y false)
  have hs := (hx.add hy).add (hE.const_smul c)
  refine ⟨Summable.congr (hs.const_smul a.sign) (fun g=> (he g).symm),?_⟩
  change (∑' g : Fin (n+2)→G,slotFiber C α p a g x y h)=_
  rw [tsum_congr he]
  change (∑' g : Fin (n+2)→G, a.sign • ((F .x true g-F .x false g)+(F .y true g-F .y false g)+c•E g)) = _
  rw [hs.tsum_const_smul,(hx.add hy).tsum_add (hE.const_smul c),hx.tsum_add hy,
    (hF .x true).tsum_sub (hF .x false),(hF .y true).tsum_sub (hF .y false),hE.tsum_const_smul]
  change evaluateIntegratedWord C α p dL x y h = (∑' g, E g) at hLe
  rw [← (hQ .x true).2,← (hQ .x false).2,← (hQ .y true).2,← (hQ .y false).2,← hLe]

end Novikov.PathCalculus
