module

public import Novikov.PathSlotIBP
public import Novikov.PathZeroFaceGeneral

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal ContDiff

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathIntegratedInterchange : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem wordFiber_general_summable {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (q : IntegratedWord m)
    (x y : ChartTestValue G) (h : G) (T : ℝ) (hT : 0≤T)
    (hcont : ContinuousOn q.multiplier (orthant m))
    (hsupp : ∀ u∈orthant m, T<totalTime u → q.multiplier u=0) :
    Summable (fun g : Fin (m+1)→G => wordFiber (R.connection τ) α p q g x y h) ∧
      evaluateIntegratedWord (R.connection τ) α p q x y h =
        ∑' g : Fin (m+1)→G, wordFiber (R.connection τ) α p q g x y h := by
  let c := wordWeight q.word+wordExceptions q.word
  have hc : SyntaxBound c q.word := by unfold SyntaxBound c; omega
  obtain ⟨L,hL,hbound⟩ := regular_general_fixedCoefficient_bound R x y T hT c
  obtain ⟨hs,he⟩ := evaluateIntegratedWord_groupInterchange_summable_of_bound (R.connection τ) α p q x y h T _
    (fixedCoefficientMajorant_nonneg L hL _ _ _) hcont hsupp (hbound τ m q hc)
  exact ⟨hs.of_norm,he⟩

def slotBracketLeft {m : ℕ} (s : Side) (a : WordSlot)
    (ha : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ) : IntegratedWord m :=
  ⟨a.leftWord++[⟨.D,s⟩,a.letter]++a.rightWord, by
    simpa only [wordIntervals_append,show wordIntervals [⟨.D,s⟩,a.letter]=wordIntervals [a.letter] from
      by simp [wordIntervals,OperatorKind.intervalCount]] using ha,φ⟩

def slotBracketRight {m : ℕ} (s : Side) (a : WordSlot)
    (ha : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ) : IntegratedWord m :=
  ⟨a.leftWord++[a.letter,⟨.D,s⟩]++a.rightWord, by
    simpa only [wordIntervals_append,show wordIntervals [a.letter,⟨.D,s⟩]=wordIntervals [a.letter] from
      rfl] using ha,φ⟩

def faceWordFiber {n : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord (n+1)) (i : Fin (n+1)) (ψ : Times n→ℝ)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) (h : G) : A :=
  ∫ v in orthant n, ((ψ v:ℝ):ℂ) • evaluateTerm C α p q (i.insertNth 0 v) g x y h

omit [Countable G] in
theorem faceWordFiber_eq {n : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord (n+1)) (i : Fin (n+1)) (ψ : Times n→ℝ)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) (h : G) :
    faceWordFiber C α p q i ψ g x y h =
      (((∫ v in orthant n, ψ v*wordScalar C q.word (i.insertNth 0 v) g x y):ℝ):ℂ) • coefficientAt α p (List.ofFn g) h := by
  unfold faceWordFiber
  let b := coefficientAt α p (List.ofFn g) h
  have he (v : Times n) :
      ((ψ v:ℝ):ℂ) • evaluateTerm C α p q (i.insertNth 0 v) g x y h =
        (ψ v*wordScalar C q.word (i.insertNth 0 v) g x y) • b := by
    change ((ψ v:ℝ):ℂ) • ((wordScalar C q.word (i.insertNth 0 v) g x y:ℝ):ℂ) • b = _
    rw [smul_smul,← Complex.ofReal_mul]
    rfl
  simp_rw [he]
  rw [integral_smul_const]
  rfl

omit [Countable G] in
theorem slotBracketFiber_eq {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (s : Side) (a : WordSlot)
    (ha : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ)
    (T : ℝ) (hφ : ContinuousOn φ (orthant m)) (hSup : ∀ u∈orthant m,T<totalTime u→φ u=0)
    (g : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) :
    wordFiber C α p (slotBracketLeft s a ha φ) g x y h -
      Novikov.IntegratedWords.paritySign a.letter • wordFiber C α p (slotBracketRight s a ha φ) g x y h =
      (((∫ u in orthant m, φ u*rawSlotBracket C s a u g x y):ℝ):ℂ) • coefficientAt α p (List.ofFn g) h := by
  let L := slotBracketLeft s a ha φ
  let Q := slotBracketRight s a ha φ
  let b := coefficientAt α p (List.ofFn g) h
  have hL := timeMultiplier_integrable φ (fun u=>wordScalar C L.word u g x y)
    hφ (wordScalar_continuousOn _ _ _ _ _) T hSup
  have hQ := timeMultiplier_integrable φ (fun u=>wordScalar C Q.word u g x y)
    hφ (wordScalar_continuousOn _ _ _ _ _) T hSup
  simp only [wordFiber_eq]
  change (∫ u in orthant m, φ u*wordScalar C L.word u g x y) • b -
      Novikov.IntegratedWords.paritySign a.letter • (∫ u in orthant m, φ u*wordScalar C Q.word u g x y) • b = _
  rw [← mul_smul,← sub_smul,← integral_const_mul]
  have he := integral_sub hL (hQ.const_mul (Novikov.IntegratedWords.paritySign a.letter))
  change (∫ u in orthant m, φ u*wordScalar C L.word u g x y-Novikov.IntegratedWords.paritySign a.letter*(φ u*wordScalar C Q.word u g x y)) = _ at he
  rw [← he]
  change _ = (∫ u in orthant m, φ u*rawSlotBracket C s a u g x y) • b
  congr 1
  apply setIntegral_congr_fun (orthant_measurable m)
  intro u _
  change φ u*wordScalar C L.word u g x y-Novikov.IntegratedWords.paritySign a.letter*(φ u*wordScalar C Q.word u g x y) =
    φ u*(wordScalar C L.word u g x y-Novikov.IntegratedWords.paritySign a.letter*wordScalar C Q.word u g x y)
  ring

omit [Countable G] in
theorem slotBracketFiber_H {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : WordSlot) (ha : a.letter.kind=.H)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ)
    (T : ℝ) (hφ : ContDiffOn ℝ ∞ φ (orthant (n+1))) (hSup : ∀ u∈orthant (n+1), T<totalTime u→φ u=0)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let i := intervalPosition a.leftWord a.rightWord a.letter hc hlen
    let Y : IntegratedWord (n+1) := ⟨slotIntervalWord a .Y,(slotIntervalWord_length a .Y hc).trans hlen,φ⟩
    let K : IntegratedWord (n+1) := ⟨slotIntervalWord a .K,(slotIntervalWord_length a .K hc).trans hlen,coordDeriv i φ⟩
    wordFiber C α p (slotBracketLeft a.letter.side a hlen φ) g x y h -
      Novikov.IntegratedWords.paritySign a.letter • wordFiber C α p (slotBracketRight a.letter.side a hlen φ) g x y h =
      wordFiber C α p Y g x y h - faceWordFiber C α p K i (fun v=>φ (i.insertNth 0 v)) g x y h -
      wordFiber C α p K g x y h := by
  dsimp only
  rw [slotBracketFiber_eq _ α p _ a hlen φ T hφ.continuousOn hSup g x y h,
    rawSlotBracket_H_integral R τ a ha hlen g x y φ hφ T hSup]
  rw [wordFiber_eq,faceWordFiber_eq,wordFiber_eq]
  simp only [Complex.ofReal_sub,sub_smul]

theorem integratedSlotBracket_H {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (a : WordSlot) (ha : a.letter.kind=.H)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ)
    (T : ℝ) (hT : 0≤T) (hφ : ContDiffOn ℝ ∞ φ (orthant (n+1)))
    (hSup : ∀ u∈orthant (n+1), T<totalTime u→φ u=0) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let i := intervalPosition a.leftWord a.rightWord a.letter hc hlen
    let Y : IntegratedWord (n+1) := ⟨slotIntervalWord a .Y,(slotIntervalWord_length a .Y hc).trans hlen,φ⟩
    let K : IntegratedWord (n+1) := ⟨slotIntervalWord a .K,(slotIntervalWord_length a .K hc).trans hlen,coordDeriv i φ⟩
    let E : IntegratedWord n := ⟨a.leftWord++a.rightWord,by
      simp only [wordIntervals_append] at hlen ⊢
      rw [show wordIntervals [a.letter]=1 from hc] at hlen
      omega,fun v=>φ (i.insertNth 0 v)⟩
    evaluateIntegratedWord C α p (slotBracketLeft a.letter.side a hlen φ) x y h -
      Novikov.IntegratedWords.paritySign a.letter • evaluateIntegratedWord C α p (slotBracketRight a.letter.side a hlen φ) x y h =
      evaluateIntegratedWord C α p Y x y h - evaluateIntegratedWord C α p E x y h -
      evaluateIntegratedWord C α p K x y h := by
  dsimp only
  let C := R.connection τ
  have hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  have hlen' : wordIntervals a.leftWord+wordIntervals a.rightWord=n := by
    simp only [wordIntervals_append] at hlen
    rw [show wordIntervals [a.letter]=1 from hc] at hlen
    omega
  let i := intervalPosition a.leftWord a.rightWord a.letter hc hlen
  let ψ := fun v : Times n=>φ (i.insertNth 0 v)
  let Y : IntegratedWord (n+1) := ⟨slotIntervalWord a .Y,(slotIntervalWord_length a .Y hc).trans hlen,φ⟩
  let K : IntegratedWord (n+1) := ⟨slotIntervalWord a .K,(slotIntervalWord_length a .K hc).trans hlen,coordDeriv i φ⟩
  let E : IntegratedWord n := ⟨a.leftWord++a.rightWord,by simpa only [wordIntervals_append] using hlen',ψ⟩
  have hψ := hφ.continuousOn.comp (faceMap_smooth i).continuous.continuousOn (faceMap_orthant i)
  have hψS (v : Times n) (hv : v∈orthant n) (ht : T<totalTime v) : ψ v=0 :=
    hSup _ (faceMap_orthant i v hv) (by rw [totalTime_insert]; linarith)
  obtain ⟨hF,hFe⟩ := general_zeroFace_multiplier_sum R τ a.letter.side α p hp a.leftWord a.rightWord hlen' ψ T hT hψ hψS x y h
  change Summable (fun g=>faceWordFiber C α p K i ψ g x y h) at hF
  change (∑' g,faceWordFiber C α p K i ψ g x y h)=evaluateIntegratedWord C α p E x y h at hFe
  let L := slotBracketLeft a.letter.side a hlen φ
  let Q := slotBracketRight a.letter.side a hlen φ
  obtain ⟨hL,hLe⟩ := wordFiber_general_summable R τ α p L x y h T hT hφ.continuousOn hSup
  obtain ⟨hQ,hQe⟩ := wordFiber_general_summable R τ α p Q x y h T hT hφ.continuousOn hSup
  obtain ⟨hY,hYe⟩ := wordFiber_general_summable R τ α p Y x y h T hT hφ.continuousOn hSup
  obtain ⟨hK,hKe⟩ := wordFiber_general_summable R τ α p K x y h T hT
    (coordDeriv_smooth φ hφ i).continuousOn (coordDeriv_support φ T hSup i)
  change evaluateIntegratedWord C α p L x y h - Novikov.IntegratedWords.paritySign a.letter • evaluateIntegratedWord C α p Q x y h =
    evaluateIntegratedWord C α p Y x y h-evaluateIntegratedWord C α p E x y h-evaluateIntegratedWord C α p K x y h
  rw [hLe,hQe,hYe,← hFe,hKe,← hQ.tsum_const_smul (Novikov.IntegratedWords.paritySign a.letter),
    ← hL.tsum_sub (hQ.const_smul _),← hY.tsum_sub hF,← (hY.sub hF).tsum_sub hK]
  exact tsum_congr (fun g=>slotBracketFiber_H R τ α p a ha hlen φ T hφ hSup g x y h)

theorem integratedSlotBracket_Y {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : WordSlot) (ha : a.letter.kind=.Y)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ)
    (T : ℝ) (hT : 0≤T) (hφ : ContDiffOn ℝ ∞ φ (orthant (n+1)))
    (hSup : ∀ u∈orthant (n+1), T<totalTime u→φ u=0) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let i := intervalPosition a.leftWord a.rightWord a.letter hc hlen
    let O := fun b=> (⟨slotCurvatureWord a a.letter.side b,
      (slotCurvatureWord_length a a.letter.side b hc).trans hlen,φ⟩ : IntegratedWord (n+1))
    let K : IntegratedWord (n+1) := ⟨slotIntervalWord a .L,(slotIntervalWord_length a .L hc).trans hlen,coordDeriv i φ⟩
    evaluateIntegratedWord C α p (slotBracketLeft a.letter.side a hlen φ) x y h -
      Novikov.IntegratedWords.paritySign a.letter • evaluateIntegratedWord C α p (slotBracketRight a.letter.side a hlen φ) x y h =
      evaluateIntegratedWord C α p (O true) x y h - evaluateIntegratedWord C α p (O false) x y h -
      (if a.letter.side=.x then (1:ℝ) else -1) • evaluateIntegratedWord C α p K x y h := by
  dsimp only
  let C := R.connection τ
  have hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let i := intervalPosition a.leftWord a.rightWord a.letter hc hlen
  let O := fun b=> (⟨slotCurvatureWord a a.letter.side b,
      (slotCurvatureWord_length a a.letter.side b hc).trans hlen,φ⟩ : IntegratedWord (n+1))
  let K : IntegratedWord (n+1) := ⟨slotIntervalWord a .L,(slotIntervalWord_length a .L hc).trans hlen,coordDeriv i φ⟩
  let L := slotBracketLeft a.letter.side a hlen φ
  let Q := slotBracketRight a.letter.side a hlen φ
  let σ : ℝ := if a.letter.side=.x then 1 else -1
  obtain ⟨hL,hLe⟩ := wordFiber_general_summable R τ α p L x y h T hT hφ.continuousOn hSup
  obtain ⟨hQ,hQe⟩ := wordFiber_general_summable R τ α p Q x y h T hT hφ.continuousOn hSup
  obtain ⟨hA,hAe⟩ := wordFiber_general_summable R τ α p (O true) x y h T hT hφ.continuousOn hSup
  obtain ⟨hB,hBe⟩ := wordFiber_general_summable R τ α p (O false) x y h T hT hφ.continuousOn hSup
  obtain ⟨hK,hKe⟩ := wordFiber_general_summable R τ α p K x y h T hT
    (coordDeriv_smooth φ hφ i).continuousOn (coordDeriv_support φ T hSup i)
  change evaluateIntegratedWord C α p L x y h - Novikov.IntegratedWords.paritySign a.letter • evaluateIntegratedWord C α p Q x y h =
    evaluateIntegratedWord C α p (O true) x y h-evaluateIntegratedWord C α p (O false) x y h-σ•evaluateIntegratedWord C α p K x y h
  rw [hLe,hQe,hAe,hBe,hKe,← hQ.tsum_const_smul (Novikov.IntegratedWords.paritySign a.letter),
    ← hL.tsum_sub (hQ.const_smul _),← hK.tsum_const_smul σ,← hA.tsum_sub hB,← (hA.sub hB).tsum_sub (hK.const_smul _)]
  apply tsum_congr
  intro g
  change wordFiber C α p L g x y h-Novikov.IntegratedWords.paritySign a.letter•wordFiber C α p Q g x y h =
    wordFiber C α p (O true) g x y h-wordFiber C α p (O false) g x y h-σ•wordFiber C α p K g x y h
  rw [slotBracketFiber_eq _ α p _ a hlen φ T hφ.continuousOn hSup g x y h,
    rawSlotBracket_Y_integral R τ a ha hlen g x y φ hφ T hSup]
  simp only [wordFiber_eq,Complex.ofReal_sub,Complex.ofReal_mul,sub_smul,mul_smul]
  rfl

end Novikov.PathCalculus
