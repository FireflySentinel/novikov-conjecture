module

public import Novikov.OperatorReversal
public import Novikov.OperatorParityExtension

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords
open scoped NNReal

variable {G : Type*} [Group G]

def parityBySign (s : ℤ) : SmoothChart G →+ SmoothChart G :=
  if s = 1 then AddMonoidHom.id _ else smoothParity

def crossingSign (s t : ℤ) : ℤ := if s = 1 then 1 else t

theorem crossingSign_comm {s t : ℤ} (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
    crossingSign s t = crossingSign t s := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> decide

theorem crossingSign_cases (s : ℤ) {t : ℤ} (ht : t=1 ∨ t= -1) :
    crossingSign s t = 1 ∨ crossingSign s t = -1 := by
  unfold crossingSign
  split
  · exact .inl rfl
  · exact ht

theorem parityBySign_comp {s t : ℤ} (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (f : SmoothChart G) :
    parityBySign s (parityBySign t f) = parityBySign (s*t) f := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simp [parityBySign,smoothParity_square]

theorem signed_commute (a : SmoothChart G →+ SmoothChart G) {t : ℤ} (ht : t=1 ∨ t= -1)
    (ha : ∀ f, smoothParity (a f) = t • a (smoothParity f)) (s : ℤ) (f : SmoothChart G) :
    a (parityBySign s f) = crossingSign s t • parityBySign s (a f) := by
  by_cases hs : s=1
  · simp [parityBySign,crossingSign,hs]
  simp only [parityBySign,crossingSign,ite_eq_right hs,ha]
  rcases ht with rfl|rfl <;> simp

omit [Group G] in
theorem expandedSideSign_cases (s : Side) (a : ExpandedOperator G) :
    expandedSideSign s a = 1 ∨ expandedSideSign s a = -1 := by
  cases a
  · simp only [expandedSideSign]
    split <;> simp
  · exact .inl rfl

omit [Group G] in
theorem expandedSigns_cases (s : Side) (w : List (ExpandedOperator G)) :
    (w.map (expandedSideSign s)).prod=1 ∨ (w.map (expandedSideSign s)).prod= -1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rcases expandedSideSign_cases s a with h|h <;> rcases ih with h'|h' <;> simp [h,h']

theorem smoothSwapLetter (C : ChartConnection G) (a : ExpandedOperator G) (f : SmoothChart G) :
    smoothFirst C a.swap f = parityBySign (expandedSideSign .x a) (smoothSecond C a f) ∧
    smoothSecond C a.swap f = parityBySign (expandedSideSign .y a) (smoothFirst C a f) := by
  cases a with
  | translation g => simp [smoothFirst,smoothSecond,ExpandedOperator.swap,parityBySign,expandedSideSign]
  | letter a =>
    cases a with
    | interval k s u =>
      cases k <;> cases s <;> constructor <;> first | rfl | exact (smoothParity_square f).symm
    | differential s =>
      cases s <;> constructor <;> first | rfl | exact (smoothParity_square f).symm
    | curvature s => cases s <;> constructor <;> rfl

theorem smoothSwapWord (C : ChartConnection G) (w : List (ExpandedOperator G)) :
    ∃ d : ℤ, d*d=1 ∧
      (∀ f, smoothFirstWord C (reverseExpanded w) f =
        d • parityBySign (w.map (expandedSideSign .x)).prod (smoothSecondWord C w f)) ∧
      (∀ f, smoothSecondWord C (reverseExpanded w) f =
        d • parityBySign (w.map (expandedSideSign .y)).prod (smoothFirstWord C w f)) := by
  induction w with
  | nil =>
    refine ⟨1,by norm_num,?_,?_⟩ <;> intro f <;> simp [smoothFirstWord,smoothSecondWord,reverseExpanded,parityBySign]
  | cons a w ih =>
    obtain ⟨d,hd,hf,hs⟩ := ih
    let x := expandedSideSign .x a
    let y := (w.map (expandedSideSign .y)).prod
    have hx := expandedSideSign_cases .x a
    have hy := expandedSigns_cases .y w
    have he : reverseExpanded (a::w) = reverseExpanded w ++ [a.swap] := by simp [reverseExpanded]
    refine ⟨d * crossingSign x y,?_,?_,?_⟩
    · have hxy : crossingSign x y = 1 ∨ crossingSign x y = -1 := crossingSign_cases x hy
      rcases hxy with h|h <;> rw [h] <;> simp [hd]
    · intro f
      rw [he,smoothFirstWord_append]
      change smoothFirstWord C (reverseExpanded w) (smoothFirst C a.swap f) = _
      rw [hf,(smoothSwapLetter C a f).1,
        signed_commute _ hy (smoothParity_secondWord C w) (expandedSideSign .x a),map_zsmul,
        parityBySign_comp (expandedSigns_cases .x w) hx,mul_comm _ (expandedSideSign .x a),mul_smul]
      rfl
    · intro f
      rw [he,smoothSecondWord_append]
      change smoothSecond C a.swap (smoothSecondWord C (reverseExpanded w) f) = _
      rw [hs,map_zsmul,(smoothSwapLetter C a _).2,
        signed_commute _ hx (smoothParity_first C a) (w.map (expandedSideSign .y)).prod,
        map_zsmul,parityBySign_comp (expandedSideSign_cases .y a) hy,crossingSign_comm hy hx,mul_smul]
      rfl

theorem smoothProbe_parityBySign (x : ChartTestValue G) {s : ℤ} (hs : s=1 ∨ s= -1) (f : SmoothChart G) :
    smoothProbe x (parityBySign s f) = (s:ℝ)^x.monomial.card * smoothProbe x f := by
  rcases hs with rfl|rfl <;> simp [parityBySign,smoothProbe_parity,zsmul_eq_mul]

theorem evaluatedScalar_swap (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {m : ℕ}
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G) (x y : ChartTestValue G) :
    evaluatedScalar (R.connection τ) (starWord q) (reverseTimes u) (reverseIncrements m G g) x y =
      (sideWordSign .x q.word:ℝ)^x.monomial.card * (sideWordSign .y q.word:ℝ)^y.monomial.card *
        evaluatedScalar (R.connection τ) q u g y x := by
  let w := expandWord (timeAssignment q.word u) g
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let b : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let C := R.connection τ
  have hs := reverseExpanded_word R τ q u g
  obtain ⟨d,hd,hf,hb⟩ := smoothSwapWord C w
  have hl := congrArg (smoothProbe x) ((hs.1 f).symm.trans (hf f))
  have hr := congrArg (smoothProbe y) ((hs.2 b).symm.trans (hb b))
  rw [map_zsmul,smoothProbe_parityBySign _ (expandedSigns_cases .x w),zsmul_eq_mul] at hl
  rw [map_zsmul,smoothProbe_parityBySign _ (expandedSigns_cases .y w),zsmul_eq_mul] at hr
  have hd' : (d:ℝ)*d=1 := by exact_mod_cast hd
  simp only [smoothProbe,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smoothFirstWord_eval,smoothSecondWord_eval,
    f,b,C,w,expandedSideSign_expand] at hl hr
  simp only [evaluatedScalar]
  rw [hl,hr]
  calc
    _ = (d:ℝ)*d * ((sideWordSign .x q.word:ℝ)^x.monomial.card * (sideWordSign .y q.word:ℝ)^y.monomial.card *
          (y.evaluate (evaluateFirst C w y.form.charts) * x.evaluate (evaluateSecond C w x.form.charts))) := by
      dsimp only [w,C]
      ring
    _ = _ := by rw [hd',one_mul]

def ChartTestValue.twist (x : ChartTestValue G) (n : ℕ) : ChartTestValue G :=
  if Even n then x else x.parity

omit [Group G] in
theorem sideWordSign_even (s : Side) (w : OperatorWord) {i : ℕ} (hi : Even i) :
    (sideWordSign s w:ℝ)^i = 1 := by
  rcases sideWordSign_cases s w with h|h <;> simp [h,hi.neg_one_pow]

omit [Group G] in
theorem sideWordSign_odd (s : Side) (w : OperatorWord) {i : ℕ} (hi : Odd i) :
    (sideWordSign s w:ℝ)^i = (sideWordSign s w:ℝ) := by
  rcases sideWordSign_cases s w with h|h <;> simp [h,hi.neg_one_pow]

theorem evaluatedScalar_starWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {m : ℕ}
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G) (x y : ChartTestValue G) :
    evaluatedScalar (R.connection τ) (starWord q) (reverseTimes u) (reverseIncrements m G g) x y =
      evaluatedScalar (R.connection τ) q u g (y.twist x.monomial.card) (x.twist y.monomial.card) := by
  rw [evaluatedScalar_swap]
  have hx := evaluatedScalar_sideParity (R.connection τ) q u g y x .x
  have hy := evaluatedScalar_sideParity (R.connection τ) q u g y x .y
  have hxy := evaluatedScalar_sideParity (R.connection τ) q u g y x.parity .x
  cases Nat.even_or_odd x.monomial.card with
  | inl he =>
    rw [sideWordSign_even _ _ he,one_mul]
    cases Nat.even_or_odd y.monomial.card with
    | inl he' => simp [ChartTestValue.twist,he,he',sideWordSign_even _ _ he']
    | inr ho =>
      rw [sideWordSign_odd _ _ ho]
      simpa [ChartTestValue.twist,he,(Nat.not_even_iff_odd.mpr ho),he.neg_one_pow] using hy
  | inr ho =>
    rw [sideWordSign_odd _ _ ho]
    cases Nat.even_or_odd y.monomial.card with
    | inl he =>
      rw [sideWordSign_even _ _ he,mul_one]
      simpa [ChartTestValue.twist,(Nat.not_even_iff_odd.mpr ho),he,he.neg_one_pow] using hx
    | inr ho' =>
      rw [sideWordSign_odd _ _ ho',mul_assoc]
      simp only [ChartTestValue.twist,ite_eq_right (Nat.not_even_iff_odd.mpr ho),ite_eq_right (Nat.not_even_iff_odd.mpr ho')]
      simp only [ho.neg_one_pow,ho'.neg_one_pow,neg_one_mul] at hy hxy
      rw [hy,mul_neg,hxy,neg_neg]

end Novikov.PathCalculus
