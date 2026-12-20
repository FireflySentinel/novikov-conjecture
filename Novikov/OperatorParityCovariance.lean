module

public import Novikov.OperatorParityProbes

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Set SkewMonoidAlgebra IntegratedWords
open scoped Classical

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {α : IsometricAction ℂ G A} {p : CrossedProduct α}
    {R : RegularPathConnection G} {τ : Icc (0:ℝ) 1}

local instance instRealOperatorParityCovariance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def gradeTest (g : ZMod 2) (x : ChartTestValue G) : ChartTestValue G :=
  if g=0 then x else x.parity

def gradeSign (g : ZMod 2) (x : ChartTestValue G) : ℝ :=
  if g=0 then 1 else (-1)^x.monomial.card

private theorem parityTest_square (x : ChartTestValue G) : x.parity.parity=x := by
  have hf : x.form.parity.parity=x.form := by
    apply TestForm.eq_of_charts
    exact parityOperator_square _
  exact congrArg (fun f => {x with form := f}) hf

private theorem gradeTest_add (g j : ZMod 2) (x : ChartTestValue G) :
    gradeTest (g+j) x = gradeTest g (gradeTest j x) := by
  rcases zmodTwo_cases g with rfl|rfl <;> rcases zmodTwo_cases j with rfl|rfl <;>
    simp [gradeTest,show (1:ZMod 2)+1=0 by decide,parityTest_square]

private theorem gradeTest_card (g : ZMod 2) (x : ChartTestValue G) :
    (gradeTest g x).monomial = x.monomial := by
  by_cases h : g=0 <;> simp [gradeTest,h,ChartTestValue.parity]

private theorem gradeSign_add (g j : ZMod 2) (x : ChartTestValue G) :
    gradeSign (g+j) x = gradeSign g x * gradeSign j x := by
  rcases zmodTwo_cases g with rfl|rfl <;> rcases zmodTwo_cases j with rfl|rfl <;>
    simp [gradeSign,show (1:ZMod 2)+1=0 by decide,← mul_pow]

private theorem gradeSign_gradeTest (g j : ZMod 2) (x : ChartTestValue G) :
    gradeSign g (gradeTest j x) = gradeSign g x := by simp [gradeSign,gradeTest_card]

private theorem gradeTest_eval (g : ZMod 2) (x : ChartTestValue G) :
    (gradeTest g x).evaluate (gradeTest g x).form.charts =
      gradeSign g x * x.evaluate x.form.charts := by
  by_cases h : g=0
  · simp [gradeTest,gradeSign,h]
  · rw [gradeTest,ite_eq_right h,gradeSign,ite_eq_right h]
    change Gr.bar (x.form.charts x.n x.labels (cutCoordinates x.v)) x.monomial = _
    simp [Gr.bar_apply,zsmul_eq_mul,ChartTestValue.evaluate]

omit [CompleteSpace A] in
private theorem identityTestValue_gradeTest (i j : ZMod 2) (x y : ChartTestValue G) (h : G) :
    identityTestValue (gradeTest i x) (gradeTest j y) h =
      (gradeSign i x * gradeSign j y) • (identityTestValue x y h : A) := by
  by_cases hh : h=1
  · simp only [identityTestValue,hh,ite_true,gradeTest_eval,smul_smul]
    congr 1
    ring
  · simp [identityTestValue,hh]

private theorem eval_operatorSideParity (s : Side) (a : OperatorAlgebra R τ α p)
    (x y : ChartTestValue G) (h : G) :
    (operatorSideParity s a).1 x y h =
      parityProbeSign s x y • a.1 (parityProbeLeft s x) (parityProbeRight s y) h := by
  obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p a
  rw [← ofSeries_sideParity]
  exact evaluateSeries_sideParity (R.connection τ) α p a.1 x y h s

private theorem parityAction_pair_eval (hc : TestMulCongruence R τ α p)
    (i j : ZMod 2) (a : ℝ × OperatorAlgebra R τ α p) (x y : ChartTestValue G) (h : G) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    let b := Multiplicative.ofAdd (i,j) • a
    b.1=a.1 ∧ b.2.1 x y h = (gradeSign i x * gradeSign j y) •
      a.2.1 (gradeTest i x) (gradeTest j y) h := by
  let instR := operatorRing hc
  let instA := projectionOperatorAction hc
  have e : Multiplicative.ofAdd (i,j) • a = parityApply (parityProductHom (operatorSideParityRing hc .x))
      (parityProductHom (operatorSideParityRing hc .y)) (Multiplicative.ofAdd (i,j)) a := rfl
  dsimp only
  rw [e]
  rcases zmodTwo_cases i with rfl|rfl <;> rcases zmodTwo_cases j with rfl|rfl <;>
    simp [parityApply_pair,parityProductHom,operatorSideParityRing,eval_operatorSideParity,
      parityProbeSign,parityProbeLeft,parityProbeRight,gradeSign,gradeTest,ChartTestValue.parity,smul_smul]

private theorem parityCornerEvaluation_action (hc : TestMulCongruence R τ α p)
    (q : ParityIndex) (a : ℝ × OperatorAlgebra R τ α p) (x y : ChartTestValue G) (h : G) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    let b := q • a
    b.2.1 x y h + b.1 • (identityTestValue x y h -
        evaluateSeries (R.connection τ) α p oneRaw x y h) =
      (gradeSign q.toAdd.1 x * gradeSign q.toAdd.2 y) •
        (a.2.1 (gradeTest q.toAdd.1 x) (gradeTest q.toAdd.2 y) h +
          a.1 • (identityTestValue (gradeTest q.toAdd.1 x) (gradeTest q.toAdd.2 y) h -
            evaluateSeries (R.connection τ) α p oneRaw (gradeTest q.toAdd.1 x) (gradeTest q.toAdd.2 y) h)) := by
  let instR := operatorRing hc
  let instA := projectionOperatorAction hc
  have e := parityAction_pair_eval hc q.toAdd.1 q.toAdd.2 a x y h
  have e1 := parityAction_pair_eval hc q.toAdd.1 q.toAdd.2 ((0 : ℝ), (1 : OperatorAlgebra R τ α p)) x y h
  have h1 : q • ((0 : ℝ), (1 : OperatorAlgebra R τ α p)) = (0,1) := by
    change parityApply (parityProductHom (operatorSideParityRing hc .x))
      (parityProductHom (operatorSideParityRing hc .y)) q (0,1) = (0,1)
    rcases zmodTwo_cases q.toAdd.1 with hi|hi <;> rcases zmodTwo_cases q.toAdd.2 with hj|hj <;>
      simp [parityApply,hi,hj,parityProductHom]
  have ee : (gradeSign q.toAdd.1 x * gradeSign q.toAdd.2 y) *
      (gradeSign q.toAdd.1 x * gradeSign q.toAdd.2 y) = 1 := by
    calc
      _ = (gradeSign q.toAdd.1 x * gradeSign q.toAdd.1 x) *
        (gradeSign q.toAdd.2 y * gradeSign q.toAdd.2 y) := by ring
      _ = 1 := by rw [← gradeSign_add,← gradeSign_add]; simp [gradeSign,show ∀ i : ZMod 2,i+i=0 by decide]
  have hP := e1.2
  change ((q • ((0 : ℝ), (1 : OperatorAlgebra R τ α p))).2).1 x y h = _ at hP
  rw [h1] at hP
  change (q • a).1 = a.1 ∧ (q • a).2.1 x y h = _ at e
  change evaluateSeries (R.connection τ) α p oneRaw x y h =
    (gradeSign q.toAdd.1 x * gradeSign q.toAdd.2 y) •
      evaluateSeries (R.connection τ) α p oneRaw (gradeTest q.toAdd.1 x) (gradeTest q.toAdd.2 y) h at hP
  dsimp only
  rw [e.1,e.2,hP,identityTestValue_gradeTest]
  let S := gradeSign q.toAdd.1 x * gradeSign q.toAdd.2 y
  have hSS : S*S=1 := ee
  let X := a.2.1 (gradeTest q.toAdd.1 x) (gradeTest q.toAdd.2 y) h
  let P := evaluateSeries (R.connection τ) α p oneRaw (gradeTest q.toAdd.1 x) (gradeTest q.toAdd.2 y) h
  let I : A := identityTestValue x y h
  change S • X + a.1 • (I-S • P) = S • (X+a.1 • (S • I-P))
  rw [smul_add,smul_comm S a.1,smul_sub S (S • I) P,smul_smul S S,hSS,one_smul]

theorem evaluateParityOperator_outer_left (hc : TestMulCongruence R τ α p)
    (q : ParityIndex) (f : ProjectionOperatorAlgebra R τ α p) (x y : ChartTestValue G) (h : G) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    letI := projectionOperatorRing hc
    evaluateParityOperator ((outerParity q : ProjectionOperatorAlgebra R τ α p)*f) x y h =
      gradeSign q.toAdd.1 x • evaluateParityOperator f x (gradeTest q.toAdd.2 y) h := by
  let instR := operatorRing hc
  let instA := projectionOperatorAction hc
  have hq (g : ParityIndex) : (outerParity q*f).coeff (q*g)=q • f.coeff g := by
    rw [outerParity,coeff_single_mul,← mul_assoc,inv_mul_cancel,one_mul,one_mul]
  have hperm (F : ParityIndex → A) : (∑ g,F (q*g))=∑ g,F g :=
    Fintype.sum_equiv (Equiv.mulLeft q) _ _ (fun _=>rfl)
  unfold evaluateParityOperator
  rw [← hperm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change rightParityOutput (q*g) y • (((outerParity q*f).coeff (q*g)).2.1
    (rightParityInput (q*g) x) y h + ((outerParity q*f).coeff (q*g)).1 •
      (identityTestValue (rightParityInput (q*g) x) y h -
        evaluateSeries (R.connection τ) α p oneRaw (rightParityInput (q*g) x) y h)) = _
  rw [hq,parityCornerEvaluation_action hc]
  simp only [rightParityInput,rightParityOutput]
  change gradeSign (q.toAdd.2+g.toAdd.2) y •
      ((gradeSign q.toAdd.1 (gradeTest (q.toAdd.1+g.toAdd.1) x) * gradeSign q.toAdd.2 y) • _) =
    gradeSign q.toAdd.1 x • (gradeSign g.toAdd.2 (gradeTest q.toAdd.2 y) • _)
  have hx : gradeTest q.toAdd.1 (if (q*g).toAdd.1=0 then x else x.parity) =
      (if g.toAdd.1=0 then x else x.parity) := by
    change gradeTest q.toAdd.1 (gradeTest (q.toAdd.1+g.toAdd.1) x)=gradeTest g.toAdd.1 x
    rw [← gradeTest_add,← add_assoc,show q.toAdd.1+q.toAdd.1=0 by
      exact (show ∀ i : ZMod 2,i+i=0 by decide) _,zero_add]
  rw [gradeSign_gradeTest,gradeSign_gradeTest,hx,gradeSign_add,smul_smul,smul_smul]
  congr 1
  have he : gradeSign q.toAdd.2 y * gradeSign q.toAdd.2 y = 1 := by
    rw [← gradeSign_add]
    simp [gradeSign,show ∀ i : ZMod 2,i+i=0 by decide]
  calc
    _ = (gradeSign q.toAdd.2 y * gradeSign q.toAdd.2 y) *
        (gradeSign q.toAdd.1 x * gradeSign g.toAdd.2 y) := by ring
    _ = _ := by rw [he,one_mul]

private theorem gradeTest_twist (g : ZMod 2) (x : ChartTestValue G) (n : ℕ) :
    (gradeTest g x).twist n = gradeTest g (x.twist n) := by
  rcases zmodTwo_cases g with rfl|rfl <;> by_cases hn : Even n <;>
    simp [ChartTestValue.twist,gradeTest,hn]

private theorem gradeSign_twist (g : ZMod 2) (x : ChartTestValue G) (n : ℕ) :
    gradeSign g (x.twist n) = gradeSign g x := by
  by_cases hn : Even n <;> simp [ChartTestValue.twist,gradeSign,ChartTestValue.parity,hn]

omit [CompleteSpace A] in
private theorem identityTestValue_adjoint (J : CoefficientAdjoint α p) (x y : ChartTestValue G) (h : G) :
    identityTestValue x y h = J.atGroup h (identityTestValue (y.twist x.monomial.card)
      (x.twist y.monomial.card) h⁻¹) := by
  by_cases hh : h=1
  · subst h
    have hx : x.parity.evaluate x.parity.form.charts = (-1:ℝ)^x.monomial.card*x.evaluate x.form.charts := by
      simpa [gradeTest,gradeSign] using gradeTest_eval 1 x
    have hy : y.parity.evaluate y.parity.form.charts = (-1:ℝ)^y.monomial.card*y.evaluate y.form.charts := by
      simpa [gradeTest,gradeSign] using gradeTest_eval 1 y
    simp only [identityTestValue,inv_one,ite_true,map_smul,CoefficientAdjoint.atGroup_apply,α.one_apply,J.one]
    congr 1
    rcases Nat.even_or_odd x.monomial.card with he|ho <;>
      rcases Nat.even_or_odd y.monomial.card with he'|ho'
    · simp [ChartTestValue.twist,he,he',mul_comm]
    · simp [ChartTestValue.twist,he,Nat.not_even_iff_odd.mpr ho',hx,he.neg_one_pow,mul_comm]
    · simp [ChartTestValue.twist,he',Nat.not_even_iff_odd.mpr ho,hy,he'.neg_one_pow,mul_comm]
    · simp [ChartTestValue.twist,Nat.not_even_iff_odd.mpr ho,Nat.not_even_iff_odd.mpr ho',hx,hy,
        ho.neg_one_pow,ho'.neg_one_pow,mul_comm]
  · simp [identityTestValue,hh]

private theorem evaluateOperator_star (J : CoefficientAdjoint α p) (a : OperatorAlgebra R τ α p)
    (x y : ChartTestValue G) (h : G) :
    (star a).1 x y h = J.atGroup h (a.1 (y.twist x.monomial.card) (x.twist y.monomial.card) h⁻¹) := by
  obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p a
  rw [← ofSeries_star (J.starCongruence R τ)]
  exact J.evaluateSeries_star R τ x y h a.1

theorem evaluateParityOperator_star (hc : TestMulCongruence R τ α p)
    (J : CoefficientAdjoint α p) (f : ProjectionOperatorAlgebra R τ α p) (x y : ChartTestValue G) (h : G) :
    letI := projectionOperatorStar hc (J.starCongruence R τ)
    evaluateParityOperator (star f) x y h = J.atGroup h
      (evaluateParityOperator f (y.twist x.monomial.card) (x.twist y.monomial.card) h⁻¹) := by
  let instRing := operatorRing hc
  let instStar := operatorStarRing hc (J.starCongruence R τ)
  let instAction := projectionOperatorAction hc
  unfold evaluateParityOperator
  rw [← paritySwap.toEquiv.sum_comp,_root_.map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  let q := paritySwap g
  let Z := rightParityInput q x
  change rightParityOutput q y • (((parityExtensionStar f).coeff q).2.1 Z y h +
    ((parityExtensionStar f).coeff q).1 • (identityTestValue Z y h -
      evaluateSeries (R.connection τ) α p oneRaw Z y h)) = _
  rw [parityExtensionStar_coeff,show paritySwap q=g from paritySwap_swap g,
    parityCornerEvaluation_action hc]
  have hv : (gradeSign q.toAdd.2 y) * (gradeSign q.toAdd.1 x * gradeSign q.toAdd.2 y) =
      gradeSign q.toAdd.1 x := by
    rw [mul_left_comm,← gradeSign_add]
    simp [gradeSign,show ∀ i : ZMod 2,i+i=0 by decide]
  have hZ : gradeTest q.toAdd.1 Z = x := by
    change gradeTest q.toAdd.1 (gradeTest q.toAdd.1 x)=x
    rw [← gradeTest_add]
    simp [gradeTest,show ∀ i : ZMod 2,i+i=0 by decide]
  have hS : gradeSign q.toAdd.1 Z = gradeSign q.toAdd.1 x := gradeSign_gradeTest ..
  have hY : (gradeTest q.toAdd.2 y).twist x.monomial.card =
      rightParityInput g (y.twist x.monomial.card) := gradeTest_twist ..
  have hO : (gradeTest q.toAdd.2 y).monomial.card=y.monomial.card := by rw [gradeTest_card]
  have hone (X Y : ChartTestValue G) : evaluateSeries (R.connection τ) α p oneRaw X Y h =
      J.atGroup h (evaluateSeries (R.connection τ) α p oneRaw (Y.twist X.monomial.card)
        (X.twist Y.monomial.card) h⁻¹) := by
    have H := evaluateOperator_star J (1 : OperatorAlgebra R τ α p) X Y h
    rw [star_one] at H
    exact H
  have hout : rightParityOutput g (x.twist y.monomial.card) = gradeSign q.toAdd.1 x := gradeSign_twist ..
  change gradeSign q.toAdd.2 y • _ = _
  rw [smul_smul,hS,hv,hZ]
  change gradeSign q.toAdd.1 x • ((star (f.coeff g).2).1 x (gradeTest q.toAdd.2 y) h +
    star (f.coeff g).1 • _) = _
  rw [evaluateOperator_star J,identityTestValue_adjoint J x (gradeTest q.toAdd.2 y),hone,
    hY,hO,star_trivial]
  simp only [hout,map_add,map_sub,map_smul]

end Novikov.PathCalculus
