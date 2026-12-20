module

public import Novikov.OperatorParityExtension
public import Novikov.OperatorProbeSums

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Set MeasureTheory IntegratedWords SkewMonoidAlgebra
open scoped Classical

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {α : IsometricAction ℂ G A} {p : CrossedProduct α}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)

local instance instRealOperatorParityProbes : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

private theorem unitProbeIntegral (f : TestForm G) (y : ChartTestValue G) (h : G)
    (φ : TestForm G → ℝ)
    (hi : Integrable (probeValue R τ (1 : CrossedProduct α) f y h (a := oneRaw) φ)
      (wordMeasure G oneRaw)) :
    (∫ z, probeValue R τ (1 : CrossedProduct α) f y h φ z ∂wordMeasure G oneRaw) =
      if h=1 then (φ f * y.evaluate y.form.charts) • (1:A) else 0 := by
  rw [integral_wordMeasure_eq hi,tsum_eq_single 0]
  · let j₀ : Fin (oneRaw 0).length := ⟨0,by decide⟩
    rw [Finset.sum_eq_single j₀]
    · rw [integral_zeroTimes,tsum_eq_single (singleIncrement (1:G))]
      · have hf : f.evaluateFirstWord R τ [.translation 1] = f := by
          apply TestForm.eq_of_charts
          rw [TestForm.evaluateFirstWord_charts]
          exact translationOperator_one _
        change φ (f.evaluateFirstWord R τ [.translation 1]) • ((1 : ℂ) •
          ((y.evaluate (evaluateSecond (R.connection τ) [.translation 1] y.form.charts) : ℝ) : ℂ) •
            coefficientAt α (1 : CrossedProduct α) [1] h) = _
        by_cases hh : h=1
        · subst h
          simp [hf,evaluateSecond,applySecond,coefficientAt,groupCoefficient_single,
            CrossedProduct.one_apply,mul_smul]
        · simp [hf,coefficientAt,groupCoefficient_single,Ne.symm hh,hh]
      · intro g hg
        have hn : g 0 ≠ 1 := by
          intro hd
          exact hg (funext fun i => by rw [Fin.eq_zero i]; exact hd)
        have hc : coefficientAt α (1 : CrossedProduct α) (List.ofFn g) h = 0 := by
          simp [coefficientAt,List.ofFn_succ,groupCoefficient_single,CrossedProduct.one_apply,hn]
        simp only [probeValue,WordPoint.factor,hc,smul_zero]
    · intro j _ hj
      apply (hj _).elim
      apply Fin.ext
      have hb := j.isLt
      change j.val < 1 at hb
      change j.val = 0
      omega
    · simp
  · intro m hm
    have e : IsEmpty (Fin (oneRaw m).length) := by simp [oneRaw,hm]
    exact Finset.sum_of_isEmpty _

theorem evaluateSeries_identity (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α (1 : CrossedProduct α) oneRaw x y h =
      identityTestValue x y h := by
  have hi := outputJet_integrable R τ (1 : CrossedProduct α) x y h oneRaw_admissible []
    (by simp) x.v x.valid
  have he := probeValue_coefficient R τ (1 : CrossedProduct α) x.form y h x.n x.labels x.v x.valid
    x.monomial [] (a:=oneRaw)
  have H := unitProbeIntegral R τ x.form y h (coefficientProbe x.n x.labels x.v x.monomial [])
    (he.symm ▸ hi)
  rw [he,← jetIntegral,jetIntegral_empty R τ (1 : CrossedProduct α) x y h oneRaw_admissible] at H
  exact H

private theorem prefix_unitProbeIntegral {s : RawSeries} (x y : ChartTestValue G) (h : G)
    (z : WordPoint G s)
    (hi : Integrable (probeValue R τ (1 : CrossedProduct α) x.form (z.rightTest R τ y)
      ((groupCoefficient α p (List.ofFn z.1.2.2)).1⁻¹*h) (a:=oneRaw) (firstProbe R τ x z.expandedOps))
      (wordMeasure G oneRaw)) :
    z.1.term.multiplier z.2 • prefixAction p (List.ofFn z.1.2.2)
      (∫ u, probeValue R τ (1 : CrossedProduct α) x.form (z.rightTest R τ y)
        ((groupCoefficient α p (List.ofFn z.1.2.2)).1⁻¹*h) (firstProbe R τ x z.expandedOps) u
        ∂wordMeasure G oneRaw) = outputJet R τ p x y h [] x.v z := by
  rw [unitProbeIntegral R τ _ _ _ _ hi]
  let l := List.ofFn z.1.2.2
  have hc : prefixAction p l (1 : A) = (groupCoefficient α p l).2 := by
    simp [prefixAction,actionRealEquiv]
  rw [outputJet_empty]
  change z.1.term.multiplier z.2 • prefixAction p l (if (groupCoefficient α p l).1⁻¹*h=1 then _ else 0)=_
  rw [show ((groupCoefficient α p l).1⁻¹*h=1) = ((groupCoefficient α p l).1=h) by
    rw [inv_mul_eq_one]]
  by_cases hg : (groupCoefficient α p l).1=h
  · simp only [hg,ite_true,map_smul,hc]
    unfold evaluateTerm coefficientAt firstProbe
    simp only [WordPoint.rightTest,WordPoint.expandedOps,TestForm.evaluateSecondWord_charts,
      show List.ofFn z.1.2.2 = l from rfl,Complex.coe_smul,hg]
    rfl
  · simp only [hg,ite_false,map_zero,smul_zero]
    unfold evaluateTerm coefficientAt
    simp only [show List.ofFn z.1.2.2 = l from rfl,hg,ite_false,smul_zero]

theorem evaluateSeries_weighted_prefix_zero {ι : Type*} [Fintype ι] (hp : p*p=p)
    (a : ι → AdmissibleSeries) (f : ι → TestForm G) (w r : ι → ℝ) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (h : G)
    (he : ∀ y' : ChartTestValue G, y'.monomial=y.monomial → ∀ h' n l v hv I,
      ∑ g, w g • (evaluateSeries (R.connection τ) α p (a g).1 ⟨f g,n,l,v,hv,I⟩ y' h' +
        r g • identityTestValue ⟨f g,n,l,v,hv,I⟩ y' h') = 0) :
    ∑ g, w g • (evaluateSeries (R.connection τ) α p (s.mul (a g)).1 {x with form := f g} y h +
      r g • evaluateSeries (R.connection τ) α p s.1 {x with form := f g} y h) = 0 := by
  let x' (g : ι) : ChartTestValue G := {x with form := f g}
  let P (g : ι) (z : WordPoint G s.1) := ∫ u, productIntegrand R τ p (x' g) y h (z,u)
    ∂wordMeasure G (a g).1
  let U (g : ι) (z : WordPoint G s.1) := outputJet R τ p (x' g) y h [] (x' g).v z
  have hP (g : ι) : Integrable (P g) (wordMeasure G s.1) :=
    (productIntegrand_integrable R τ p (x' g) y h s.2 (a g).2).integral_prod_left
  have hU (g : ι) : Integrable (U g) (wordMeasure G s.1) :=
    outputJet_integrable R τ p (x' g) y h s.2 [] (by simp) (x' g).v (x' g).valid
  have hsum (g : ι) : Integrable (fun z => w g • (P g z + r g • U g z)) (wordMeasure G s.1) :=
    ((hP g).add ((hU g).smul (r g))).smul (w g)
  simp_rw [AdmissibleSeries.mul,evaluateSeries_productIntegral R τ p _ _ h hp s.2 (a _).2,
    ← jetIntegral_empty R τ p _ _ h s.2]
  change (∑ g, w g • ((∫ z, P g z ∂wordMeasure G s.1) +
    r g • ∫ z, U g z ∂wordMeasure G s.1)) = 0
  have hterm (g : ι) : w g • ((∫ z, P g z ∂wordMeasure G s.1) +
    r g • ∫ z, U g z ∂wordMeasure G s.1) = ∫ z, w g • (P g z + r g • U g z) ∂wordMeasure G s.1 := by
    rw [integral_smul]
    congr 1
    have he' := integral_add (hP g) ((hU g).smul (r g))
    change (∫ z, P g z + r g • U g z ∂wordMeasure G s.1) =
      (∫ z, P g z ∂wordMeasure G s.1) + (∫ z, r g • U g z ∂wordMeasure G s.1) at he'
    rw [integral_smul] at he'
    exact he'.symm
  simp only [hterm]
  rw [← integral_finsetSum _ (fun g _ => hsum g)]
  apply integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun z => ?_
  let y' := z.rightTest R τ y
  let h' := (groupCoefficient α p (List.ofFn z.1.2.2)).1⁻¹*h
  let B : (ι × Bool) → ProbeSummand α := fun (g,k) =>
    if k then ⟨1,AdmissibleSeries.one,f g,w g*r g⟩ else ⟨p,a g,f g,w g⟩
  have HB : ∀ n l v hv I, ∑ i, (B i).weight • evaluateSeries (R.connection τ) α (B i).coefficient
      (B i).series.1 ⟨(B i).form,n,l,v,hv,I⟩ y' h' = 0 := by
    intro n l v hv I
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (he y' rfl h' n l v hv I)
    rw [Fintype.sum_bool]
    change (w g*r g) • evaluateSeries (R.connection τ) α 1 oneRaw ⟨f g,n,l,v,hv,I⟩ y' h' +
      w g • evaluateSeries (R.connection τ) α p (a g).1 ⟨f g,n,l,v,hv,I⟩ y' h' = _
    rw [evaluateSeries_identity,← smul_smul,add_comm,← smul_add]
  obtain ⟨hi,hi'⟩ := firstProbe_mem_annihilatingProbes B R τ y' h' HB x z.expandedOps
  let T := z.1.term.multiplier z.2
  let L := prefixAction p (List.ofFn z.1.2.2)
  have hP' (g : ι) : P g z = T • L ((B (g,false)).integrated R τ y' h' (firstProbe R τ x z.expandedOps)) := by
    have hie := hi (g,false)
    change Integrable (probeValue R τ p (f g) y' h' (firstProbe R τ x z.expandedOps))
      (wordMeasure G (a g).1) at hie
    unfold P
    simp_rw [productIntegrand_probeValue]
    change (∫ u, T • L (probeValue R τ p (f g) y' h' (firstProbe R τ x z.expandedOps) u)
      ∂wordMeasure G (a g).1) = _
    rw [integral_smul,ContinuousLinearMap.integral_comp_comm _ hie]
    rfl
  have hU' (g : ι) : U g z = T • L ((B (g,true)).integrated R τ y' h' (firstProbe R τ x z.expandedOps)) := by
    exact (prefix_unitProbeIntegral R τ (x' g) y h z (hi (g,true))).symm
  simp_rw [hP',hU']
  have hlin (g : ι) : w g • (T • L ((B (g,false)).integrated R τ y' h' (firstProbe R τ x z.expandedOps)) +
      r g • (T • L ((B (g,true)).integrated R τ y' h' (firstProbe R τ x z.expandedOps)))) =
    T • L ((B (g,false)).weight • (B (g,false)).integrated R τ y' h' (firstProbe R τ x z.expandedOps) +
      (B (g,true)).weight • (B (g,true)).integrated R τ y' h' (firstProbe R τ x z.expandedOps)) := by
    change _ = T • L (w g • (B (g,false)).integrated R τ y' h' (firstProbe R τ x z.expandedOps) +
      (w g*r g) • (B (g,true)).integrated R τ y' h' (firstProbe R τ x z.expandedOps))
    simp only [map_add,map_smul,smul_add,smul_smul]
    congr 2 <;> ring
  simp_rw [hlin]
  rw [← Finset.smul_sum,← _root_.map_sum L]
  rw [Fintype.sum_prod_type] at hi'
  simp only [Fintype.sum_bool,add_comm] at hi' ⊢
  rw [hi',map_zero,smul_zero]
  rfl

theorem evaluateParityOperator_corner_mul_zero (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (s : OperatorAlgebra R τ α p) (f : ProjectionOperatorAlgebra R τ α p)
    (hf : ∀ x y h, evaluateParityOperator f x y h=0) :
    letI := projectionOperatorRing hc
    ∀ x y h, evaluateParityOperator (parityCorner s*f) x y h = 0 := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instAction := projectionOperatorAction hc
  intro x y h
  let r (g : ParityIndex) := (f.coeff g).1
  choose a ha using fun g : ParityIndex => ofSeries_surjective R τ α p ((f.coeff g).2-r g • 1)
  obtain ⟨s,rfl⟩ := ofSeries_surjective R τ α p s
  have hform (g : ParityIndex) :
      (f.coeff g).2 = ofSeries R τ α p (a g) + r g • 1 := by rw [ha,sub_add_cancel]
  have hcoeff (g : ParityIndex) : (parityCorner (ofSeries R τ α p s)*f).coeff g =
      (0,ofSeries R τ α p (s.mul (a g)) + r g • ofSeries R τ α p s) := by
    rw [parityCorner,coeff_single_one_mul]
    change (0 * r g,ofSeries R τ α p s*(f.coeff g).2) = _
    rw [zero_mul,hform,mul_add,mul_smul_comm,mul_one,ofSeries_mul hc]
  unfold evaluateParityOperator
  simp only [hcoeff,zero_smul,add_zero]
  apply evaluateSeries_weighted_prefix_zero R τ hp a (fun g=> (rightParityInput g x).form)
    (fun g=>rightParityOutput g y) r s x y h
  intro y' hy h' n l v hv I
  let X : ChartTestValue G := ⟨x.form,n,l,v,hv,I⟩
  have he := hf X y' h'
  unfold evaluateParityOperator at he
  have htest (g : ParityIndex) : rightParityInput g X = ⟨(rightParityInput g x).form,n,l,v,hv,I⟩ := by
    by_cases hg : g.toAdd.1=0 <;> simp only [rightParityInput,hg,ite_true,ite_false,X,ChartTestValue.parity]
  have hout (g : ParityIndex) : rightParityOutput g y'=rightParityOutput g y := by
    simp only [rightParityOutput,hy]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) he
  dsimp only
  rw [htest,hout,hform]
  congr 1
  let V : ChartTestValue G := ⟨(rightParityInput g x).form,n,l,v,hv,I⟩
  change _ = evaluateSeries (R.connection τ) α p (a g).1 V y' h' +
    r g • evaluateSeries (R.connection τ) α p oneRaw V y' h' +
    r g • (identityTestValue V y' h' - evaluateSeries (R.connection τ) α p oneRaw V y' h')
  module

end Novikov.PathCalculus
