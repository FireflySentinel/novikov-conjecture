module

public import Novikov.OperatorProbeClosure
public import Novikov.OperatorOutputJet

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Set MeasureTheory IntegratedWords
open scoped Classical

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] {α : IsometricAction ℂ G A}
    {a b : RawSeries}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : CrossedProduct α)
    (f : TestForm G) (y : ChartTestValue G) (h : G)

def probeValue (φ : TestForm G → ℝ) (z : WordPoint G a) : A :=
  φ (f.evaluateFirstWord R τ (expandWord (timeAssignment z.1.term.word z.2) z.1.2.2)) • z.factor R τ p y h

def matchingProbes (a b : RawSeries) : Submodule ℝ (TestForm G → ℝ) where
  carrier := {φ | Integrable (probeValue R τ p f y h φ) (wordMeasure G a) ∧
      Integrable (probeValue R τ p f y h φ) (wordMeasure G b) ∧
      (∫ z, probeValue R τ p f y h φ z ∂wordMeasure G a) = ∫ z, probeValue R τ p f y h φ z ∂wordMeasure G b}
  zero_mem' := by
    have hz {s : RawSeries} : probeValue R τ p f y h (a:=s) 0 = 0 := by funext z; simp [probeValue]
    simp [hz]
  add_mem' := by
    rintro φ ψ ⟨ha,hb,hφ⟩ ⟨ha',hb',hψ⟩
    have he {s : RawSeries} (z : WordPoint G s) :
        probeValue R τ p f y h (φ+ψ) z = probeValue R τ p f y h φ z + probeValue R τ p f y h ψ z :=
      add_smul _ _ _
    refine ⟨?_,?_,?_⟩
    · exact (ha.add ha').congr (Filter.Eventually.of_forall fun z => (he z).symm)
    · exact (hb.add hb').congr (Filter.Eventually.of_forall fun z => (he z).symm)
    · simp_rw [he]
      rw [integral_add ha ha',integral_add hb hb',hφ,hψ]
  smul_mem' := by
    rintro r φ ⟨ha,hb,he⟩
    have hs {s : RawSeries} (z : WordPoint G s) :
        probeValue R τ p f y h (r • φ) z = r • probeValue R τ p f y h φ z :=
      mul_smul _ _ _
    refine ⟨?_,?_,?_⟩
    · exact (ha.smul r).congr (Filter.Eventually.of_forall fun z => (hs z).symm)
    · exact (hb.smul r).congr (Filter.Eventually.of_forall fun z => (hs z).symm)
    · simp_rw [hs]
      rw [integral_smul,integral_smul,he]

def coefficientProbe (n : ℕ) (l : Fin (n+1)→G) (v : Fin n→ℝ) (I : Finset ℤ)
    (q : List ℤ) (F : TestForm G) : ℝ :=
  formCoordinateDerivs q (fun w => F.charts n l w I) (cutCoordinates v)

theorem probeValue_coefficient (n : ℕ) (l : Fin (n+1)→G) (v : Fin n→ℝ) (hv : validCutCoordinates v)
    (I : Finset ℤ) (q : List ℤ) :
    (probeValue R τ p f y h (a:=a) (coefficientProbe n l v I q)) =
      outputJet R τ p ⟨f,n,l,v,hv,I⟩ y h q v := by
  funext z
  unfold probeValue coefficientProbe outputJet WordPoint.output
  rw [TestForm.evaluateFirstWord_charts,localDerivs_coeff]

variable [Countable G] [CompleteSpace A]

theorem TestEq.probedChart (ha : IsAdmissible a) (hb : IsAdmissible b)
    (heq : TestEq R τ α p a b) : ProbedChart (matchingProbes R τ p f y h a b) id := by
  apply ProbedChart.of_axes
  intro n l v hv I
  refine ⟨fun x => x.smooth _ _ _,fun q hq => ?_⟩
  change coefficientProbe n l v I q ∈ matchingProbes R τ p f y h a b
  let x : ChartTestValue G := ⟨f,n,l,v,hv,I⟩
  refine ⟨?_,?_,?_⟩
  · rw [probeValue_coefficient R τ p f y h n l v hv I q]
    exact outputJet_integrable R τ p x y h ha q hq v hv
  · rw [probeValue_coefficient R τ p f y h n l v hv I q]
    exact outputJet_integrable R τ p x y h hb q hq v hv
  · rw [probeValue_coefficient R τ p f y h n l v hv I q,probeValue_coefficient R τ p f y h n l v hv I q]
    exact heq.jetIntegral_eq R τ p x y h ha hb q hq v hv

def firstProbe (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (x : ChartTestValue G)
    (w : List (ExpandedOperator G)) (F : TestForm G) : ℝ :=
  x.evaluate (evaluateFirst (R.connection τ) w F.charts)

theorem TestEq.firstProbe (ha : IsAdmissible a) (hb : IsAdmissible b)
    (heq : TestEq R τ α p a b) (x : ChartTestValue G) (w : List (ExpandedOperator G)) :
    PathCalculus.firstProbe R τ x w ∈ matchingProbes R τ p x.form y h a b := by
  have ht := heq.probedChart R τ p x.form y h ha hb
  have hp := ht.firstWord R τ w x.n x.labels x.v x.valid x.monomial
  have hm := hp.mem [] (by simp)
  simp only [id_eq,TestForm.evaluateFirstWord_charts] at hm
  exact hm

end Novikov.PathCalculus
