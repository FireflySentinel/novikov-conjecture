module

public import Novikov.PathWordTimeCoordinates
public import Novikov.PathAbsoluteDependence
public import Novikov.PathShearDerivativeBounds

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

variable {G : Type*} [Group G]

theorem compiledCoefficient_absolute_factors (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) (f : ChartFamily G) :
    absoluteTimeForm p.n (intervalNumber l) (compiledCoefficientForm C p l f) =
      absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace C p l))).prod *
      absoluteTimeForm p.n (intervalNumber l) (concatMotionPullback p.n (intervalNumber l) (f (terminalTrace p l).n (terminalTrace p l).labels)) := by
  unfold compiledCoefficientForm
  rw [absoluteTimeForm_mul,bodyPullbackList_compileTrace]

theorem regular_absoluteFactors_smooth (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (SingleLetter G)) :
    Gr.GCD ∞ (absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace (R.connection τ) p l))).prod) := by
  rw [← traceGradedFactors_forms]
  have he : absoluteTimeForm p.n (intervalNumber l) ((traceGradedFactors (R.connection τ) p l).map Prod.snd).prod =
      ((traceGradedFactors (R.connection τ) p l).map fun x=>absoluteTimeForm p.n (intervalNumber l) x.2).prod := by
    funext w
    rw [absoluteTimeForm_listProd,localProduct_eval]
    simp [List.map_map,Function.comp_def]
  rw [he]
  apply listProd_smooth
  intro g hg
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  exact regular_trace_absolute_smooth R τ p l x hx

theorem testForm_absoluteTraceTerminal_smooth (f : TestForm G) (p : TraceChart G) (l : List (SingleLetter G)) :
    Gr.GCD ∞ (absoluteTimeForm p.n (intervalNumber l) (concatMotionPullback p.n (intervalNumber l)
      (f.charts (terminalTrace p l).n (terminalTrace p l).labels))) := by
  have hh (t : TraceChart G) (ht : t.n=p.n+intervalNumber l) :
      Gr.GCD ∞ (absoluteTimeForm p.n (intervalNumber l) (concatMotionPullback p.n (intervalNumber l) (f.charts t.n t.labels))) := by
    rcases t with ⟨s,labels⟩; change s=p.n+intervalNumber l at ht; subst s
    exact testForm_absoluteTerminal_smooth f _ _ labels
  exact hh (terminalTrace p l) (terminalTrace_n p l)

theorem testForm_absoluteTraceTerminal_dependsOnAxes (f : TestForm G) (p : TraceChart G) (l : List (SingleLetter G)) :
    DependsOnAxes (chartAxes (p.n+intervalNumber l)) (absoluteTimeForm p.n (intervalNumber l) (concatMotionPullback p.n (intervalNumber l)
      (f.charts (terminalTrace p l).n (terminalTrace p l).labels))) := by
  have hh (t : TraceChart G) (ht : t.n=p.n+intervalNumber l) :
      DependsOnAxes (chartAxes (p.n+intervalNumber l)) (absoluteTimeForm p.n (intervalNumber l) (concatMotionPullback p.n (intervalNumber l) (f.charts t.n t.labels))) := by
    rcases t with ⟨s,labels⟩; change s=p.n+intervalNumber l at ht; subst s
    exact testForm_absoluteTerminal_dependsOnAxes f _ _ labels
  exact hh (terminalTrace p l) (terminalTrace_n p l)

theorem wordTimeCoordinateForm_smooth (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (SingleLetter G)) (f : TestForm G) :
    Gr.GCD ∞ (wordTimeCoordinateForm (R.connection τ) p l f.charts) := by
  let C := R.connection τ
  have hs : Gr.GCD ∞ (absoluteTimeForm p.n (intervalNumber l) (compiledCoefficientForm C p l f.charts)) := by
    rw [compiledCoefficient_absolute_factors]
    exact (regular_absoluteFactors_smooth R τ p l).mul (testForm_absoluteTraceTerminal_smooth f p l)
  have hS : Gr.GCD ∞ (compiledCoefficientForm C p l f.charts) := by
    rw [← absoluteTimeForm_relative p.n (intervalNumber l) (compiledCoefficientForm C p l f.charts)]
    exact shearSequence_smooth _ hs
  intro I
  change Gr.CD ∞ (fun v => match extractSignature ((traceExtractions p.n l).map AxisExtraction.shape) I with | none=>0 | some (σ,J)=>σ • compiledCoefficientForm C p l f.charts v J)
  cases h : extractSignature ((traceExtractions p.n l).map AxisExtraction.shape) I with
  | none => simpa [h] using (Gr.CD.const (n:=∞) (0:ℝ))
  | some q => simpa [h] using (hS q.2).zsmul q.1

theorem regular_singleWord_augmentedDerivative_bound (R : RegularPathConnection G) (f : TestForm G) (T : ℝ) (hT : 0 ≤ T) (s : ℕ) :
    ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ τ (p : TraceChart G) (l : List (SingleLetter G)) (v : ℤ→ℝ),
      absoluteChronological p.n (intervalNumber l) (shearCoordinates (cumulativeShears p.n (intervalNumber l)) v) →
      AbsoluteTimeLimit p.n (intervalNumber l) (shearCoordinates (cumulativeShears p.n (intervalNumber l)) v) T →
      ∀ I⊆chartAxes p.n, ∀ r : List ℤ, r.length ≤ s →
      |localDerivs r (wordTimeCoordinateForm (R.connection τ) p l f.charts) v I|  ≤ 
        (2:ℝ)^(s+p.n+2*intervalNumber l)*(1+(l.length:ℝ))^s*(1+((p.n+intervalNumber l:ℕ):ℝ))^(4*s+1)*
        D^(l.length+traceFactorWeight l)*(1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)*C^(p.n+intervalNumber l+1) := by
  obtain ⟨C,hC,hTest⟩ := testForm_absoluteTerminal_derivative_bound f s
  obtain ⟨D,hD,hFactors⟩ := regular_traceProduct_absolute_derivative_bound R T hT s
  refine ⟨C,D,hC,hD,?_⟩
  intro τ p l v hw hwT I hI r hr
  let n := p.n
  let m := intervalNumber l
  let k := traceFactorWeight l
  let Cx := R.connection τ
  let w := shearCoordinates (cumulativeShears n m) v
  let absFactors := absoluteTimeForm n m (bodyFactors (deferredBodies (compileTrace Cx p l))).prod
  let absTerminal := absoluteTimeForm n m (concatMotionPullback n m (f.charts (terminalTrace p l).n (terminalTrace p l).labels))
  let N : ℝ := 1+((n+m:ℕ):ℝ)
  let A := (1+(l.length:ℝ))^s*N^(2*s)*(D^(l.length+k)*(1+(k:ℝ))^((3/4:ℝ)*k))
  let B := N^(s+1)*C^(n+m+1)
  have hA : 0 ≤ A := by unfold A N; positivity
  have hB : 0 ≤ B := by unfold B N; positivity
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) (n+m)]
  have hLength : 1 ≤ 1+(l.length:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) l.length]
  have hsF : Gr.GCD ∞ absFactors := regular_absoluteFactors_smooth R τ p l
  have hsT : Gr.GCD ∞ absTerminal := testForm_absoluteTraceTerminal_smooth f p l
  have hdF : DependsOnAxes (chartAxes (n+m)) absFactors := regular_traceProduct_absolute_dependsOnAxes R τ p l
  have hdT : DependsOnAxes (chartAxes (n+m)) absTerminal := testForm_absoluteTraceTerminal_dependsOnAxes f p l
  have hdep : DependsOnAxes (chartAxes (n+m)) (absFactors*absTerminal) := by
    intro v w h
    change absFactors v*absTerminal v=absFactors w*absTerminal w
    rw [hdF v w h,hdT v w h]
  have hFactor (q : List ℤ) (hq : q.length ≤ s) (J : Finset ℤ) : |localDerivs q absFactors w J| ≤ A := by
    have H := hFactors τ p l w hw hwT J q hq
    have hp : (l.length:ℝ)^q.length  ≤  (1+(l.length:ℝ))^s :=
      (pow_le_pow_left₀ (by positivity) (by linarith : (l.length:ℝ)  ≤  1+l.length) _).trans (pow_le_pow_right₀ hLength hq)
    have hn : N^(2*q.length)  ≤  N^(2*s) := pow_le_pow_right₀ hN (by omega)
    exact H.trans (by unfold A; change (l.length:ℝ)^q.length*N^(2*q.length)*_  ≤  _; gcongr)
  have hTerminal (q : List ℤ) (hq : q.length ≤ s) (J : Finset ℤ) : |localDerivs q absTerminal w J| ≤ B := by
    rw [localDerivs_coeff]
    have hh (t : TraceChart G) (ht : t.n=n+m) :
      |formCoordinateDerivs q (fun z=>absoluteTimeForm n m (concatMotionPullback n m (f.charts t.n t.labels)) z J) w| ≤ B := by
      rcases t with ⟨s',labels⟩; change s'=n+m at ht; subst s'
      exact (hTest n m labels w hw J q hq).trans (by unfold B; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (by omega)) (by positivity))
    exact hh (terminalTrace p l) (terminalTrace_n p l)
  have hEq : compiledCoefficientForm Cx p l f.charts=shearSequence (cumulativeShears n m) (absFactors*absTerminal) := by
    rw [← compiledCoefficient_absolute_factors,absoluteTimeForm_relative]
  rw [localDerivs_coeff]
  have hsig := extractQuery_signature (traceExtractions p.n l) v I
  cases hq : extractQuery (traceExtractions p.n l) v I with
  | none =>
    rw [hq] at hsig
    simp only [Option.map_none] at hsig
    have he : (fun w=>wordTimeCoordinateForm Cx p l f.charts w I)=fun _=>0 := by funext w; simp [wordTimeCoordinateForm,← hsig]
    rw [he,formCoordinateDerivs_zero]
    simp; positivity
  | some z =>
    rw [hq] at hsig
    simp only [Option.map_some] at hsig
    have he : (fun w=>wordTimeCoordinateForm Cx p l f.charts w I)=fun w=> (z.sign:ℝ)*compiledCoefficientForm Cx p l f.charts w z.monomial := by
      funext w; simp [wordTimeCoordinateForm,← hsig,ExtractionValue.signature,zsmul_eq_mul]
    rw [he,coordinateDerivatives_const_mul,abs_mul,← localDerivs_coeff,hEq]
    obtain ⟨hsign,hsize⟩ := extractQuery_properties _ _ _ _ hq
    have hs : |(z.sign:ℝ)|=1 := by rcases hsign with hsign|hsign <;> simp [hsign]
    rw [hs,one_mul]
    let M := (2:ℝ)^s*((2:ℝ)^z.monomial.card*A*B)
    have hM : 0 ≤ M := by unfold M; positivity
    have hmono (q : List ℤ) (hq : q.length=r.length) : monomialSupBound (localDerivs q (absFactors*absTerminal) w) z.monomial.card M := by
      intro J hJ
      have hh := localDerivs_mul_bound q absFactors absTerminal hsF hsT w J A B hA hB
        (fun t ht=>hFactor t (by omega)) (fun t ht=>hTerminal t (by omega))
      exact hh.trans (by unfold M; rw [hJ]; gcongr; all_goals norm_num; all_goals omega)
    have hshear := cumulativeShears_derivs_coefficient_bound n m r (absFactors*absTerminal) (hsF.mul hsT) hdep v z.monomial.card M hM hmono
    have hmcount : verticalCount (traceExtractions n l) ≤ m := by
      change verticalCount (traceExtractions n l) ≤ intervalNumber l
      rw [← traceExtractions_length n l]
      exact List.countP_le_length
    have hcard : I.card ≤ n := by simpa [chartAxes_card] using Finset.card_le_card hI
    change z.monomial.card=I.card+verticalCount (traceExtractions n l) at hsize
    have hpow : ((n+m:ℕ):ℝ)^r.length ≤ N^s :=
      (pow_le_pow_left₀ (by positivity) (by unfold N; linarith) _).trans (pow_le_pow_right₀ hN hr)
    calc
      _  ≤  (2:ℝ)^(m-1)*((n+m:ℕ):ℝ)^r.length*M := hshear _ rfl
      _  ≤  (2:ℝ)^(m-1)*N^s*M := by gcongr
      _ = (2:ℝ)^(m-1+s+z.monomial.card)*N^s*A*B := by unfold M; rw [pow_add,pow_add]; ring
      _  ≤  (2:ℝ)^(s+n+2*m)*N^s*A*B := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) (by positivity)) hA) hB
      _ = _ := by unfold A B N n m k; rw [show 4*s+1=s+(2*s+(s+1)) by omega,pow_add,pow_add]; ring

end Novikov.PathCalculus
