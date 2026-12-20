module

public import Novikov.PathShearDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

theorem localDerivs_mul_bound (r : List ℤ) (f g : LocalForm) (hf : Gr.GCD ∞ f) (hg : Gr.GCD ∞ g)
    (v : ℤ→ℝ) (I : Finset ℤ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ q : List ℤ, q.length ≤ r.length → ∀ J, |localDerivs q f v J| ≤ A)
    (hb : ∀ q : List ℤ, q.length ≤ r.length → ∀ J, |localDerivs q g v J| ≤ B) :
    |localDerivs r (f*g) v I| ≤ (2:ℝ)^r.length*((2:ℝ)^I.card*A*B) := by
  let L := [f,g]
  have hs : ∀ a∈L, Gr.GCD ∞ a := by intro a ha; simp [L] at ha; rcases ha with rfl|rfl; exact hf; exact hg
  have hprod : L.prod=f*g := by simp [L]
  rw [← hprod]
  rw [localDerivs_product r L hs,← derivativeTags_evaluate]
  simp only [List.map_map,Function.comp_def]
  have hbound (q : List DerivativeFactor) (hq : q∈derivativeTags r L) :
      |((q.map fun x=>localDerivs x.1 x.2).prod) v I| ≤ (2:ℝ)^I.card*A*B := by
    have hmatch := derivativeTags_originals r L q hq
    cases q with
    | nil => simp [L] at hmatch
    | cons a q =>
      cases q with
      | nil => simp [L] at hmatch
      | cons b q =>
        simp [L] at hmatch
        obtain ⟨ha',hb',hq'⟩ := hmatch
        subst q
        rw [localProduct_eval]
        simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,ha',hb']
        exact abs_mul_coeff_le _ _ I A B hA hB
          (ha a.1 (derivativeTags_order_le r L [a,b] hq a (by simp)))
          (hb b.1 (derivativeTags_order_le r L [a,b] hq b (by simp)))
  have h := listFormSum_bound (derivativeTags r L) (fun q => (q.map fun x=>localDerivs x.1 x.2).prod) v I _ hbound
  have hcount : (derivativeTags r L).length = (2:ℕ)^r.length := by
    have he := congrArg List.length (derivativeTags_evaluate r L)
    simpa [iteratedFactorDerivatives_count,L] using he
  rw [hcount,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

variable {G : Type*} [Group G]

omit [Group G] in
theorem traceExtractions_axes (n : ℕ) (l : List (SingleLetter G)) : ∀ e∈traceExtractions n l,(n:ℤ) ≤ e.axis := by
  induction l generalizing n with
  | nil => simp [traceExtractions]
  | cons a l ih =>
    cases a with
    | translate g => exact ih n
    | curvature => exact ih n
    | interval k u =>
      intro e he
      simp only [traceExtractions,List.mem_cons] at he
      rcases he with rfl|he
      · exact le_rfl
      · exact (by omega : (n:ℤ) ≤ ((n+1:ℕ):ℤ)).trans (ih (n+1) e he)

theorem regular_singleWord_fixedDerivative_bound (R : RegularPathConnection G) (f : TestForm G) (T : ℝ) (hT : 0 ≤ T) (s : ℕ) :
    ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ τ (p : TraceChart G) (l : List (SingleLetter G)),
      elapsed l ≤ T → ∀ (v : Fin p.n→ℝ), validCutCoordinates v → ∀ I⊆chartAxes p.n,
      ∀ r : List ℤ, r.length ≤ s → (∀ i∈r,i < (p.n:ℤ)) →
      |localDerivs r (applySingleWord (R.connection τ) l f.charts p.n p.labels) (cutCoordinates v) I| ≤
        (2:ℝ)^(s+p.n+2*intervalNumber l) * (1+(l.length:ℝ))^s *
        (1+((p.n+intervalNumber l:ℕ):ℝ))^(3*s+1) *
        D^(l.length+traceFactorWeight l)*(1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)*C^(p.n+intervalNumber l+1) := by
  obtain ⟨C,hC,hTest⟩ := testForm_absoluteTerminal_derivative_bound f s
  obtain ⟨D,hD,hFactors⟩ := regular_traceProduct_absolute_derivative_bound R T hT s
  refine ⟨C,D,hC,hD,?_⟩
  intro τ p l htime v hv I hI r hr hrAxes
  let n := p.n
  let m := intervalNumber l
  let k := traceFactorWeight l
  let Cx := R.connection τ
  let steps := compileTrace Cx p l
  let factors := (bodyFactors (deferredBodies steps)).prod
  let terminal := terminalTrace p l
  let F := f.charts terminal.n terminal.labels
  let terminalForm := bodyPullbackList (deferredBodies steps) F
  let absFactors := absoluteTimeForm n m factors
  let absTerminal := absoluteTimeForm n m terminalForm
  have hfin : FiniteConnection Cx := ⟨R.finiteAxes τ,R.finiteDependence τ⟩
  rw [compileTrace_product_formula Cx hfin p l f.charts]
  change |localDerivs r (extractList (wordExtractions steps) (factors*terminalForm)) (cutCoordinates v) I| ≤ _
  rw [localDerivs_extractList]
  · apply extracted_coefficient_bound _ _ _ _ _ (by positivity)
    intro z hz
    let w := shearCoordinates (cumulativeShears n m) z.cuts
    have hw : absoluteChronological n m w := extractQuery_absoluteChronological Cx p l v hv I z hz
    have hwT : AbsoluteTimeLimit n m w T := extractQuery_absoluteTimeLimit Cx p l (cutCoordinates v) I z T htime hz
    have hterminal_n : terminal.n=n+m := terminalTrace_n p l
    have hterminalForm : terminalForm=concatMotionPullback n m F := bodyPullbackList_compileTrace Cx p l F
    have hSmoothT : Gr.GCD ∞ absTerminal := by
      unfold absTerminal
      rw [hterminalForm]
      have hh (t : TraceChart G) (ht : t.n=n+m) : Gr.GCD ∞ (absoluteTimeForm n m (concatMotionPullback n m (f.charts t.n t.labels))) := by
        rcases t with ⟨s,labels⟩; change s=n+m at ht; subst s
        exact testForm_absoluteTerminal_smooth f n m labels
      exact hh terminal hterminal_n
    have hSmoothF : Gr.GCD ∞ absFactors := by
      unfold absFactors factors
      rw [← traceGradedFactors_forms Cx p l]
      have he : absoluteTimeForm n m (List.map Prod.snd (traceGradedFactors Cx p l)).prod =
          ((traceGradedFactors Cx p l).map fun x=>absoluteTimeForm n m x.2).prod := by
        funext w
        rw [absoluteTimeForm_listProd,localProduct_eval]
        simp [List.map_map,Function.comp_def]
      rw [he]
      apply listProd_smooth
      intro g hg
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
      exact regular_trace_absolute_smooth R τ p l x hx
    have he : factors*terminalForm = shearSequence (cumulativeShears n m) (absFactors*absTerminal) := by
      change _=shearSequence _ (absoluteTimeForm n m factors*absoluteTimeForm n m terminalForm)
      rw [← absoluteTimeForm_mul,absoluteTimeForm_relative]
    rw [he,localDerivs_shearSequence_other r (cumulativeShears n m) (by
      intro i hi a ha
      have ha' := cumulativeShears_axes n m a ha
      have hi' := hrAxes i hi
      exact ⟨by omega,by omega⟩) (absFactors*absTerminal) (hSmoothF.mul hSmoothT)]
    let N : ℝ := 1+((n+m:ℕ):ℝ)
    let A := (1+(l.length:ℝ))^s*N^(2*s)*(D^(l.length+k)*(1+(k:ℝ))^((3/4:ℝ)*k))
    let B := N^(s+1)*C^(n+m+1)
    have hA : 0 ≤ A := by unfold A N; positivity
    have hB : 0 ≤ B := by unfold B N; positivity
    have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) (n+m)]
    have hLength : 1 ≤ 1+(l.length:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) l.length]
    have hFactor (q : List ℤ) (hq : q.length ≤ r.length) (J : Finset ℤ) : |localDerivs q absFactors w J| ≤ A := by
      have H := hFactors τ p l w hw hwT J q (hq.trans hr)
      have hp : (l.length:ℝ)^q.length ≤ (1+(l.length:ℝ))^s :=
        (pow_le_pow_left₀ (by positivity) (by linarith : (l.length:ℝ) ≤ 1+l.length) _).trans (pow_le_pow_right₀ hLength (hq.trans hr))
      have hn : N^(2*q.length) ≤ N^(2*s) := pow_le_pow_right₀ hN (by omega)
      exact H.trans (by unfold A; change (l.length:ℝ)^q.length*N^(2*q.length)*_ ≤ _; gcongr)
    have hTerminal (q : List ℤ) (hq : q.length ≤ r.length) (J : Finset ℤ) : |localDerivs q absTerminal w J| ≤ B := by
      rw [localDerivs_coeff]
      unfold absTerminal
      rw [hterminalForm]
      have hh (t : TraceChart G) (ht : t.n=n+m) :
          |formCoordinateDerivs q (fun v=>absoluteTimeForm n m (concatMotionPullback n m (f.charts t.n t.labels)) v J) w| ≤ B := by
        rcases t with ⟨s',labels⟩; change s'=n+m at ht; subst s'
        exact (hTest n m labels w hw J q (hq.trans hr)).trans (by unfold B; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (by omega)) (by positivity))
      exact hh terminal hterminal_n
    let M := (2:ℝ)^s*((2:ℝ)^z.monomial.card*A*B)
    have hM : 0 ≤ M := by unfold M; positivity
    have hmono : monomialSupBound (localDerivs r (absFactors*absTerminal) w) z.monomial.card M := by
      intro J hJ
      have hh := localDerivs_mul_bound r absFactors absTerminal hSmoothF hSmoothT w J A B hA hB hFactor hTerminal
      exact hh.trans (by unfold M; rw [hJ]; gcongr; norm_num)
    have hshear := shearSequence_coefficient_bound (cumulativeShears n m) (localDerivs r (absFactors*absTerminal)) z.cuts z.monomial.card M hM hmono
    have hsize := (extractQuery_properties _ _ _ _ hz).2
    have hmcount : verticalCount (wordExtractions steps) ≤ m := by
      change verticalCount (wordExtractions (compileTrace Cx p l)) ≤ _
      rw [traceExtractions_eq]
      change verticalCount (traceExtractions p.n l) ≤ intervalNumber l
      rw [← traceExtractions_length p.n l]
      exact List.countP_le_length
    have hcard : I.card ≤ n := by simpa [chartAxes_card] using Finset.card_le_card hI
    rw [cumulativeShears_factor] at hshear
    calc
      _ ≤ (2:ℝ)^(m-1)*M := hshear _ rfl
      _ = (2:ℝ)^(m-1+s+z.monomial.card)*A*B := by unfold M; rw [pow_add,pow_add]; ring
      _ ≤ (2:ℝ)^(s+n+2*m)*A*B := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)) hA) hB
      _ = _ := by unfold A B N n m k; rw [show 3*s+1=2*s+(s+1) by omega,pow_add]; ring
  · intro i hi e he
    rw [traceExtractions_eq] at he
    have ha := traceExtractions_axes p.n l e he
    exact ne_of_lt ((hrAxes i hi).trans_le ha)

end Novikov.PathCalculus
