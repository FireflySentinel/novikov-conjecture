module

public import Novikov.PathBodyDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators NNReal

theorem absoluteMotionHom_smooth (n r : ℕ) (f : LocalForm) (hf : Gr.GCD ∞ f)
    (haxes : ∀ v, supportedOn (chartAxes (n+r)) (f v)) :
    Gr.GCD ∞ (fun v=>absoluteMotionHom n r (f v)) := by
  intro I
  have he : (fun v=>absoluteMotionHom n r (f v) I) = fun v=>∑ J∈(chartAxes (n+r)).powerset,
      f v J * absoluteMotionHom n r (monomialForm J) I := by
    funext v; exact absoluteMotionHom_coefficient_sum _ _ _ (haxes v) _
  rw [he]
  exact Gr.CD.sum fun J _=>(hf J).mul (Gr.CD.const _)

theorem signed_absolute_prefix_derivs_abs {f g : LocalForm} (hs : SignedForm f g) (n r m : ℕ)
    (v : ℤ→ℝ) (I : Finset ℤ) (l : List ℤ) :
    |formCoordinateDerivs l (fun w=>absoluteTimeForm n m (concatMotionPullback n r f) w I) v| =
      |formCoordinateDerivs l (fun w=>absoluteTimeForm n m (concatMotionPullback n r g) w I) v| := by
  rcases hs with rfl|rfl
  · rfl
  · have he : (fun w=>absoluteTimeForm n m (concatMotionPullback n r (-g)) w I) =
        fun w=>(-1:ℝ)*absoluteTimeForm n m (concatMotionPullback n r g) w I := by
      funext w
      rw [absoluteTimeForm,shearSequence_eval,absoluteTimeForm,shearSequence_eval]
      change shearSequenceHom _ (concatMotionForms n r (-g _)) I = -1*shearSequenceHom _ (concatMotionForms n r (g _)) I
      rw [map_neg,map_neg,Gr.neg_apply,neg_one_mul]
    rw [he,coordinateDerivatives_const_mul,abs_mul,abs_neg,abs_one,one_mul]

theorem regular_curvatureDerivs_le {G : Type*} [Group G] (R : RegularPathConnection G) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ n labels (v : Fin n→ℝ), validCutCoordinates v →
      ∀ I (l : List ℤ), l.length ≤ s →
        |formCoordinateDerivs l (fun z=>Gr.d ((R.connection τ).form n labels) z I) (cutCoordinates v)| ≤ B := by
  induction s with
  | zero =>
    obtain ⟨B,hB,h⟩ := R.uniformDerivs 0
    exact ⟨B,hB,fun τ n labels v hv I l hl=>(h τ n labels v hv I l (by omega)).2⟩
  | succ s ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨C,hC,h'⟩ := R.uniformDerivs (s+1)
    refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
    intro τ n labels v hv I l hl
    by_cases hsmall : l.length ≤ s
    · exact (h τ n labels v hv I l hsmall).trans (le_max_left _ _)
    · exact (h' τ n labels v hv I l (by omega)).2.trans (le_max_right _ _)

variable {G : Type*} [Group G]

theorem regular_prefixFactor_absolute_derivative_bound (R : RegularPathConnection G) (T : ℝ) (hT : 0 ≤ T) (s : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ τ n m (a : PrefixFactor), a.origin (R.connection τ) n m →
      ∀ v : ℤ→ℝ, absoluteChronological n m v → AbsoluteTimeLimit n m v T →
      ∀ I (l : List ℤ), l.length ≤ s →
        |formCoordinateDerivs l (fun w=>absoluteTimeForm n m (a.pullback n).2 w I) v| ≤
          D*(1+((n+m:ℕ):ℝ))^(l.length+1) := by
  obtain ⟨D₀,hD₀,h₀⟩ := regular_curvatureDerivs_le R s
  obtain ⟨D₁,hD₁,h₁⟩ := regular_weightedBody_deriv_bound R T hT s
  let D := 1+D₀+D₁
  refine ⟨D,by unfold D; linarith,?_⟩
  intro τ n m a ha v hv ht I l hl
  obtain ⟨hr,labels,ha⟩ := ha
  let r := a.motions
  let w := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v)
  let z : Fin (n+r)→ℝ := fun i => w i.val
  have hz : validCutCoordinates z := prefixAbsoluteCuts_valid n r m hr v hv
  have he (i : ℤ) (hi : i∈chartAxes (n+r)) : w i=cutCoordinates z i := by
    have hi' := Finset.mem_Ico.mp hi
    let k : Fin (n+r) := ⟨i.toNat,by omega⟩
    have hk : i=(k.val:ℤ) := by dsimp [k]; omega
    rw [hk,cutCoordinates_axis]
  rcases ha with hcurv|⟨hr',kind,hweighted⟩
  · let f := Gr.d ((R.connection τ).form (n+r) labels)
    have ha' (z : ℤ→ℝ) : supportedOn (chartAxes (n+r)) (f z) := fun I hi =>
      chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) _ _ _ I hi
    have hd : DependsOnAxes (chartAxes (n+r)) f := fun v w h => chartFiniteDependence_d (R.finiteDependence τ) _ _ _ _ h
    have hs : Gr.GCD ∞ f := (Gr.GCD.oneForm ((R.connection τ).smooth _ _)).d (by simp)
    change |formCoordinateDerivs l (fun w=>absoluteTimeForm n m (concatMotionPullback n r a.coefficient) w I) v| ≤ _
    rw [signed_absolute_prefix_derivs_abs hcurv]
    have hcoef (J : Finset ℤ) (q : List ℤ) (hq : q.length=l.length) :
        |formCoordinateDerivs q (fun w=>f w J) (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v)| ≤ D₀ := by
      have hd' : DependsOnAxes (chartAxes (n+r)) (fun w=>f w J) := fun x y h=>congrArg (fun Z : Gr ℝ=>Z J) (hd x y h)
      rw [(formCoordinateDerivs_dependsOn _ q _ hd') _ (cutCoordinates z) (by
        intro i hi; rw [prefixTimeMatrix_coordinates n r m hr _ _ hi]; exact he i hi)]
      exact h₀ τ (n+r) labels z hz J q (hq ▸ hl)
    have hb := prefixAbsolute_derivative_bound n r m (n+r) hr f hs ha' hd (by omega) (fun w=>prefixTimeMatrix_depends n r m hr w f hd) v l D₀ hD₀ hcoef I
    exact hb.trans (by
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (by unfold D; linarith) (by positivity))
  · let f := (weightedBody (chartAxes (n+r)) (n+r:ℕ) ((R.connection τ).coeff (n+r+1) (Fin.snoc labels 1)) kind).coefficient
    have h := regular_weightedBody_support_depends R τ (n+r) labels kind
    have hSmooth := weightedBody_smooth (R.connection τ) (n+r) labels kind
    have hu := prefixAbsoluteCuts_duration n r m hr' v T hv ht
    let u : ℝ≥0 := ⟨w (n+r:ℕ),hu.1⟩
    let w' := update (cutCoordinates z) ((n+r:ℕ):ℤ) (u:ℝ)
    change |formCoordinateDerivs l (fun w=>absoluteTimeForm n m (concatMotionPullback n r a.coefficient) w I) v| ≤ _
    rw [signed_absolute_prefix_derivs_abs hweighted]
    have hcoef (J : Finset ℤ) (q : List ℤ) (hq : q.length=l.length) :
        |formCoordinateDerivs q (fun w=>f w J) (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v)| ≤ D₁ := by
      have hd : DependsOnAxes (chartAxes (n+r+1)) (fun w=>f w J) := fun x y he=>congrArg (fun Z : Gr ℝ=>Z J) (h.2 x y he)
      rw [(formCoordinateDerivs_dependsOn _ q _ hd) _ w' (by
        intro i hi
        rw [chartAxes_succ] at hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rw [prefixTimeMatrix_next n r m hr']
          change w ((n+r:ℕ):ℤ)=update (cutCoordinates z) ((n+r:ℕ):ℤ) (u:ℝ) ((n+r:ℕ):ℤ)
          rw [update_self]; rfl
        · rw [prefixTimeMatrix_coordinates n r m hr _ _ hi]
          unfold w'
          rw [update_of_ne (by have := Finset.mem_Ico.mp hi; omega)]
          exact he i hi)]
      exact h₁ τ (n+r) labels z hz u hu.2 kind J q (hq ▸ hl)
    have hb := prefixAbsolute_derivative_bound n r m (n+r+1) hr f hSmooth h.1 h.2 (by omega)
      (fun w=>prefixTimeMatrix_depends_next n r m hr' w f h.2) v l D₁ hD₁ hcoef I
    exact hb.trans (by
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (by unfold D; linarith) (by positivity))

theorem regular_trace_absolute_derivative_bound (R : RegularPathConnection G) (T : ℝ) (hT : 0 ≤ T) (s : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ τ (p : TraceChart G) (l : List (SingleLetter G)) (v : ℤ→ℝ),
      absoluteChronological p.n (intervalNumber l) v → AbsoluteTimeLimit p.n (intervalNumber l) v T →
      ∀ x∈traceGradedFactors (R.connection τ) p l, ∀ I (q : List ℤ), q.length ≤ s →
        |formCoordinateDerivs q (fun w=>absoluteTimeForm p.n (intervalNumber l) x.2 w I) v| ≤
          D*(1+((p.n+intervalNumber l:ℕ):ℝ))^(q.length+1) := by
  obtain ⟨D,hD,h⟩ := regular_prefixFactor_absolute_derivative_bound R T hT s
  refine ⟨D,hD,?_⟩
  intro τ p l v hv ht x hx I q hq
  obtain ⟨a,ha,rfl⟩ := gradedFactor_origin (R.connection τ) p l x hx
  exact h τ p.n (intervalNumber l) a ha v hv ht I q hq

end Novikov.PathCalculus
