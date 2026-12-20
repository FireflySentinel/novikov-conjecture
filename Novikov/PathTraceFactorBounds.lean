module

public import Novikov.PathBodyBound
public import Novikov.PathFactorOrigin

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Function
open scoped BigOperators NNReal

theorem signed_absolute_prefix_abs {f g : LocalForm} (hs : SignedForm f g) (n r m : ℕ) (v : ℤ→ℝ) (I : Finset ℤ) :
    |absoluteTimeForm n m (concatMotionPullback n r f) v I| =
      |absoluteTimeForm n m (concatMotionPullback n r g) v I| := by
  rcases hs with rfl|rfl
  · rfl
  · rw [absoluteTimeForm,shearSequence_eval,absoluteTimeForm,shearSequence_eval]
    change |shearSequenceHom _ (concatMotionForms n r (-g _)) I| =
      |shearSequenceHom _ (concatMotionForms n r (g _)) I|
    rw [map_neg,map_neg,Gr.neg_apply,abs_neg]

def AbsoluteTimeLimit (n m : ℕ) (v : ℤ→ℝ) (T : ℝ) : Prop :=
    ∀ i, (n:ℤ) ≤ i → i < ((n+m:ℕ):ℤ) → v i ≤ T

theorem prefixAbsoluteCuts_duration (n r m : ℕ) (hr : r < m) (v : ℤ→ℝ) (T : ℝ)
    (hv : absoluteChronological n m v) (ht : AbsoluteTimeLimit n m v T) :
    let u := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v) (n+r:ℕ)
    0 ≤ u  ∧  u ≤ T := by
  dsimp only
  rw [prefixAbsoluteCuts_next n r m hr]
  by_cases h : r=0
  · subst r
    simp only [Nat.add_zero,ite_true,sub_zero]
    exact ⟨hv.2.2.1 (n:ℤ) (by omega) (by omega),ht (n:ℤ) (by omega) (by omega)⟩
  · rw [ite_eq_right h]
    exact ⟨sub_nonneg.mpr (hv.2.2.2 _ _ (by omega) (by omega) (by omega)),
      (sub_le_self _ (hv.2.2.1 _ (by omega) (by omega))).trans (ht _ (by omega) (by omega))⟩

theorem absoluteMotionHom_zero (n : ℕ) (f : Gr ℝ) : absoluteMotionHom n 0 f = f := rfl

theorem absoluteMotionHom_coeff_bound_all (n r : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+r)) f)
    (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : ∀ I, |f I| ≤ D) (he : ∀ I, |Gr.interior (chartAxes (n+r)) f I| ≤ E) (I : Finset ℤ) :
    |absoluteMotionHom n r f I|  ≤  D+E := by
  by_cases hr : r=0
  · subst r
    rw [absoluteMotionHom_zero]
    exact (hd I).trans (le_add_of_nonneg_right hE)
  · exact absoluteMotionHom_coeff_bound n r (by omega) f hf D E hD hE hd he I

variable {G : Type*} [Group G]

theorem regular_prefixFactor_absolute_bound (R : RegularPathConnection G) (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ, 1 ≤ D  ∧  ∀ τ n m (a : PrefixFactor), a.origin (R.connection τ) n m →
      ∀ v : ℤ→ℝ, absoluteChronological n m v → AbsoluteTimeLimit n m v T →
      ∀ I, |absoluteTimeForm n m (a.pullback n).2 v I| ≤ D := by
  obtain ⟨B₀,hB₀,h₀⟩ := R.uniformDerivs 0
  obtain ⟨B₁,hB₁,h₁⟩ := regular_fullContractions_bound R
  obtain ⟨B₂,hB₂,h₂⟩ := regular_weightedBody_coefficient_bounds R
  let K := (1+B₂*T)*Real.exp (B₂*T)
  let D := 1+B₀+B₁+2*K
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨D,by unfold D; linarith,?_⟩
  intro τ n m a ha v hv ht I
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
    have hf (z : ℤ→ℝ) : supportedOn (chartAxes (n+r)) (f z) :=
      fun I hi => chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) _ _ _ I hi
    change |absoluteTimeForm n m (concatMotionPullback n r a.coefficient) v I| ≤ D
    rw [signed_absolute_prefix_abs hcurv,absoluteTimeForm_prefix n r m hr _ hf]
    have hfz : f w=f (cutCoordinates z) := chartFiniteDependence_d (R.finiteDependence τ) _ _ _ _ he
    change |absoluteMotionHom n r (f w) I| ≤ D
    rw [hfz]
    have hb (J : Finset ℤ) : |f (cutCoordinates z) J| ≤ B₀ := (h₀ τ (n+r) labels z hz J [] rfl).2
    have hi (J : Finset ℤ) : |Gr.interior (chartAxes (n+r)) (f (cutCoordinates z)) J| ≤ B₁ :=
      (h₁ τ (n+r) labels z hz J).2
    exact (absoluteMotionHom_coeff_bound_all n r _ (hf _) B₀ B₁ hB₀ hB₁ hb hi I).trans (by unfold D; linarith)
  · let f := (weightedBody (chartAxes (n+r)) (n+r:ℕ)
      ((R.connection τ).coeff (n+r+1) (Fin.snoc labels 1)) kind).coefficient
    have hf := regular_weightedBody_support_depends R τ (n+r) labels kind
    change |absoluteTimeForm n m (concatMotionPullback n r a.coefficient) v I| ≤ D
    rw [signed_absolute_prefix_abs hweighted,absoluteTimeForm_prefix n r m hr _ hf.1]
    have hu := prefixAbsoluteCuts_duration n r m hr' v T hv ht
    let u : ℝ≥0 := ⟨w (n+r:ℕ),hu.1⟩
    let w' := update (cutCoordinates z) ((n+r:ℕ):ℤ) (u:ℝ)
    have hw : f w=f w' := by
      apply hf.2
      intro i hi
      rw [chartAxes_succ] at hi
      rcases Finset.mem_insert.mp hi with hi|hi
      · subst i; change w ((n+r:ℕ):ℤ) = update (cutCoordinates z) ((n+r:ℕ):ℤ) (u:ℝ) ((n+r:ℕ):ℤ)
        rw [update_self]
        rfl
      · rw [show w' i=cutCoordinates z i by unfold w'; rw [update_of_ne (by have := Finset.mem_Ico.mp hi; omega)]]
        exact he i hi
    change |absoluteMotionHom n r (f w) I| ≤ D
    rw [hw]
    have hcomp (J : Finset ℤ) := h₂ τ (n+r) labels z hz u kind J
    have hmono : (1+B₂*(u:ℝ))*Real.exp (B₂*(u:ℝ))  ≤  K := by unfold K; gcongr <;> exact hu.2
    have hmono' : B₂*(u:ℝ)*Real.exp (B₂*(u:ℝ))  ≤  K := by
      refine le_trans ?_ hmono; gcongr; linarith
    have hb (J : Finset ℤ) : |f w' J| ≤ K := (hcomp J).1.trans hmono
    have hi (J : Finset ℤ) : |Gr.interior (chartAxes (n+r)) (f w') J| ≤ K := (hcomp J).2.trans hmono'
    exact (absoluteMotionHom_coeff_bound_all n r _ (hf.1 _) K K hK hK hb hi I).trans (by unfold D; linarith)

theorem regular_trace_absolute_factors_bound (R : RegularPathConnection G) (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ, 1 ≤ D  ∧  ∀ τ (p : TraceChart G) (l : List (SingleLetter G)) (v : ℤ→ℝ),
      absoluteChronological p.n (intervalNumber l) v → AbsoluteTimeLimit p.n (intervalNumber l) v T →
      ∀ x∈traceGradedFactors (R.connection τ) p l, ∀ I,
        |absoluteTimeForm p.n (intervalNumber l) x.2 v I| ≤ D := by
  obtain ⟨D,hD,h⟩ := regular_prefixFactor_absolute_bound R T hT
  refine ⟨D,hD,?_⟩
  intro τ p l v hv ht x hx I
  obtain ⟨a,ha,rfl⟩ := gradedFactor_origin (R.connection τ) p l x hx
  exact h τ p.n (intervalNumber l) a ha v hv ht I

end Novikov.PathCalculus
