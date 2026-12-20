module

public import Novikov.PathTerminalDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators

theorem linearCoordinates_dependence (T : Finset ℤ) (a : ℤ→ℤ→ℝ) :
    DependsOnAxes T (linearCoordinates T a) := by
  intro v w hw
  funext i
  unfold linearCoordinates
  apply Finset.sum_congr rfl
  intro j hj
  rw [hw j hj]

theorem prefixAbsolute_dependsOnAxes (n r m : ℕ) (hr : r ≤ m) (f : LocalForm)
    (haxes : ∀ v,supportedOn (chartAxes (n+r)) (f v))
    (hq : ∀ v, f (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v) =
      f (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v))) :
    DependsOnAxes (chartAxes (n+m)) (absoluteTimeForm n m (concatMotionPullback n r f)) := by
  intro v w he
  rw [absoluteTimeForm_prefix n r m hr _ haxes,absoluteTimeForm_prefix n r m hr _ haxes,← hq,← hq]
  exact congrArg (absoluteMotionHom n r ∘ f) (linearCoordinates_dependence _ _ v w he)

theorem signed_absolute_prefix_dependsOnAxes {f g : LocalForm} (hs : SignedForm f g) (n r m : ℕ)
    (hg : DependsOnAxes (chartAxes (n+m)) (absoluteTimeForm n m (concatMotionPullback n r g))) :
    DependsOnAxes (chartAxes (n+m)) (absoluteTimeForm n m (concatMotionPullback n r f)) := by
  rcases hs with rfl|rfl
  · exact hg
  · intro v w he
    have hh (z : ℤ→ℝ) : absoluteTimeForm n m (concatMotionPullback n r (-g)) z =
        -(absoluteTimeForm n m (concatMotionPullback n r g) z) := by
      rw [absoluteTimeForm,shearSequence_eval]
      change shearSequenceHom _ (concatMotionForms n r (-g _))= _
      rw [map_neg,map_neg,absoluteTimeForm,shearSequence_eval]
      rfl
    rw [hh,hh,hg v w he]

variable {G : Type*} [Group G]

theorem testForm_absoluteTerminal_dependsOnAxes (f : TestForm G) (n m : ℕ) (labels : Fin (n+m+1)→G) :
    DependsOnAxes (chartAxes (n+m)) (absoluteTimeForm n m (concatMotionPullback n m (f.charts (n+m) labels))) := by
  have hf (v : ℤ→ℝ) : supportedOn (chartAxes (n+m)) (f.charts (n+m) labels v) := fun I hI=>f.finiteAxes _ _ _ _ hI
  have hd : DependsOnAxes (chartAxes (n+m)) (f.charts (n+m) labels) := f.finiteDependence _ _
  exact prefixAbsolute_dependsOnAxes n m m le_rfl _ hf (fun w=>prefixTimeMatrix_depends n m m le_rfl w _ hd)

theorem regular_prefixFactor_absolute_dependsOnAxes (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (n m : ℕ)
    (a : PrefixFactor) (ha : a.origin (R.connection τ) n m) :
    DependsOnAxes (chartAxes (n+m)) (absoluteTimeForm n m (a.pullback n).2) := by
  obtain ⟨hr,labels,ha⟩ := ha
  let r := a.motions
  change DependsOnAxes (chartAxes (n+m)) (absoluteTimeForm n m (concatMotionPullback n r a.coefficient))
  rcases ha with hcurv|⟨hr',kind,hweighted⟩
  · let f := Gr.d ((R.connection τ).form (n+r) labels)
    have ha' (v : ℤ→ℝ) : supportedOn (chartAxes (n+r)) (f v) := fun I hi=>chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) _ _ _ I hi
    have hd : DependsOnAxes (chartAxes (n+r)) f := fun v w h=>chartFiniteDependence_d (R.finiteDependence τ) _ _ _ _ h
    exact signed_absolute_prefix_dependsOnAxes hcurv n r m (prefixAbsolute_dependsOnAxes n r m hr f ha' (fun w=>prefixTimeMatrix_depends n r m hr w f hd))
  · let f := (weightedBody (chartAxes (n+r)) (n+r:ℕ) ((R.connection τ).coeff (n+r+1) (Fin.snoc labels 1)) kind).coefficient
    have h := regular_weightedBody_support_depends R τ (n+r) labels kind
    exact signed_absolute_prefix_dependsOnAxes hweighted n r m (prefixAbsolute_dependsOnAxes n r m hr f h.1 (fun w=>prefixTimeMatrix_depends_next n r m hr' w f h.2))

theorem regular_trace_absolute_dependsOnAxes (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (p : TraceChart G)
    (l : List (SingleLetter G)) (x : ℕ×LocalForm) (hx : x∈traceGradedFactors (R.connection τ) p l) :
    DependsOnAxes (chartAxes (p.n+intervalNumber l)) (absoluteTimeForm p.n (intervalNumber l) x.2) := by
  obtain ⟨a,ha,rfl⟩ := gradedFactor_origin (R.connection τ) p l x hx
  exact regular_prefixFactor_absolute_dependsOnAxes R τ _ _ a ha

theorem regular_traceProduct_absolute_dependsOnAxes (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (SingleLetter G)) :
    DependsOnAxes (chartAxes (p.n+intervalNumber l))
      (absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace (R.connection τ) p l))).prod) := by
  intro v w he
  rw [← traceGradedFactors_forms,absoluteTimeForm_listProd,absoluteTimeForm_listProd]
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro x hx
  exact regular_trace_absolute_dependsOnAxes R τ p l x hx v w he

end Novikov.PathCalculus
