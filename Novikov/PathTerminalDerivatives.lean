module

public import Novikov.PathTraceDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

variable {G : Type*} [Group G]

omit [Group G] in
theorem chartCoefficientBound_le {f : ChartFamily G} (h : chartCoefficientBound f) (s : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n labels (v : Fin n→ℝ), validCutCoordinates v → ∀ I (l : List ℤ),
      l.length ≤ s → |formCoordinateDerivs l (fun w=>f n labels w I) (cutCoordinates v)| ≤ C^(n+1) := by
  induction s with
  | zero =>
    obtain ⟨C,hC,h'⟩ := h 0
    refine ⟨max 1 C,le_max_left _ _,?_⟩
    intro n labels v hv I l hl
    exact (h' n labels v hv I l (by omega)).trans (pow_le_pow_left₀ hC (le_max_right _ _) _)
  | succ s ih =>
    obtain ⟨C,hC,h'⟩ := ih
    obtain ⟨D,hD,h''⟩ := h (s+1)
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    intro n labels v hv I l hl
    by_cases hl' : l.length ≤ s
    · exact (h' n labels v hv I l hl').trans (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _)
    · exact (h'' n labels v hv I l (by omega)).trans (pow_le_pow_left₀ hD (le_max_right _ _) _)

theorem prefixAbsolute_smooth (n r m N : ℕ) (hr : r ≤ m) (f : LocalForm) (hf : Gr.GCD ∞ f)
    (haxes : ∀ v, supportedOn (chartAxes (n+r)) (f v)) (hd : DependsOnAxes (chartAxes N) f)
    (hq : ∀ v, f (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v) =
      f (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v))) :
    Gr.GCD ∞ (absoluteTimeForm n m (concatMotionPullback n r f)) := by
  let g := f ∘ linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r)
  have he : absoluteTimeForm n m (concatMotionPullback n r f) = fun v=>absoluteMotionHom n r (g v) := by
    funext v
    rw [absoluteTimeForm_prefix n r m hr _ haxes]
    change _=absoluteMotionHom n r (f (linearCoordinates _ _ v))
    rw [hq]
  rw [he]
  exact absoluteMotionHom_smooth _ _ _ (linearCoordinates_localForm_smooth _ _ _ _ hf hd) (fun v=>haxes _)

theorem testForm_absoluteTerminal_smooth (f : TestForm G) (n m : ℕ) (labels : Fin (n+m+1)→G) :
    Gr.GCD ∞ (absoluteTimeForm n m (concatMotionPullback n m (f.charts (n+m) labels))) := by
  have haxes (v : ℤ→ℝ) : supportedOn (chartAxes (n+m)) (f.charts (n+m) labels v) := fun I hI=>f.finiteAxes _ _ _ _ hI
  have hd : DependsOnAxes (chartAxes (n+m)) (f.charts (n+m) labels) := f.finiteDependence _ _
  exact prefixAbsolute_smooth n m m (n+m) le_rfl _ (f.smooth _ _) haxes hd (fun w=>prefixTimeMatrix_depends n m m le_rfl w _ hd)

theorem testForm_absoluteTerminal_derivative_bound (f : TestForm G) (s : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n m (labels : Fin (n+m+1)→G) (v : ℤ→ℝ), absoluteChronological n m v →
      ∀ I (l : List ℤ), l.length ≤ s →
      |formCoordinateDerivs l (fun w=>absoluteTimeForm n m (concatMotionPullback n m (f.charts (n+m) labels)) w I) v| ≤
        (1+((n+m:ℕ):ℝ))^(l.length+1)*C^(n+m+1) := by
  obtain ⟨C,hC,h⟩ := chartCoefficientBound_le f.coordinateBound s
  refine ⟨C,hC,?_⟩
  intro n m labels v hv I l hl
  let g := f.charts (n+m) labels
  have haxes (v : ℤ→ℝ) : supportedOn (chartAxes (n+m)) (g v) := fun I hI=>f.finiteAxes _ _ _ _ hI
  have hd : DependsOnAxes (chartAxes (n+m)) g := f.finiteDependence _ _
  let w := concatMotionCuts n m (shearCoordinates (inverseShears (cumulativeShears n m)) v)
  let z : Fin (n+m)→ℝ := fun i=>w i.val
  have hz : validCutCoordinates z := prefixAbsoluteCuts_valid n m m le_rfl v hv
  have hcoef (J : Finset ℤ) (q : List ℤ) (hq : q.length=l.length) :
      |formCoordinateDerivs q (fun w=>g w J) (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n m) v)| ≤ C^(n+m+1) := by
    have hd' : DependsOnAxes (chartAxes (n+m)) (fun w=>g w J) := fun x y he=>congrArg (fun Z : Gr ℝ=>Z J) (hd x y he)
    rw [(formCoordinateDerivs_dependsOn _ q _ hd') _ (cutCoordinates z) (by
      intro i hi
      rw [prefixTimeMatrix_coordinates n m m le_rfl _ _ hi]
      have hi' := Finset.mem_Ico.mp hi
      let j : Fin (n+m) := ⟨i.toNat,by omega⟩
      have hj : i=(j.val:ℤ) := by dsimp [j]; omega
      rw [hj,cutCoordinates_axis])]
    exact h (n+m) labels z hz J q (hq ▸ hl)
  exact prefixAbsolute_derivative_bound n m m (n+m) le_rfl g (f.smooth _ _) haxes hd le_rfl
    (fun w=>prefixTimeMatrix_depends n m m le_rfl w g hd) v l _ (by positivity) hcoef I

theorem signed_absolute_prefix_smooth {f g : LocalForm} (hs : SignedForm f g) (n r m : ℕ)
    (hg : Gr.GCD ∞ (absoluteTimeForm n m (concatMotionPullback n r g))) :
    Gr.GCD ∞ (absoluteTimeForm n m (concatMotionPullback n r f)) := by
  rcases hs with rfl|rfl
  · exact hg
  · have he : absoluteTimeForm n m (concatMotionPullback n r (-g)) = -(absoluteTimeForm n m (concatMotionPullback n r g)) := by
      funext v
      rw [absoluteTimeForm,shearSequence_eval]
      change shearSequenceHom _ (concatMotionForms n r (-g _)) = -(absoluteTimeForm n m (concatMotionPullback n r g) v)
      rw [map_neg,map_neg,absoluteTimeForm,shearSequence_eval]
      rfl
    rw [he]; exact hg.neg

theorem regular_prefixFactor_absolute_smooth (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (n m : ℕ)
    (a : PrefixFactor) (ha : a.origin (R.connection τ) n m) :
    Gr.GCD ∞ (absoluteTimeForm n m (a.pullback n).2) := by
  obtain ⟨hr,labels,ha⟩ := ha
  let r := a.motions
  change Gr.GCD ∞ (absoluteTimeForm n m (concatMotionPullback n r a.coefficient))
  rcases ha with hcurv|⟨hr',kind,hweighted⟩
  · let f := Gr.d ((R.connection τ).form (n+r) labels)
    have ha' (v : ℤ→ℝ) : supportedOn (chartAxes (n+r)) (f v) := fun I hi=>chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) _ _ _ I hi
    have hd : DependsOnAxes (chartAxes (n+r)) f := fun v w h=>chartFiniteDependence_d (R.finiteDependence τ) _ _ _ _ h
    have hs : Gr.GCD ∞ f := (Gr.GCD.oneForm ((R.connection τ).smooth _ _)).d (by simp)
    exact signed_absolute_prefix_smooth hcurv n r m (prefixAbsolute_smooth n r m (n+r) hr f hs ha' hd (fun w=>prefixTimeMatrix_depends n r m hr w f hd))
  · let f := (weightedBody (chartAxes (n+r)) (n+r:ℕ) ((R.connection τ).coeff (n+r+1) (Fin.snoc labels 1)) kind).coefficient
    have h := regular_weightedBody_support_depends R τ (n+r) labels kind
    exact signed_absolute_prefix_smooth hweighted n r m (prefixAbsolute_smooth n r m (n+r+1) hr f
      (weightedBody_smooth _ _ _ _) h.1 h.2 (fun w=>prefixTimeMatrix_depends_next n r m hr' w f h.2))

theorem regular_trace_absolute_smooth (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (p : TraceChart G)
    (l : List (SingleLetter G)) (x : ℕ×LocalForm) (hx : x∈traceGradedFactors (R.connection τ) p l) :
    Gr.GCD ∞ (absoluteTimeForm p.n (intervalNumber l) x.2) := by
  obtain ⟨a,ha,rfl⟩ := gradedFactor_origin (R.connection τ) p l x hx
  exact regular_prefixFactor_absolute_smooth R τ _ _ a ha

end Novikov.PathCalculus
