module

public import Novikov.PathFixedn
public import Novikov.PathFiniteChartOperators
public import Novikov.PathCovariantBounds
public import Novikov.PathOuterDifferentialBound
public import Novikov.PathNoDifferentialConvergence
public import Novikov.PathNormalEvaluationBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr ScalarStep Novikov.IntegratedWords
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

def chartZeroCoefficientBound (f : ChartFamily G) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ n labels (v : Fin n→ℝ), validCutCoordinates v → ∀ I, |f n labels (cutCoordinates v) I| ≤ C^(n+1)

omit [Group G] in
theorem chartFamily_terminal_coeff_bound (f : ChartFamily G) (hAxes : chartFiniteAxes f) (hBound : chartZeroCoefficientBound f) :
    ∃ C : ℝ, 1 ≤ C  ∧  ∀ (n m : ℕ), 0 < m → ∀ (labels : Fin (n+m+1) → G)
      (v : Fin (n+m) → ℝ), validCutCoordinates v → ∀ I,
      |absoluteMotionHom n m (f (n+m) labels (cutCoordinates v)) I|  ≤ 
        (1+(n:ℝ)+m) * C^(n+m+1) := by
  obtain ⟨C,hC,h⟩ := hBound
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro n m hm labels v hv I
  let g := f (n+m) labels (cutCoordinates v)
  have hg : supportedOn (chartAxes (n+m)) g := fun I hi => hAxes _ _ _ _ hi
  let D := (max 1 C)^(n+m+1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hb : ∀ J, |g J| ≤ D := by
    intro J
    have hp := h (n+m) labels v hv J
    have hp' : |g J| ≤ C^(n+m+1) := hp
    exact hp'.trans (pow_le_pow_left₀ hC (le_max_right _ _) _)
  have hb' : ∀ J, |Gr.interior (chartAxes (n+m)) g J| ≤ ((n+m:ℕ):ℝ)*D := by
    intro J
    simpa [chartAxes_card] using interior_coeff_bound (chartAxes (n+m)) g D hD hb J
  calc
    _  ≤  D+((n+m:ℕ):ℝ)*D :=
      absoluteMotionHom_coeff_bound n m hm g hg D _ hD (by positivity) hb hb' I
    _ = _ := by unfold D; push_cast; ring

omit [Group G] in
theorem chartFamily_absoluteTerminal_bound (f : ChartFamily G) (hAxes : chartFiniteAxes f) (hDep : chartFiniteDependence f) (hBound : chartZeroCoefficientBound f) :
    ∃ C : ℝ, 1 ≤ C  ∧  ∀ (n m : ℕ), 0 < m → ∀ (labels : Fin (n+m+1) → G) (v : ℤ→ℝ),
      absoluteChronological n m v → ∀ I,
        |absoluteTimeForm n m (concatMotionPullback n m (f (n+m) labels)) v I|  ≤ 
          (1+(n:ℝ)+m)*C^(n+m+1) := by
  obtain ⟨C,hC,h⟩ := chartFamily_terminal_coeff_bound f hAxes hBound
  refine ⟨C,hC,?_⟩
  intro n m hm labels v hv I
  rw [absoluteTimeForm_concatMotion]
  let w := concatMotionCuts n m (shearCoordinates (inverseShears (cumulativeShears n m)) v)
  let z : Fin (n+m) → ℝ := fun i => w i.val
  have hz : validCutCoordinates z := absoluteMotionCuts_valid n m hm v hv
  have he : f (n+m) labels w = f (n+m) labels (cutCoordinates z) := by
    apply hDep
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    let j : Fin (n+m) := ⟨i.toNat,by omega⟩
    have hj : i=(j.val:ℤ) := by dsimp [j]; omega
    rw [hj,cutCoordinates_axis]
  change |absoluteMotionHom n m (f (n+m) labels w) I|  ≤  _
  rw [he]
  exact h n m hm labels z hz I

omit [Group G] in
theorem chartFamily_absoluteTerminal_bound_all (f : ChartFamily G) (hAxes : chartFiniteAxes f) (hDep : chartFiniteDependence f) (hBound : chartZeroCoefficientBound f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n m (labels : Fin (n+m+1) → G) (v : ℤ→ℝ),
      absoluteChronological n m v → ∀ I,
        |absoluteTimeForm n m (concatMotionPullback n m (f (n+m) labels)) v I| ≤
          (1+(n:ℝ)+m)*C^(n+m+1) := by
  obtain ⟨C₁,hC₁,h₁⟩ := chartFamily_absoluteTerminal_bound f hAxes hDep hBound
  obtain ⟨C₀,hC₀,h₀⟩ := hBound
  let C := max C₁ C₀
  have hC : 1≤C := hC₁.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n m labels v hv I
  cases m with
  | zero =>
    let z : Fin n→ℝ := fun i=>v i.val
    have hz : validCutCoordinates z :=
      ⟨fun i j hij => hv.1 _ _ (by omega) (by omega) (by omega),
        fun i => hv.2.1 _ (by omega) (by omega)⟩
    have hcheck : f n labels v = f n labels (cutCoordinates z) := by
      apply hDep
      intro i hi
      let t : Fin n := ⟨i.toNat,by have := Finset.mem_Ico.mp hi; omega⟩
      have ht : i=(t.val:ℤ) := by dsimp [t]; have := Finset.mem_Ico.mp hi; omega
      rw [ht,cutCoordinates_axis]
    simp only [Nat.add_zero,Nat.cast_zero,add_zero]
    change |f n labels v I| ≤ (1+(n:ℝ))*C^(n+1)
    rw [hcheck]
    have hp := h₀ n labels z hz I
    have hp' : |f n labels (cutCoordinates z) I| ≤ C^(n+1) :=
      hp.trans (pow_le_pow_left₀ hC₀ (le_max_right _ _) _)
    exact hp'.trans (by have := pow_nonneg (by linarith : 0≤C) (n+1); nlinarith)
  | succ m => exact (h₁ n (m+1) (Nat.zero_lt_succ _) labels v hv I).trans (by gcongr; exact le_max_left _ _)

theorem regular_singleWord_fixedCoefficient_bound_chart (R : RegularPathConnection G) (f : ChartFamily G) (hAxes : chartFiniteAxes f) (hDep : chartFiniteDependence f) (hBound : chartZeroCoefficientBound f) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C D : ℝ, 1 ≤ C  ∧  1 ≤ D  ∧  ∀ τ (p : TraceChart G) (l : List (SingleLetter G)),
      elapsed l ≤ T → ∀ (v : Fin p.n→ℝ), validCutCoordinates v → ∀ I⊆chartAxes p.n,
      |applySingleWord (R.connection τ) l f p.n p.labels (cutCoordinates v) I|  ≤ 
        (2:ℝ)^(p.n+2*intervalNumber l) * D^(l.length+traceFactorWeight l) *
        (1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l) *
        (1+(p.n:ℝ)+intervalNumber l)*C^(p.n+intervalNumber l+1) := by
  obtain ⟨C,hC,h₁⟩ := chartFamily_absoluteTerminal_bound_all f hAxes hDep hBound
  obtain ⟨D,hD,hD'⟩ := regular_trace_absolute_factors_bound R T hT
  refine ⟨C,D,hC,hD,?_⟩
  intro τ p l htime v hv I hI
  let n := p.n
  let m := intervalNumber l
  let k := traceFactorWeight l
  let Cx := R.connection τ
  let steps := compileTrace Cx p l
  let factors := (bodyFactors (deferredBodies steps)).prod
  let terminal := terminalTrace p l
  let F := f terminal.n terminal.labels
  have hfin : FiniteConnection Cx := ⟨R.finiteAxes τ,R.finiteDependence τ⟩
  rw [compileTrace_product_formula Cx hfin p l f]
  change |extractList (wordExtractions steps) (factors * bodyPullbackList (deferredBodies steps) F) (cutCoordinates v) I|  ≤  _
  apply extracted_coefficient_bound _ _ _ _ _ (by positivity)
  intro q hq
  let w := shearCoordinates (cumulativeShears n m) q.cuts
  have hw : absoluteChronological n m w := extractQuery_absoluteChronological Cx p l v hv I q hq
  have hwT : AbsoluteTimeLimit n m w T := extractQuery_absoluteTimeLimit Cx p l (cutCoordinates v) I q T htime hq
  let A := D^(l.length+k) * (1+(k:ℝ))^((3/4:ℝ)*k)
  let B := (1+(n:ℝ)+m)*C^(n+m+1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hfactor : ∀ J, |absoluteTimeForm n m factors w J|  ≤  A := fun J =>
    traceGradedFactors_absolute_uniform_bound Cx p l w J D hD (hD' τ p l w hw hwT)
  have hterminal : ∀ J, |absoluteTimeForm n m (bodyPullbackList (deferredBodies steps) F) w J| ≤ B := by
    intro J
    rw [bodyPullbackList_compileTrace]
    have he : terminal.n=n+m := terminalTrace_n p l
    have hh (t : TraceChart G) (ht : t.n=n+m) :
        |absoluteTimeForm n m (concatMotionPullback n m (f t.n t.labels)) w J| ≤ B := by
      rcases t with ⟨s,labels⟩
      change s=n+m at ht
      subst s
      exact h₁ n m labels w hw J
    exact hh terminal he
  let M := (2:ℝ)^q.monomial.card*A*B
  have hM : 0 ≤ M := by unfold M; positivity
  have hb : monomialSupBound (absoluteTimeForm n m (factors * bodyPullbackList (deferredBodies steps) F) w) q.monomial.card M := by
    intro J hJ
    rw [absoluteTimeForm_mul]
    exact (abs_mul_coeff_le _ _ J A B hA hfactor hterminal).trans_eq (by unfold M; rw [hJ])
  have hrel := relativeTime_coefficient_bound n m q.monomial.card q.cuts (factors * bodyPullbackList (deferredBodies steps) F) M hM hb
  have hsize := (extractQuery_properties _ _ _ _ hq).2
  have hmcount : verticalCount (wordExtractions steps)  ≤  m := by
    change verticalCount (wordExtractions (compileTrace Cx p l)) ≤ _
    rw [traceExtractions_eq]
    change verticalCount (traceExtractions p.n l) ≤ intervalNumber l
    rw [← traceExtractions_length p.n l]
    exact List.countP_le_length
  have hcard : I.card ≤ n := by simpa [chartAxes_card] using Finset.card_le_card hI
  calc
    _  ≤  (2:ℝ)^(m-1)*M := hrel _ rfl
    _ = (2:ℝ)^(m-1+q.monomial.card)*A*B := by unfold M; rw [pow_add]; ring
    _  ≤  _ := by
      have hh : m-1+q.monomial.card ≤ n+2*m := by omega
      unfold A B n m k
      calc
        _  ≤  (2:ℝ)^(p.n+2*intervalNumber l) * (D^(l.length+traceFactorWeight l) *
          (1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)) *
          ((1+(p.n:ℝ)+intervalNumber l)*C^(p.n+intervalNumber l+1)) := by
          gcongr
          norm_num
        _ = _ := by ring


theorem D_testForm_zeroCoefficientBound (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (f : TestForm G) :
    chartZeroCoefficientBound ((R.connection τ).D f.charts) := by
  obtain ⟨B,hB,hθ⟩ := regular_connectionDerivs_le R 1
  obtain ⟨C₀,hC₀,h₀⟩ := f.coordinateBound 0
  obtain ⟨C₁,hC₁,h₁⟩ := f.coordinateBound 1
  let C := max 1 (max C₀ C₁)
  have hC : 1≤C := le_max_left _ _
  have hC0 : 0≤C := by linarith
  let E := (2:ℝ)^(1+1)*(1+B)
  have hE : 0≤E := by unfold E; positivity
  refine ⟨E*C,mul_nonneg hE hC0,?_⟩
  intro n labels v hv I
  have haxes := (FiniteChartFamily.differential R τ f.charts ⟨f.finiteAxes,f.finiteDependence⟩).1
  by_cases hI : I⊆chartAxes n
  · let M := C^(n+1)
    have hM : 0≤M := pow_nonneg hC0 _
    have hF (r : List ℤ) (hr : r.length≤1) (J : Finset ℤ) :
        |localDerivs r (f.charts n labels) (cutCoordinates v) J| ≤ M := by
      rw [localDerivs_coeff]
      by_cases hzero : r.length=0
      · have he := h₀ n labels v hv J r hzero
        exact he.trans (pow_le_pow_left₀ hC₀ ((le_max_left _ _).trans (le_max_right _ _)) _)
      · have he := h₁ n labels v hv J r (by omega)
        exact he.trans (pow_le_pow_left₀ hC₁ ((le_max_right _ _).trans (le_max_right _ _)) _)
    have h' := covariant_iterate_derivative_bound ((R.connection τ).form n labels) (f.charts n labels)
      (Gr.GCD.oneForm ((R.connection τ).smooth n labels)) (f.smooth n labels) (chartAxes n) 1 (cutCoordinates v)
      B M hB hM (fun r hr _ J _=>hθ τ n labels v hv J r hr) (fun r hr _ J _=>hF r hr J)
    have he := h' 1 [] (by simp) (by simp) I hI
    change |((R.connection τ).D f.charts) n labels (cutCoordinates v) I| ≤ _ at he
    rw [chartAxes_card] at he
    have hb := outerGrowth_bound B hB n 1 1 le_rfl
    simp only [one_mul] at hb
    exact he.trans (by
      calc _ ≤ E^(n+1)*M := mul_le_mul_of_nonneg_right hb hM
           _ = (E*C)^(n+1) := by change E^(n+1)*C^(n+1)=(E*C)^(n+1); exact (mul_pow _ _ _).symm)
  · rw [haxes n labels (cutCoordinates v) I hI,abs_zero]
    positivity

theorem regular_singleWord_inputD_bound (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (f : TestForm G)
    (T : ℝ) (hT : 0≤T) :
    ∃ C D : ℝ, 1≤C ∧ 1≤D ∧ ∀ (p : TraceChart G) (l : List (SingleLetter G)),
      elapsed l ≤ T → ∀ (v : Fin p.n→ℝ), validCutCoordinates v → ∀ I⊆chartAxes p.n,
      |applySingleWord (R.connection τ) l ((R.connection τ).D f.charts) p.n p.labels (cutCoordinates v) I| ≤
        (2:ℝ)^(p.n+2*intervalNumber l)*D^(l.length+traceFactorWeight l)*
        (1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)*
        (1+(p.n:ℝ)+intervalNumber l)*C^(p.n+intervalNumber l+1) := by
  have hf := FiniteChartFamily.differential R τ f.charts ⟨f.finiteAxes,f.finiteDependence⟩
  obtain ⟨C,D,hC,hD,hb⟩ := regular_singleWord_fixedCoefficient_bound_chart R ((R.connection τ).D f.charts)
    hf.1 hf.2 (D_testForm_zeroCoefficientBound R τ f) T hT
  exact ⟨C,D,hC,hD,hb τ⟩

def evaluatedScalarInputs {m : ℕ} (C : ChartConnection G) (q : IntegratedWord m) (u : Times m)
    (g : Fin (m+1)→G) (x y : ChartTestValue G) (f z : SmoothChart G) : ℝ :=
  let w := expandWord (timeAssignment q.word u) g
  x.evaluate (evaluateFirst C w f)*y.evaluate (evaluateSecond C w z)

theorem evaluateFirst_noDiff_input_abs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (m : ℕ)
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G) (hq : noDifferentialWord q.word)
    (x : ChartTestValue G) (f : SmoothChart G) :
    |x.evaluate (evaluateFirst (R.connection τ) (expandWord (timeAssignment q.word u) g) f)| =
      |applySingleWord (R.connection τ) (ScalarStep.letters (program .x (expandWord (timeAssignment q.word u) g))) f x.n x.labels (cutCoordinates x.v) x.monomial| := by
  have he := scalarRun_noDiff_abs (R.connection τ) (R.isInvariant τ) _ (expandedProgram_noDifferential q u g hq .x) f x.n x.labels (cutCoordinates x.v) x.monomial
  rw [run_first,smoothFirstWord_eval] at he
  exact he

theorem evaluateSecond_noDiff_input_abs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (m : ℕ)
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G) (hq : noDifferentialWord q.word)
    (y : ChartTestValue G) (f : SmoothChart G) :
    |y.evaluate (evaluateSecond (R.connection τ) (expandWord (timeAssignment q.word u) g) f)| =
      |applySingleWord (R.connection τ) (ScalarStep.letters (program .y (expandWord (timeAssignment q.word u) g))) f y.n y.labels (cutCoordinates y.v) y.monomial| := by
  have he := scalarRun_noDiff_abs (R.connection τ) (R.isInvariant τ) _ (expandedProgram_noDifferential q u g hq .y) f y.n y.labels (cutCoordinates y.v) y.monomial
  rw [run_second,smoothSecondWord_eval] at he
  exact he

theorem regular_noDifferential_inputPair_bound (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (x y : ChartTestValue G)
    (f z : SmoothChart G) (hf : FiniteChartFamily (f : ChartFamily G)) (hz : FiniteChartFamily (z : ChartFamily G))
    (hfb : chartZeroCoefficientBound (f : ChartFamily G)) (hzb : chartZeroCoefficientBound (z : ChartFamily G))
    (T : ℝ) (hT : 0 ≤ T) (c : ℕ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ m (q : IntegratedWord m),
      SyntaxBound c q.word → noDifferentialWord q.word → ∀ u∈timeSimplex m T, ∀ g : Fin (m+1)→G,
        |evaluatedScalarInputs (R.connection τ) q u g x y f z| ≤ fixedCoefficientMajorant L (x.n+y.n) (c+2) m := by
  obtain ⟨Cx,Dx,hCx,hDx,hx⟩ := regular_singleWord_fixedCoefficient_bound_chart R f hf.1 hf.2 hfb T hT
  obtain ⟨Cy,Dy,hCy,hDy,hy⟩ := regular_singleWord_fixedCoefficient_bound_chart R z hz.1 hz.2 hzb T hT
  let C := max Cx Cy
  let D := max Dx Dy
  have hC : 1 ≤ C := hCx.trans (le_max_left _ _)
  have hD : 1 ≤ D := hDx.trans (le_max_left _ _)
  let L := 4*C^2*D^(9+3*c)*(1+(c:ℝ))^(c+1)
  have hL : 1 ≤ L := by
    unfold L
    have hC' : 1 ≤ C^2 := one_le_pow₀ hC
    have hD' : 1 ≤ D^(9+3*c) := one_le_pow₀ hD
    have hA' : 1 ≤ (1+(c:ℝ))^(c+1) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) c])
    calc
      1 = (1:ℝ)*1*1*1 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  refine ⟨L,hL,?_⟩
  intro m q hq hd u hu g
  let w := expandWord (timeAssignment q.word u) g
  let lx := letters (program .x w)
  let ly := letters (program .y w)
  have hMajorant : 0 ≤ fixedCoefficientMajorant L (x.n+y.n) (c+2) m := fixedCoefficientMajorant_nonneg _ (by unfold L; positivity) _ _ _
  by_cases hX : x.monomial⊆chartAxes x.n
  · by_cases hY : y.monomial⊆chartAxes y.n
    · have htx : elapsed lx ≤ T := by
        rw [show elapsed lx = sideTime q .x u from elapsed_expand q u hu.1 g .x]
        have he := sideTime_add q u
        have htotal : totalTime u ≤ T := hu.2
        linarith [htotal,sideTime_nonneg q .y u hu.1]
      have hty : elapsed ly ≤ T := by
        rw [show elapsed ly = sideTime q .y u from elapsed_expand q u hu.1 g .y]
        have he := sideTime_add q u
        have htotal : totalTime u ≤ T := hu.2
        linarith [htotal,sideTime_nonneg q .x u hu.1]
      let X := (2:ℝ)^(x.n+2*intervalNumber lx)*D^(lx.length+traceFactorWeight lx)*
        (1+(traceFactorWeight lx:ℝ))^((3/4:ℝ)*traceFactorWeight lx)*(1+(x.n:ℝ)+intervalNumber lx)*C^(x.n+intervalNumber lx+1)
      let Y := (2:ℝ)^(y.n+2*intervalNumber ly)*D^(ly.length+traceFactorWeight ly)*
        (1+(traceFactorWeight ly:ℝ))^((3/4:ℝ)*traceFactorWeight ly)*(1+(y.n:ℝ)+intervalNumber ly)*C^(y.n+intervalNumber ly+1)
      have hX' : |x.evaluate (evaluateFirst (R.connection τ) w (f : ChartFamily G))| ≤ X := by
        rw [evaluateFirst_noDiff_input_abs R τ m q u g hd x f]
        have H := hx τ ⟨x.n,x.labels⟩ lx htx x.v x.valid x.monomial hX
        exact H.trans (by unfold X C D; gcongr <;> exact le_max_left _ _)
      have hY' : |y.evaluate (evaluateSecond (R.connection τ) w (z : ChartFamily G))| ≤ Y := by
        rw [evaluateSecond_noDiff_input_abs R τ m q u g hd y z]
        have H := hy τ ⟨y.n,y.labels⟩ ly hty y.v y.valid y.monomial hY
        exact H.trans (by unfold Y C D; gcongr <;> exact le_max_right _ _)
      have hLen (s : Side) : (letters (program s w)).length ≤ 3*m+c+1 := by
        have h := program_letters_length w s
        change _ ≤ (expandWord (timeAssignment q.word u) g).length at h
        rw [expandedWord_length] at h
        have hword := syntaxBound_length hq
        rw [q.length_eq] at hword
        omega
      obtain ⟨hM,hK,hOuter⟩ := expandedWord_syntax q u g hq
      have hW : traceFactorWeight lx+traceFactorWeight ly ≤ m+c := by
        change traceFactorWeight lx+traceFactorWeight ly+outer (program .x w)+outer (program .y w) ≤ m+c at hK
        omega
      change |x.evaluate (evaluateFirst (R.connection τ) w (f : ChartFamily G))*y.evaluate (evaluateSecond (R.connection τ) w (z : ChartFamily G))| ≤ _
      rw [abs_mul]
      exact (mul_le_mul hX' hY' (abs_nonneg _) (by unfold X; positivity)).trans (pair_fixed_majorant_arithmetic x.n y.n _ _ _ _ _ _ c m C D hC hD hM hW (hLen .x) (hLen .y))
    · have hfinite := FiniteChartFamily.singleWord R τ ly z hz
      have hz0 := hfinite.1 y.n y.labels (cutCoordinates y.v) y.monomial hY
      change |x.evaluate (evaluateFirst (R.connection τ) w f)*y.evaluate (evaluateSecond (R.connection τ) w z)| ≤ _
      rw [abs_mul,evaluateSecond_noDiff_input_abs R τ m q u g hd y z]
      change _ * |applySingleWord (R.connection τ) ly z y.n y.labels (cutCoordinates y.v) y.monomial| ≤ _
      rw [hz0,abs_zero,mul_zero]; exact hMajorant
  · have hfinite := FiniteChartFamily.singleWord R τ lx f hf
    have hf0 := hfinite.1 x.n x.labels (cutCoordinates x.v) x.monomial hX
    change |x.evaluate (evaluateFirst (R.connection τ) w f)*y.evaluate (evaluateSecond (R.connection τ) w z)| ≤ _
    rw [abs_mul,evaluateFirst_noDiff_input_abs R τ m q u g hd x f]
    change |applySingleWord (R.connection τ) lx f x.n x.labels (cutCoordinates x.v) x.monomial| * _ ≤ _
    rw [hf0,abs_zero,zero_mul]; exact hMajorant

end Novikov.PathCalculus
