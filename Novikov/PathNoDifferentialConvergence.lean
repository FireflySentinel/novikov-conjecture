module

public import Novikov.PathFixedn
public import Novikov.PathSyntaxSides
public import Novikov.PathMajorantArithmetic
public import Novikov.ChartWordFaces
public import Novikov.DefectEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr ScalarStep IntegratedWords MeasureTheory Set
open scoped NNReal BigOperators

variable {G : Type*} [Group G]

theorem scalarRun_noDiff_abs (C : ChartConnection G) (hC : Invariant C) (l : List (ScalarStep G))
    (hl : ∀ a∈l,a ≠ .diff) (f : SmoothChart G) (n : ℕ) (labels : Fin (n+1)→G) (v : ℤ→ℝ) (I : Finset ℤ) :
    |((run C l f : SmoothChart G) : ChartFamily G) n labels v I| = |applySingleWord C (letters l) f n labels v I| := by
  have hordered : Ordered l := by
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a l ih =>
      refine List.pairwise_cons.mpr ⟨?_,ih (fun b hb=>hl b (by simp [hb]))⟩
      intro b hb _
      exact hl b (by simp [hb])
  rw [normalize hC l hordered,outer_zero hl,Function.iterate_zero,id_eq]
  have he := runSingle_eq C (letters l) f
  cases phase l <;> cases parity l <;> simp [ScalarStep.flip,gradeIf]
  · rw [he]
  · change |Gr.bar (((runSingle C (letters l) f : SmoothChart G) : ChartFamily G) n labels v) I| = _
    rw [he,Gr.bar_apply,abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul]
  · rw [he]
  · change |Gr.bar (((runSingle C (letters l) f : SmoothChart G) : ChartFamily G) n labels v) I| = _
    rw [he,Gr.bar_apply,abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul]

theorem expandedWord_noDiff {m : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (h : noDifferentialWord q.word) : ∀ a∈expandWord (timeAssignment q.word u) g,a.noDifferential := by
  intro a ha
  cases a with
  | translation g => trivial
  | letter a =>
    cases a with
    | interval k s u => trivial
    | curvature s => trivial
    | differential s =>
      have H : TimedOperator.differential s∈timeAssignment q.word u := by
        rw [← expandWord_timed (timeAssignment q.word u) g]
        exact List.mem_filterMap.mpr ⟨ExpandedOperator.letter (.differential s),ha,rfl⟩
      exact (timeAssignmentAux_noDifferential _ q.word 0 h _ H s rfl).elim

theorem evaluateFirst_noDiff_abs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (m : ℕ)
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G) (hq : noDifferentialWord q.word) (x : ChartTestValue G) :
    |x.evaluate (evaluateFirst (R.connection τ) (expandWord (timeAssignment q.word u) g) x.form.charts)| =
      |applySingleWord (R.connection τ) (letters (program .x (expandWord (timeAssignment q.word u) g))) x.form.charts x.n x.labels (cutCoordinates x.v) x.monomial| := by
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  have he := scalarRun_noDiff_abs (R.connection τ) (R.isInvariant τ) _ (expandedProgram_noDifferential q u g hq .x) f x.n x.labels (cutCoordinates x.v) x.monomial
  rw [run_first,smoothFirstWord_eval] at he
  exact he

theorem evaluateSecond_noDiff_abs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (m : ℕ)
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G) (hq : noDifferentialWord q.word) (y : ChartTestValue G) :
    |y.evaluate (evaluateSecond (R.connection τ) (expandWord (timeAssignment q.word u) g) y.form.charts)| =
      |applySingleWord (R.connection τ) (letters (program .y (expandWord (timeAssignment q.word u) g))) y.form.charts y.n y.labels (cutCoordinates y.v) y.monomial| := by
  let f : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  have he := scalarRun_noDiff_abs (R.connection τ) (R.isInvariant τ) _ (expandedProgram_noDifferential q u g hq .y) f y.n y.labels (cutCoordinates y.v) y.monomial
  rw [run_second,smoothSecondWord_eval] at he
  exact he


theorem regular_noDifferential_fixedCoefficient_bound (R : RegularPathConnection G) (x y : ChartTestValue G)
    (T : ℝ) (hT : 0 ≤ T) (c : ℕ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ τ m (q : IntegratedWord m),
      SyntaxBound c q.word → noDifferentialWord q.word → ∀ u∈timeSimplex m T, ∀ g : Fin (m+1)→G,
        |evaluatedScalar (R.connection τ) q u g x y| ≤ fixedCoefficientMajorant L (x.n+y.n) (c+2) m := by
  obtain ⟨Cx,Dx,hCx,hDx,hx⟩ := regular_singleWord_fixedCoefficient_bound R x.form T hT
  obtain ⟨Cy,Dy,hCy,hDy,hy⟩ := regular_singleWord_fixedCoefficient_bound R y.form T hT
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
  intro τ m q hq hd u hu g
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
      have hX' : |x.evaluate (evaluateFirst (R.connection τ) w x.form.charts)| ≤ X := by
        rw [evaluateFirst_noDiff_abs R τ m q u g hd]
        have H := hx τ ⟨x.n,x.labels⟩ lx htx x.v x.valid x.monomial hX
        exact H.trans (by unfold X C D; gcongr <;> exact le_max_left _ _)
      have hY' : |y.evaluate (evaluateSecond (R.connection τ) w y.form.charts)| ≤ Y := by
        rw [evaluateSecond_noDiff_abs R τ m q u g hd]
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
      change |x.evaluate (evaluateFirst (R.connection τ) w x.form.charts)*y.evaluate (evaluateSecond (R.connection τ) w y.form.charts)| ≤ _
      rw [abs_mul]
      exact (mul_le_mul hX' hY' (abs_nonneg _) (by unfold X; positivity)).trans (pair_fixed_majorant_arithmetic x.n y.n _ _ _ _ _ _ c m C D hC hD hM hW (hLen .x) (hLen .y))
    · have h := (faceCompatible_secondWord R τ y.form.faceCompatible (ValidAxisSupport.of_finiteAxes y.form.finiteAxes) w (expandedWord_noDiff q u g hd)).2
      have hz : y.evaluate (evaluateSecond (R.connection τ) w y.form.charts)=0 := h y.n y.labels y.v y.valid y.monomial hY
      change |x.evaluate (evaluateFirst (R.connection τ) w x.form.charts)*y.evaluate (evaluateSecond (R.connection τ) w y.form.charts)| ≤ _
      rw [hz,mul_zero,abs_zero]; exact hMajorant
  · have h := (faceCompatible_firstWord R τ x.form.faceCompatible (ValidAxisSupport.of_finiteAxes x.form.finiteAxes) w (expandedWord_noDiff q u g hd)).2
    have hz : x.evaluate (evaluateFirst (R.connection τ) w x.form.charts)=0 := h x.n x.labels x.v x.valid x.monomial hX
    change |x.evaluate (evaluateFirst (R.connection τ) w x.form.charts)*y.evaluate (evaluateSecond (R.connection τ) w y.form.charts)| ≤ _
    rw [hz,zero_mul,abs_zero]; exact hMajorant


variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem regular_noDifferential_series_absoluteSummable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) (hd : ∀ m q, q∈s.1 m → noDifferentialWord q.word) :
    Summable (fun m => ((s.1 m).map fun q=>‖evaluateIntegratedWord (R.connection τ) α p q x y h‖).sum) := by
  obtain ⟨T₀,c,K,hT₀,hK,hcount,hword⟩ := s.2
  apply evaluateSeries_summable_of_supported_coefficient_bound
  intro T hT
  obtain ⟨L,hL,hb⟩ := regular_noDifferential_fixedCoefficient_bound R x y T hT c
  exact ⟨L,by linarith,c+2,fun m q hq u hu g=>hb τ m q (hword m q hq).1 (hd m q hq) u hu g⟩

theorem regular_noDifferential_series_integrable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) (hd : ∀ m q, q∈s.1 m → noDifferentialWord q.word) :
    SeriesIntegrable (R.connection τ) α p x y h s.1 := by
  obtain ⟨T,c,K,hT,hK,hcount,hword⟩ := s.2
  obtain ⟨L,hL,hb⟩ := regular_noDifferential_fixedCoefficient_bound R x y T hT c
  intro m q hq
  simp_rw [wordKernel_eq (R.connection τ) α p x y h m q]
  obtain ⟨hsyntax,hcont,hsupp,_⟩ := hword m q hq
  exact evaluateIntegratedWord_integrable (R.connection τ) α p q x y h T _
    (fixedCoefficientMajorant_nonneg _ (by linarith) _ _ _) (fun u hu g=>hb τ m q hsyntax (hd m q hq) u hu g) hcont.continuousOn hsupp

theorem regular_noDifferential_series_summable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) (hd : ∀ m q, q∈s.1 m → noDifferentialWord q.word) :
    SeriesSummable (R.connection τ) α p x y h s.1 := by
  have hs := regular_noDifferential_series_absoluteSummable R τ α p x y h s hd
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs
  intro m
  have hh (l : List (IntegratedWord m)) : ‖(l.map fun q=>evaluateIntegratedWord (R.connection τ) α p q x y h).sum‖≤
      (l.map fun q=>‖evaluateIntegratedWord (R.connection τ) α p q x y h‖).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add_right ih _)
  exact hh (s.1 m)

end Novikov.PathCalculus
