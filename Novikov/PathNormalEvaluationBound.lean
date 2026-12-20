module

public import Novikov.PathOuterDifferentialBound
public import Novikov.PathNoDifferentialConvergence

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr ScalarStep IntegratedWords MeasureTheory Set Function
open scoped NNReal BigOperators

variable {G : Type*} [Group G]

theorem scalarRun_normal_abs (C : ChartConnection G) (hC : Invariant C) (l : List (ScalarStep G))
    (hl : Ordered l) (f : SmoothChart G) (n : ℕ) (labels : Fin (n+1)→G) (v : ℤ→ℝ) (I : Finset ℤ) :
    |((run C l f : SmoothChart G) : ChartFamily G) n labels v I| =
      |(C.D^[outer l] (applySingleWord C (letters l) f)) n labels v I| := by
  rw [normalize hC l hl]
  have he : (((differential C)^[outer l] (runSingle C (letters l) f) : SmoothChart G) : ChartFamily G) =
      C.D^[outer l] (applySingleWord C (letters l) f) := by
    rw [differential_iterate_val,runSingle_eq]
  cases phase l <;> cases parity l <;> simp [ScalarStep.flip,gradeIf]
  · rw [he]
  · change |Gr.bar ((((differential C)^[outer l] (runSingle C (letters l) f) : SmoothChart G) : ChartFamily G) n labels v) I| = _
    rw [he,Gr.bar_apply,abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul]
  · rw [he]
  · change |Gr.bar ((((differential C)^[outer l] (runSingle C (letters l) f) : SmoothChart G) : ChartFamily G) n labels v) I| = _
    rw [he,Gr.bar_apply,abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul]

theorem evaluateFirst_normal_abs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (m : ℕ)
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G) (hq : TimedNormal (timeAssignment q.word u)) (x : ChartTestValue G) :
    let l := program .x (expandWord (timeAssignment q.word u) g)
    |x.evaluate (evaluateFirst (R.connection τ) (expandWord (timeAssignment q.word u) g) x.form.charts)| =
      |((R.connection τ).D^[outer l] (applySingleWord (R.connection τ) (letters l) x.form.charts)) x.n x.labels (cutCoordinates x.v) x.monomial| := by
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  have he := scalarRun_normal_abs (R.connection τ) (R.isInvariant τ) _ (expandWord_ordered .x _ g hq) f x.n x.labels (cutCoordinates x.v) x.monomial
  rw [run_first,smoothFirstWord_eval] at he
  exact he

theorem evaluateSecond_normal_abs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (m : ℕ)
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G) (hq : TimedNormal (timeAssignment q.word u)) (y : ChartTestValue G) :
    let l := program .y (expandWord (timeAssignment q.word u) g)
    |y.evaluate (evaluateSecond (R.connection τ) (expandWord (timeAssignment q.word u) g) y.form.charts)| =
      |((R.connection τ).D^[outer l] (applySingleWord (R.connection τ) (letters l) y.form.charts)) y.n y.labels (cutCoordinates y.v) y.monomial| := by
  let f : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  have he := scalarRun_normal_abs (R.connection τ) (R.isInvariant τ) _ (expandWord_ordered .y _ g hq) f y.n y.labels (cutCoordinates y.v) y.monomial
  rw [run_second,smoothSecondWord_eval] at he
  exact he

def normalFixedMajorant (s n m k l : ℕ) (C D : ℝ) : ℝ :=
  (2:ℝ)^(s+n+2*m)*(1+(l:ℝ))^s*(1+((n+m:ℕ):ℝ))^(3*s+1)*D^(l+k)*(1+(k:ℝ))^((3/4:ℝ)*k)*C^(n+m+1)

def normalMajorantBase (c : ℕ) (C D : ℝ) : ℝ :=
  ((2:ℝ)^(2*c)*(c+5:ℝ)^(2*c))*(4*C^2*D^(9+3*c)*(1+(c:ℝ))^(c+1))

theorem normalPair_majorant_arithmetic (nx ny mx my kx ky lx ly c m : ℕ) (C D : ℝ)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hm : mx+my=m) (hk : kx+ky ≤ m+c)
    (hlx : lx ≤ 3*m+c+1) (hly : ly ≤ 3*m+c+1) :
    normalFixedMajorant c nx mx kx lx C D * normalFixedMajorant c ny my ky ly C D ≤
      fixedCoefficientMajorant (normalMajorantBase c C D) (nx+ny) (9*c+2) m := by
  let d := nx+ny
  let N : ℝ := 1+(d:ℝ)+m
  let L := 4*C^2*D^(9+3*c)*(1+(c:ℝ))^(c+1)
  let E := (2:ℝ)^(2*c)*(c+5:ℝ)^(2*c)
  let X := (2:ℝ)^(nx+2*mx)*D^(lx+kx)*(1+(kx:ℝ))^((3/4:ℝ)*kx)*(1+(nx:ℝ)+mx)*C^(nx+mx+1)
  let Y := (2:ℝ)^(ny+2*my)*D^(ly+ky)*(1+(ky:ℝ))^((3/4:ℝ)*ky)*(1+(ny:ℝ)+my)*C^(ny+my+1)
  let Px := (2:ℝ)^c*(1+(lx:ℝ))^c*(1+((nx+mx:ℕ):ℝ))^(3*c)
  let Py := (2:ℝ)^c*(1+(ly:ℝ))^c*(1+((ny+my:ℕ):ℝ))^(3*c)
  have hpair : X*Y ≤ fixedCoefficientMajorant L d (c+2) m := pair_fixed_majorant_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ hC hD hm hk hlx hly
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) m]
  have hEx : 1+(lx:ℝ) ≤ (c+5:ℝ)*N := by
    have h : (lx:ℝ) ≤ 3*(m:ℝ)+c+1 := by exact_mod_cast hlx
    unfold N; nlinarith
  have hEy : 1+(ly:ℝ) ≤ (c+5:ℝ)*N := by
    have h : (ly:ℝ) ≤ 3*(m:ℝ)+c+1 := by exact_mod_cast hly
    unfold N; nlinarith
  have hNx : 1+((nx+mx:ℕ):ℝ) ≤ N := by unfold N d; exact_mod_cast show 1+(nx+mx) ≤ 1+(nx+ny)+m by omega
  have hNy : 1+((ny+my:ℕ):ℝ) ≤ N := by unfold N d; exact_mod_cast show 1+(ny+my) ≤ 1+(nx+ny)+m by omega
  have hP : Px*Py ≤ E*N^(8*c) := by
    calc
      _ ≤ ((2:ℝ)^c*((c+5:ℝ)*N)^c*N^(3*c))*((2:ℝ)^c*((c+5:ℝ)*N)^c*N^(3*c)) := by unfold Px Py; gcongr
      _ = _ := by unfold E; rw [mul_pow,show 2*c=c+c by omega,show 8*c=c+3*c+c+3*c by omega]; simp only [pow_add]; ring
  have hE : 1 ≤ E := by
    unfold E
    have h₁ : 1 ≤ (2:ℝ)^(2*c) := one_le_pow₀ (by norm_num)
    have h₂ : 1 ≤ (c+5:ℝ)^(2*c) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) c])
    nlinarith
  calc
    _ = (Px*Py)*(X*Y) := by unfold normalFixedMajorant Px Py X Y; rw [pow_add,pow_add,pow_add (1+((nx+mx:ℕ):ℝ)) (3*c) 1,pow_add (1+((ny+my:ℕ):ℝ)) (3*c) 1]; push_cast; ring
    _ ≤ (E*N^(8*c))*fixedCoefficientMajorant L d (c+2) m := mul_le_mul hP hpair (by positivity) (by positivity)
    _ ≤ E^(d+m+1)*N^(8*c)*fixedCoefficientMajorant L d (c+2) m := by
      have he : E ≤ E^(d+m+1) := (pow_one E).symm.le.trans (pow_le_pow_right₀ hE (by omega))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by unfold fixedCoefficientMajorant L; positivity)
    _ = _ := by
      change E^(d+m+1)*N^(8*c)*(L^(d+m+1)*N^(c+2)*(1+(m:ℝ))^((3/4:ℝ)*m))=(E*L)^(d+m+1)*N^(9*c+2)*(1+(m:ℝ))^((3/4:ℝ)*m)
      rw [mul_pow E L,show 9*c+2=8*c+(c+2) by omega,pow_add N (8*c) (c+2)]
      ring

theorem regular_normal_fixedCoefficient_bound (R : RegularPathConnection G) (x y : ChartTestValue G)
    (T : ℝ) (hT : 0 ≤ T) (c : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ τ m (q : IntegratedWord m),
      SyntaxBound c q.word → ∀ u∈timeSimplex m T, TimedNormal (timeAssignment q.word u) → ∀ g : Fin (m+1)→G,
        |evaluatedScalar (R.connection τ) q u g x y| ≤ fixedCoefficientMajorant L (x.n+y.n) (9*c+2) m := by
  obtain ⟨Cx,Dx,hCx,hDx,hx⟩ := regular_singleWord_D_bound R x.form T hT c
  obtain ⟨Cy,Dy,hCy,hDy,hy⟩ := regular_singleWord_D_bound R y.form T hT c
  let C := max Cx Cy
  let D := max Dx Dy
  have hC : 1 ≤ C := hCx.trans (le_max_left _ _)
  have hD : 1 ≤ D := hDx.trans (le_max_left _ _)
  let L := normalMajorantBase c C D
  refine ⟨L,by unfold L normalMajorantBase; positivity,?_⟩
  intro τ m q hq u hu hnormal g
  let w := expandWord (timeAssignment q.word u) g
  let l := program .x w
  let r := program .y w
  let lx := letters l
  let ly := letters r
  obtain ⟨hM,hK,hOuter⟩ := expandedWord_syntax q u g hq
  have hOuterX : outer l ≤ c := by change outer l+outer r ≤ c at hOuter; omega
  have hOuterY : outer r ≤ c := by change outer l+outer r ≤ c at hOuter; omega
  have htx : elapsed lx ≤ T := by
    rw [show elapsed lx = sideTime q .x u from elapsed_expand q u hu.1 g .x]
    have he := sideTime_add q u
    have ht : totalTime u≤T := hu.2
    linarith [ht,sideTime_nonneg q .y u hu.1]
  have hty : elapsed ly ≤ T := by
    rw [show elapsed ly = sideTime q .y u from elapsed_expand q u hu.1 g .y]
    have he := sideTime_add q u
    have ht : totalTime u≤T := hu.2
    linarith [ht,sideTime_nonneg q .x u hu.1]
  let X := normalFixedMajorant c x.n (intervalNumber lx) (traceFactorWeight lx) lx.length C D
  let Y := normalFixedMajorant c y.n (intervalNumber ly) (traceFactorWeight ly) ly.length C D
  have hX : |x.evaluate (evaluateFirst (R.connection τ) w x.form.charts)| ≤ X := by
    rw [evaluateFirst_normal_abs R τ m q u g hnormal]
    change |((R.connection τ).D^[outer l] (applySingleWord (R.connection τ) lx x.form.charts)) x.n x.labels (cutCoordinates x.v) x.monomial| ≤ X
    by_cases hI : x.monomial⊆chartAxes x.n
    · exact (hx τ ⟨x.n,x.labels⟩ lx htx x.v x.valid x.monomial hI (outer l) hOuterX).trans (by unfold X normalFixedMajorant C D; gcongr <;> exact le_max_left _ _)
    · have hf := FiniteChartFamily.singleWord R τ lx x.form.charts ⟨x.form.finiteAxes,x.form.finiteDependence⟩
      have hg := FiniteChartFamily.differential_iterate R τ _ hf (outer l)
      rw [hg.1 x.n x.labels (cutCoordinates x.v) x.monomial hI,abs_zero]
      unfold X normalFixedMajorant; positivity
  have hY : |y.evaluate (evaluateSecond (R.connection τ) w y.form.charts)| ≤ Y := by
    rw [evaluateSecond_normal_abs R τ m q u g hnormal]
    change |((R.connection τ).D^[outer r] (applySingleWord (R.connection τ) ly y.form.charts)) y.n y.labels (cutCoordinates y.v) y.monomial| ≤ Y
    by_cases hI : y.monomial⊆chartAxes y.n
    · exact (hy τ ⟨y.n,y.labels⟩ ly hty y.v y.valid y.monomial hI (outer r) hOuterY).trans (by unfold Y normalFixedMajorant C D; gcongr <;> exact le_max_right _ _)
    · have hf := FiniteChartFamily.singleWord R τ ly y.form.charts ⟨y.form.finiteAxes,y.form.finiteDependence⟩
      have hg := FiniteChartFamily.differential_iterate R τ _ hf (outer r)
      rw [hg.1 y.n y.labels (cutCoordinates y.v) y.monomial hI,abs_zero]
      unfold Y normalFixedMajorant; positivity
  have hLen (s : Side) : (letters (program s w)).length ≤ 3*m+c+1 := by
    have h := program_letters_length w s
    change _ ≤ (expandWord (timeAssignment q.word u) g).length at h
    rw [expandedWord_length] at h
    have hword := syntaxBound_length hq
    rw [q.length_eq] at hword
    omega
  have hW : traceFactorWeight lx+traceFactorWeight ly ≤ m+c := by
    change traceFactorWeight lx+traceFactorWeight ly+outer l+outer r ≤ m+c at hK
    omega
  change |x.evaluate (evaluateFirst (R.connection τ) w x.form.charts)*y.evaluate (evaluateSecond (R.connection τ) w y.form.charts)| ≤ _
  rw [abs_mul]
  exact (mul_le_mul hX hY (abs_nonneg _) (by unfold X normalFixedMajorant; positivity)).trans
    (normalPair_majorant_arithmetic x.n y.n _ _ _ _ _ _ c m C D hC hD hM hW (hLen .x) (hLen .y))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def NormalSeries (s : AdmissibleSeries) : Prop := ∀ m q, q∈s.1 m → ∀ u : Times m, TimedNormal (timeAssignment q.word u)

theorem regular_normal_series_absoluteSummable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) (hn : NormalSeries s) :
    Summable (fun m=>((s.1 m).map fun q=>‖evaluateIntegratedWord (R.connection τ) α p q x y h‖).sum) := by
  obtain ⟨T₀,c,K,hT₀,hK,hcount,hword⟩ := s.2
  apply evaluateSeries_summable_of_supported_coefficient_bound
  intro T hT
  obtain ⟨L,hL,hb⟩ := regular_normal_fixedCoefficient_bound R x y T hT c
  exact ⟨L,hL,9*c+2,fun m q hq u hu g=>hb τ m q (hword m q hq).1 u hu (hn m q hq u) g⟩

theorem regular_normal_series_integrable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) (hn : NormalSeries s) :
    SeriesIntegrable (R.connection τ) α p x y h s.1 := by
  obtain ⟨T,c,K,hT,hK,hcount,hword⟩ := s.2
  obtain ⟨L,hL,hb⟩ := regular_normal_fixedCoefficient_bound R x y T hT c
  intro m q hq
  simp_rw [wordKernel_eq (R.connection τ) α p x y h m q]
  obtain ⟨hsyntax,hcont,hsupp,_⟩ := hword m q hq
  exact evaluateIntegratedWord_integrable (R.connection τ) α p q x y h T _
    (fixedCoefficientMajorant_nonneg _ hL _ _ _) (fun u hu g=>hb τ m q hsyntax u hu (hn m q hq u) g) hcont.continuousOn hsupp

theorem regular_normal_series_summable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) (hn : NormalSeries s) :
    SeriesSummable (R.connection τ) α p x y h s.1 := by
  have hs := regular_normal_series_absoluteSummable R τ α p x y h s hn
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
