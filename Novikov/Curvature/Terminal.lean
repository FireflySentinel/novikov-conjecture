module

public import Novikov.Curvature.ScoreDifferential
public import Novikov.Curvature.FinalCutoff
public import Novikov.Curvature.ScoreColumns
public import Novikov.Curvature.SmoothedVelocity

@[expose] public section

open scoped BigOperators ContDiff Matrix
open Matrix Finset Set MeasureTheory Filter

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

def highScoreCentres (r : ℝ) (μ : G → ℝ) : Set G := {g | 58/100 < (scoreMatrix r *ᵥ μ) g}

omit [DecidableEq G] in
theorem highScoreCentres_dist {r : ℝ} (hr : 0 < r) (μ : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hmass : ∑ g, μ g = 1) {x y : G}
    (hx : x ∈ highScoreCentres r μ) (hy : y ∈ highScoreCentres r μ) : dist x y < 4*r := by
  by_contra! hxy
  have hpair (g : G) : scoreMatrix r x g + scoreMatrix r y g ≤ 1 := by
    have h : 2*r ≤ dist x g ∨ 2*r ≤ dist y g := by
      by_contra! h
      linarith [dist_triangle x g y, dist_comm g y, h.1,h.2]
    rcases h with h|h
    · have hz : scoreMatrix r x g = 0 := scoreKernel_eq_zero hr h
      rw [hz,zero_add]
      exact scoreMatrix_le_one _ _ _
    · have hz : scoreMatrix r y g = 0 := scoreKernel_eq_zero hr h
      rw [hz,add_zero]
      exact scoreMatrix_le_one _ _ _
  have hs : (scoreMatrix r *ᵥ μ) x + (scoreMatrix r *ᵥ μ) y ≤ 1 := by
    simp only [Matrix.mulVec,dotProduct,← Finset.sum_add_distrib,← add_mul]
    calc ∑ g, (scoreMatrix r x g + scoreMatrix r y g)*μ g ≤ ∑ g, 1*μ g :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hpair g) (hμ g)
      _ = _ := by simpa using hmass
  change 58/100 < (scoreMatrix r *ᵥ μ) x at hx
  change 58/100 < (scoreMatrix r *ᵥ μ) y at hy
  linarith

open Classical in
omit [DecidableEq G] in
theorem highScoreCentres_card {r : ℝ} (hr : 0 < r) (μ : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hmass : ∑ g, μ g = 1) (N : ℕ)
    (hball : ∀ g : G, (Finset.univ.filter fun h : G => dist g h < 4*r).card ≤ N) :
    (Finset.univ.filter fun h => h ∈ highScoreCentres r μ).card ≤ N := by
  classical
  let S := Finset.univ.filter fun h => h ∈ highScoreCentres r μ
  change S.card ≤ N
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    have hsub : S ⊆ Finset.univ.filter (fun h => dist x h < 4*r) := by
      intro y hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, highScoreCentres_dist hr μ hμ hmass
        (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2⟩
    exact (Finset.card_le_card hsub).trans (hball x)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS]
    simp


def terminalVector (r : ℝ) (μ : G → ℝ) : G → ℝ :=
  fun i => finalCutoff ((scoreMatrix r *ᵥ μ) i) /
    finalNormalizer (∑ g, finalCutoff ((scoreMatrix r *ᵥ μ) g))

def terminalNumeratorDerivative (r : ℝ) (μ h : G → ℝ) (i : G) : ℝ :=
  deriv finalCutoff ((scoreMatrix r *ᵥ μ) i) * (scoreMatrix r *ᵥ h) i

def terminalDerivative (r : ℝ) (μ h : G → ℝ) (i : G) : ℝ :=
  let a := fun g => finalCutoff ((scoreMatrix r *ᵥ μ) g)
  let b := terminalNumeratorDerivative r μ h
  let z := finalNormalizer (∑ g,a g)
  b i / z - a i * deriv finalNormalizer (∑ g,a g) * (∑ g,b g) / z^2

omit [DecidableEq G] in
theorem terminalVector_hasDerivAt (r : ℝ) (μ : ℝ → G → ℝ) {t : ℝ} {h : G → ℝ}
    (hμ : HasDerivAt μ h t) : HasDerivAt (fun s => terminalVector r (μ s)) (terminalDerivative r (μ t) h) t := by
  let M := (scoreMatrix (G:=G) r).mulVecLin.toContinuousLinearMap
  have hM := M.hasFDerivAt.comp_hasDerivAt t hμ
  have hcut (i : G) : HasDerivAt (fun s => finalCutoff ((scoreMatrix r *ᵥ μ s) i))
      (terminalNumeratorDerivative r (μ t) h i) t := by
    have hh := (finalCutoff_smooth.differentiable (by simp) ((M (μ t)) i)).hasDerivAt.comp t (hasDerivAt_pi.mp hM i)
    exact hh
  have hsum : HasDerivAt (fun s => ∑ g,finalCutoff ((scoreMatrix r *ᵥ μ s) g))
      (∑ g,terminalNumeratorDerivative r (μ t) h g) t :=
    HasDerivAt.fun_sum (fun g _ => hcut g)
  have hN := (finalNormalizer_smooth.differentiable (by simp) _).hasDerivAt.comp t hsum
  apply hasDerivAt_pi.mpr
  intro i
  have hd := (hcut i).div hN (finalNormalizer_pos _).ne'
  unfold terminalVector terminalDerivative
  convert hd using 1
  · ext s
    rfl
  · simp only [Function.comp_apply]
    field_simp [(finalNormalizer_pos _).ne']

omit [DecidableEq G] in
theorem terminalDerivative_zero (r : ℝ) (μ h : G → ℝ) (i : G)
    (hi : i ∉ highScoreCentres r μ) : terminalDerivative r μ h i = 0 := by
  have hs : (scoreMatrix r *ᵥ μ) i ≤ 58/100 := le_of_not_gt hi
  dsimp [terminalDerivative,terminalNumeratorDerivative]
  rw [finalCutoff_zero hs, finalCutoff_deriv_zero hs]
  simp

omit [DecidableEq G] in
theorem terminalDerivative_mass_bound {r : ℝ} (hr : 0 < r) (μ h : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hmass : ∑ g, μ g = 1) (N : ℕ)
    (hball : ∀ g : G, (Finset.univ.filter fun h : G => dist g h < 4*r).card ≤ N)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ t, |deriv finalCutoff t| ≤ C₁) (hN : ∀ t, |deriv finalNormalizer t| ≤ C₂) :
    scoreMass (terminalDerivative r μ h) ≤ 2*(1+C₂)*C₁*N*‖scoreMatrix r *ᵥ h‖ := by
  classical
  let a := fun g => finalCutoff ((scoreMatrix r *ᵥ μ) g)
  let b := terminalNumeratorDerivative r μ h
  let S := ∑ g,a g
  let z := finalNormalizer S
  let T := ∑ g,b g
  let B := ∑ g,|b g|
  have ha (g : G) : 0 ≤ a g := finalCutoff_nonneg _
  have hS : 0 ≤ S := sum_nonneg fun g _ => ha g
  have hz : 0 < z := finalNormalizer_pos S
  have hz2 : (1/2:ℝ) ≤ z := finalNormalizer_half_le S
  have hzS : S ≤ z := finalNormalizer_ge S
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hT : |T| ≤ B := abs_sum_le_sum_abs _ _
  have hb (g : G) : |b g| ≤ C₁*‖scoreMatrix r *ᵥ h‖ := by
    unfold b terminalNumeratorDerivative
    rw [abs_mul]
    exact mul_le_mul (hf _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (scoreMatrix r *ᵥ h) g) (abs_nonneg _) hC₁
  have hzB : B ≤ C₁*N*‖scoreMatrix r *ᵥ h‖ := by
    let A := Finset.univ.filter fun g => g ∈ highScoreCentres r μ
    have hA : A.card ≤ N := highScoreCentres_card hr μ hμ hmass N hball
    have hzero (g : G) (hg : g ∉ A) : b g = 0 := by
      have hh : g ∉ highScoreCentres r μ := by simpa [A] using hg
      unfold b terminalNumeratorDerivative
      rw [finalCutoff_deriv_zero (le_of_not_gt hh),zero_mul]
    have he : B = ∑ g ∈ A, |b g| := by
      symm
      refine sum_subset (filter_subset _ _) fun g _ hg => ?_
      rw [hzero g hg,abs_zero]
    rw [he]
    calc ∑ g ∈ A, |b g| ≤ ∑ _g ∈ A,C₁*‖scoreMatrix r *ᵥ h‖ := sum_le_sum fun g _ => hb g
      _ = (A.card:ℝ)*(C₁*‖scoreMatrix r *ᵥ h‖) := by simp [nsmul_eq_mul]
      _ ≤ (N:ℝ)*(C₁*‖scoreMatrix r *ᵥ h‖) := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
      _ = _ := by ring
  have h1 : scoreMass (terminalDerivative r μ h) ≤ B/z + S* |deriv finalNormalizer S| * |T|/z^2 := by
    unfold scoreMass
    change ∑ i, |b i / z - a i * deriv finalNormalizer S * T / z^2| ≤ _
    have hh (i : G) : |b i / z - a i * deriv finalNormalizer S * T / z^2| ≤
        |b i / z| + |a i * deriv finalNormalizer S * T / z^2| := by
      simpa using abs_sub_le (b i / z) 0 (a i * deriv finalNormalizer S * T / z^2)
    refine (sum_le_sum fun i _ => hh i).trans_eq ?_
    simp_rw [abs_div,abs_of_pos hz,abs_of_nonneg (sq_nonneg z),abs_mul,abs_of_nonneg (ha _),sum_add_distrib,
      ← sum_div,← sum_mul]
    rfl
  have hzInv : z⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hz]; linarith
  have h2 : B/z ≤ 2*B := by rw [div_eq_mul_inv,mul_comm 2 B]; exact mul_le_mul_of_nonneg_left hzInv hB
  have h3 : S* |deriv finalNormalizer S| * |T|/z^2 ≤ 2*C₂*B := by
    have hSz : S/z ≤ 1 := (div_le_one hz).2 hzS
    have hh : S* |deriv finalNormalizer S| * |T|/z^2 = (S/z)* |deriv finalNormalizer S| * |T| *z⁻¹ := by field_simp
    rw [hh]
    calc S/z* |deriv finalNormalizer S| * |T| *z⁻¹ ≤ 1*C₂*B*2 := by
          exact mul_le_mul (mul_le_mul (mul_le_mul hSz (hN _) (abs_nonneg _) zero_le_one) hT (abs_nonneg _) (by positivity)) hzInv (by positivity) (by positivity)
      _ = _ := by ring
  refine h1.trans ((add_le_add h2 h3).trans ?_)
  calc 2*B + 2*C₂*B = 2*(1+C₂)*B := by ring
    _ ≤ 2*(1+C₂)*(C₁*N*‖scoreMatrix r *ᵥ h‖) := mul_le_mul_of_nonneg_left hzB (by positivity)
    _ = _ := by ring


def terminalWeight (r : ℝ) (μ : G → ℝ) (g : G) : ℝ :=
  if (58/100:ℝ) < (scoreMatrix r *ᵥ μ) g then 1 else 0

def terminalChartColumn {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r : ℝ) (i : Fin d) (t : ℝ) : G → ℝ :=
  deriv (fun z => terminalVector r (smoothedProbability F b (Function.update v i z) t)) (v i)

theorem terminalChartColumn_eq {d : ℕ} (F : ℝ → ℝ) (hF : Differentiable ℝ F)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (r : ℝ) (i : Fin d) (t : ℝ) :
    terminalChartColumn F b v r i t = terminalDerivative r (smoothedProbability F b v t)
      (scoreJumpVector (b i.castSucc) (b i.succ) (deriv F (t-v i))) := by
  have hμ : HasDerivAt (fun z => smoothedProbability F b (Function.update v i z) t)
    (scoreJumpVector (b i.castSucc) (b i.succ) (deriv F (t-v i))) (v i) :=
      hasDerivAt_pi.mpr fun g => smoothedProbability_jump F (deriv F) b v t g i (hF _).hasDerivAt
  simpa [terminalChartColumn] using (terminalVector_hasDerivAt r _ hμ).deriv

omit [DecidableEq G] in
theorem terminalDerivative_weightedSquare (r : ℝ) (μ h : G → ℝ) :
    scoreWeightedSquare (terminalWeight r μ) (terminalDerivative r μ h) ≤ scoreMass (terminalDerivative r μ h)^2 := by
  unfold scoreWeightedSquare scoreMass
  have heq (g : G) : terminalDerivative r μ h g ^2 / terminalWeight r μ g = terminalDerivative r μ h g ^2 := by
    unfold terminalWeight
    split_ifs with hg
    · simp
    · rw [terminalDerivative_zero r μ h g (by exact hg)]; norm_num
  simp_rw [heq]
  calc ∑ g, terminalDerivative r μ h g ^2 = ∑ g, |terminalDerivative r μ h g|^2 :=
      Finset.sum_congr rfl fun g _ => (sq_abs _).symm
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)

theorem terminalColumnEnergy (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G], ∀ {r : ℝ}, 1 ≤ r →
    (∀ g : G, (Finset.univ.filter fun h => dist g h < 4*r).card ≤ N) →
    ∀ (δ : ℕ → ℝ), (∀ j, 0 < δ j) → (∀ j, 2*δ j ≤ δ (j+1)) →
    ∀ j : ℕ, (1/64:ℝ) ≤ δ j → ∀ {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ),
    Monotone v → ∀ i : Fin d,
    let F := Cdf.cdf δ j
    (∫ t, scoreWeightedSquare (terminalWeight r (smoothedProbability F b v t))
      (terminalChartColumn F b v r i t)) ≤ C*(1+dist (b i.castSucc) (b i.succ))^2 := by
  obtain ⟨C₁,hC₁,hf⟩ := finalCutoff_deriv_bounded
  obtain ⟨C₂,hC₂,hN⟩ := finalNormalizer_deriv_bounded
  let A := 2*(1+C₂)*C₁*N
  let C := A^2 * 256*(Cdf.Cmu 1)^2
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro G _ _ _ r hr hball δ h0 h2 j hj d b v hv i
  let F := Cdf.cdf δ j
  let μ := smoothedProbability F b v
  let φ := fun t => deriv F (t-v i)
  let x := b i.castSucc
  let y := b i.succ
  have hF := Cdf.cdf_dist' h0 j
  have hμ0 (t : ℝ) (g : G) : 0 ≤ μ t g := smoothedProbability_nonneg F hF.mono hF.nonneg hF.le_one b v hv t g
  have hm (t : ℝ) : ∑ g, μ t g = 1 := smoothedProbability_mass F b v t
  have hr' := zero_lt_one.trans_le hr
  let f (t : ℝ) := scoreWeightedSquare (terminalWeight r (μ t)) (terminalChartColumn F b v r i t)
  have hnon (t : ℝ) : 0 ≤ f t := scoreWeightedSquare_nonneg (fun g => by unfold terminalWeight; split_ifs <;> norm_num) _
  have hb (t : ℝ) : f t ≤ A^2 * (dist x y/r)^2 * (φ t)^2 := by
    unfold f
    rw [terminalChartColumn_eq F ((Cdf.cdf_smooth h0 j).differentiable (by simp))]
    refine (terminalDerivative_weightedSquare r _ _).trans ?_
    have h := terminalDerivative_mass_bound hr' (μ t) (scoreJumpVector x y (φ t)) (hμ0 t) (hm t) N hball hC₁ hC₂ hf hN
    have h' := h.trans (mul_le_mul_of_nonneg_left (scoreJumpVector_bound hr' x y (φ t)) hA)
    have hh := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _) : 0 ≤ scoreMass (terminalDerivative r _ _)) h' 2
    simp only [mul_pow,sq_abs] at hh
    exact hh.trans_eq (by dsimp [A]; ring)
  have hi := cdf_shift_square_integrable h0 h2 j (v i)
  have hi' := cdf_shift_square_bound h0 h2 j (v i)
  calc ∫ t, f t ≤ ∫ t, A^2*(dist x y/r)^2*(φ t)^2 :=
      integral_mono_of_nonneg (Eventually.of_forall hnon) (hi.const_mul _) (Eventually.of_forall hb)
    _ = A^2*(dist x y/r)^2 * ∫ t, (φ t)^2 := integral_const_mul _ _
    _ ≤ A^2*(dist x y/r)^2*(4*(Cdf.Cmu 1)^2/δ j) := mul_le_mul_of_nonneg_left hi' (by positivity)
    _ ≤ C*(1+dist x y)^2 := by
      have hd : dist x y/r ≤ 1+dist x y := (div_le_self dist_nonneg hr).trans (by linarith)
      have hj' : 1/δ j ≤ 64 := by rw [div_le_iff₀ (h0 j)]; linarith
      have hC' : 4*(Cdf.Cmu 1)^2/δ j ≤ 256*(Cdf.Cmu 1)^2 := by
        calc _ = 4*(Cdf.Cmu 1)^2*(1/δ j) := by ring
          _ ≤ 4*(Cdf.Cmu 1)^2*64 := mul_le_mul_of_nonneg_left hj' (by positivity)
          _ = _ := by ring
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg dist_nonneg hr'.le) hd 2) (sq_nonneg A))
        hC' (by positivity) (by positivity)
      exact h.trans_eq (by dsimp [C];ring)


omit [DecidableEq G] in
theorem terminalVector_smooth (r : ℝ) : ContDiff ℝ ∞ (terminalVector (G := G) r) := by
  let M := (scoreMatrix (G:=G) r).mulVecLin.toContinuousLinearMap
  have hm : ContDiff ℝ ∞ (M : (G → ℝ) → (G → ℝ)) := M.contDiff
  have h (g : G) : ContDiff ℝ ∞ (fun μ : G → ℝ => finalCutoff ((M μ) g)) :=
    finalCutoff_smooth.comp (contDiff_pi.mp hm g)
  have hs : ContDiff ℝ ∞ (fun μ : G → ℝ => ∑ g, finalCutoff ((M μ) g)) := ContDiff.sum fun g _ => h g
  apply contDiff_pi.mpr
  intro g
  exact (h g).div (finalNormalizer_smooth.comp hs) (fun μ => (finalNormalizer_pos _).ne')

theorem terminalChartColumn_continuous {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (r : ℝ) (i : Fin d) :
    Continuous (terminalChartColumn F b v r i) := by
  let μ := smoothedProbability F b v
  let h := fun t => scoreJumpVector (b i.castSucc) (b i.succ) (deriv F (t-v i))
  have hμ := smoothedProbability_continuous F hF.continuous b v
  have hh : Continuous h := by
    apply continuous_pi
    intro g
    unfold h scoreJumpVector
    exact ((hF.continuous_deriv (by norm_num)).comp (continuous_id.sub continuous_const)).mul continuous_const
  have he : terminalChartColumn F b v r i = fun t => fderiv ℝ (terminalVector r) (μ t) (h t) := by
    funext t
    have hder : HasDerivAt (fun z => smoothedProbability F b (Function.update v i z) t) (h t) (v i) :=
      hasDerivAt_pi.mpr fun g => smoothedProbability_jump F (deriv F) b v t g i ((hF.differentiable (by norm_num)) _).hasDerivAt
    have h' := ((terminalVector_smooth r).differentiable (by simp) (μ t)).hasFDerivAt.comp_hasDerivAt_of_eq (v i) hder (by simp [μ])
    exact h'.deriv
  rw [he]
  exact (terminalVector_smooth r).continuous_fderiv_apply (by simp) |>.comp (hμ.prodMk hh)

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem terminalChartColumn_memLp {d : ℕ} (F : ℝ → ℝ) {a : ℝ} (hF : Cdf.Dist F a) (hFs : ContDiff ℝ 2 F)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (hv : Monotone v) {r : ℝ} (hr : 0 < r)
    (N : ℕ) (hball : ∀ g : G, (Finset.univ.filter fun h => dist g h < 4*r).card ≤ N)
    (i : Fin d) (hφ : Integrable (fun t => (deriv F (t-v i))^2)) :
    MemLp (cutNormalizedColumn (fun t => terminalWeight r (smoothedProbability F b v t))
      (terminalChartColumn F b v r i)) 2 cutKernelMeasure := by
  obtain ⟨C₁,hC₁,hf⟩ := finalCutoff_deriv_bounded
  obtain ⟨C₂,hC₂,hN⟩ := finalNormalizer_deriv_bounded
  let C := 2*(1+C₂)*C₁*N
  let μ := smoothedProbability F b v
  let w := fun t => terminalWeight r (μ t)
  let X := terminalChartColumn F b v r i
  let x := b i.castSucc
  let y := b i.succ
  let φ := fun t => deriv F (t-v i)
  let A := fun t => C^2*(dist x y/r)^2*(φ t)^2
  have hμ := smoothedProbability_continuous F hFs.continuous b v
  have hw0 (t : ℝ) (g : G) : 0 ≤ w t g := by unfold w terminalWeight; split_ifs <;> norm_num
  have hw (g : G) : Measurable (fun t => w t g) := by
    have h := (scoreMatrix r).mulVecLin.toContinuousLinearMap.continuous.comp hμ
    have hg := (continuous_apply g).comp h
    unfold w terminalWeight
    exact measurable_const.piecewise (measurableSet_lt measurable_const hg.measurable) measurable_const
  have hX (g : G) : Measurable (fun t => X t g) :=
    ((continuous_apply g).comp (terminalChartColumn_continuous F hFs b v r i)).measurable
  have hμ0 (t : ℝ) (g : G) : 0 ≤ μ t g := smoothedProbability_nonneg F hF.mono hF.nonneg hF.le_one b v hv t g
  have hm (t : ℝ) : ∑ g, μ t g = 1 := smoothedProbability_mass F b v t
  have hbound (t : ℝ) : scoreWeightedSquare (w t) (X t) ≤ A t := by
    have hXeq : X t = terminalDerivative r (μ t) (scoreJumpVector x y (φ t)) :=
      terminalChartColumn_eq F (hFs.differentiable (by norm_num)) b v r i t
    rw [hXeq]
    refine (terminalDerivative_weightedSquare r _ _).trans ?_
    have h := terminalDerivative_mass_bound hr (μ t) (scoreJumpVector x y (φ t)) (hμ0 t) (hm t) N hball hC₁ hC₂ hf hN
    have h' := h.trans (mul_le_mul_of_nonneg_left (scoreJumpVector_bound hr x y (φ t)) (by positivity))
    have hh := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _) : 0 ≤ scoreMass (terminalDerivative r _ _)) h' 2
    simp only [mul_pow,sq_abs] at hh
    exact hh.trans_eq (by dsimp [A,C]; ring)
  exact cutNormalizedColumn_memLp w X hw0 hw hX A (hφ.const_mul _) (fun _ => by dsimp [A]; positivity) hbound

end
end Novikov
