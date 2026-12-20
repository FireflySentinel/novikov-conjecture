module

public import Novikov.Curvature.Density
public import Novikov.Curvature.ScoreDifferential
public import Novikov.Curvature.WeightedKernelMeasure

@[expose] public section

open scoped BigOperators Matrix ContDiff
open MeasureTheory

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

def chartScoreField {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam) (t : ℝ) : G → ℝ :=
  (scorePair r η lam hη hlam (smoothedProbability F b v t)).1

theorem chartScoreField_jump {d : ℕ} (F φ : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam) (t : ℝ) (i : Fin d)
    (hF : HasDerivAt F (φ (t-v i)) (t-v i)) :
    HasDerivAt (fun z => chartScoreField F b (Function.update v i z) r η lam hη hlam t)
      (scorePairDerivative r η lam hη hlam (smoothedProbability F b v t)
        (scoreJumpVector (b i.castSucc) (b i.succ) (φ (t-v i)))).1 (v i) := by
  have hμ : HasDerivAt (fun z => smoothedProbability F b (Function.update v i z) t)
      (scoreJumpVector (b i.castSucc) (b i.succ) (φ (t-v i))) (v i) := by
    apply hasDerivAt_pi.mpr
    intro g
    exact smoothedProbability_jump F φ b v t g i hF
  have hS : ContDiff ℝ ∞ (scorePair r η lam hη hlam : (G → ℝ) → ((G → ℝ) × (G → ℝ))) :=
    scoreSolutionMap_smooth (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη hlam
  have hS' := ((hS.differentiable (by simp)) (smoothedProbability F b v t)).hasFDerivAt
  have hh := hS'.comp_hasDerivAt_of_eq (v i) hμ (by simp)
  exact hh.fst

def chartScoreColumn {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam) (i : Fin d) (t : ℝ) : G → ℝ :=
  deriv (fun z => chartScoreField F b (Function.update v i z) r η lam hη hlam t) (v i)

theorem chartScoreColumn_eq {d : ℕ} (F : ℝ → ℝ) (hF : Differentiable ℝ F) (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam) (i : Fin d) (t : ℝ) :
    chartScoreColumn F b v r η lam hη hlam i t =
      (scorePairDerivative r η lam hη hlam (smoothedProbability F b v t)
        (scoreJumpVector (b i.castSucc) (b i.succ) (deriv F (t-v i)))).1 :=
  (chartScoreField_jump F (deriv F) b v r η lam hη hlam t i (hF _).hasDerivAt).deriv


theorem chartScoreColumn_zero_weight {d : ℕ} (F : ℝ → ℝ) (hF : Differentiable ℝ F)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (r η lam : ℝ) (hη : 0 < η) (hlam : 0 < lam)
    (i : Fin d) (t : ℝ) (g : G)
    (hzero : scoreWeights r η lam hη hlam.le (smoothedProbability F b v t) g = 0) :
    chartScoreColumn F b v r η lam hη hlam.le i t g = 0 := by
  rw [chartScoreColumn_eq F hF b v r η lam hη hlam.le i t]
  let M : Matrix G G ℝ := scoreMatrix r
  let μ := smoothedProbability F b v t
  let h := scoreJumpVector (b i.castSucc) (b i.succ) (deriv F (t-v i))
  have hlin := scorePairMap_linearized (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r)
    hη hlam.le μ h
  have hz : deriv (scoreFunction η lam) ((M *ᵥ (scorePair r η lam hη hlam.le μ).2) g) = 0 := by
    unfold scoreWeights at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right hlam.ne'
  change (scorePairDerivative r η lam hη hlam.le μ h).1 g = 0
  have hlin' : (scorePairDerivative r η lam hη hlam.le μ h).1 g =
      deriv (scoreFunction η lam) ((M *ᵥ (scorePair r η lam hη hlam.le μ).2) g) *
        (M *ᵥ (scorePairDerivative r η lam hη hlam.le μ h).2) g := hlin.1 g
  rw [hlin', hz, zero_mul]

omit [Fintype G] [PseudoMetricSpace G] in
theorem smoothedProbability_continuous {d : ℕ} (F : ℝ → ℝ) (hF : Continuous F)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) : Continuous (fun t => smoothedProbability F b v t) := by
  apply continuous_pi
  intro g
  unfold smoothedProbability
  refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
  exact continuous_const.mul (hF.comp (continuous_id.sub continuous_const))

theorem chartScoreColumn_continuous {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam)
    (i : Fin d) : Continuous (chartScoreColumn F b v r η lam hη hlam i) := by
  simp_rw [show chartScoreColumn F b v r η lam hη hlam i = fun t =>
      (scorePairDerivative r η lam hη hlam (smoothedProbability F b v t)
        (scoreJumpVector (b i.castSucc) (b i.succ) (deriv F (t-v i)))).1 from
    funext (chartScoreColumn_eq F (hF.differentiable (by norm_num)) b v r η lam hη hlam i)]
  have hS : ContDiff ℝ ∞ (scorePair r η lam hη hlam : (G → ℝ) → ((G → ℝ) × (G → ℝ))) :=
    scoreSolutionMap_smooth (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη hlam
  have hμ := smoothedProbability_continuous F hF.continuous b v
  have hφ : Continuous (fun t => scoreJumpVector (b i.castSucc) (b i.succ) (deriv F (t-v i))) := by
    apply continuous_pi
    intro g
    unfold scoreJumpVector
    exact ((hF.continuous_deriv (by norm_num)).comp (continuous_id.sub continuous_const)).mul continuous_const
  unfold scorePairDerivative
  exact ((hS.continuous_fderiv_apply (by simp)).comp (hμ.prodMk hφ)).fst

omit [DecidableEq G] in
theorem scoreWeights_continuous (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam)
    (μ : ℝ → G → ℝ) (hμ : Continuous μ) (g : G) :
    Continuous (fun t => scoreWeights r η lam hη hlam (μ t) g) := by
  have hS : ContDiff ℝ ∞ (scorePair r η lam hη hlam : (G → ℝ) → ((G → ℝ) × (G → ℝ))) :=
    scoreSolutionMap_smooth (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη hlam
  unfold scoreWeights
  have h := (scoreMatrix r).mulVecLin.toContinuousLinearMap.continuous.comp (hS.continuous.comp hμ).snd
  have hg := (continuous_apply g).comp h
  exact ((scoreFunction_smooth η lam).continuous_deriv (by simp)).comp hg |>.div_const lam

omit [Fintype G] [DecidableEq G] [PseudoMetricSpace G] in
theorem cdf_shift_square_integrable {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ) (a : ℝ) :
    Integrable (fun t => (deriv (Cdf.cdf δ j) (t-a))^2) :=
  (Cdf.cdf_deriv_square_integrable h0 h2 j).comp_sub_right a

omit [Fintype G] [DecidableEq G] [PseudoMetricSpace G] in
theorem cdf_shift_square_bound {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ) (a : ℝ) :
    ∫ t, (deriv (Cdf.cdf δ j) (t-a))^2 ≤ 4 * (Cdf.Cmu 1)^2 / δ j := by
  rw [MeasureTheory.integral_sub_right_eq_self (fun t => (deriv (Cdf.cdf δ j) t)^2) a]
  exact Cdf.cdf_deriv_square_bound h0 h2 j


theorem chartScoreColumnEstimate_fixed (c : ℝ) : let CG := scoreCG c; 0 < CG ∧
    ∀ (ηstar : ℝ), 0 < ηstar → ηstar ≤ 1/1000 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
      ∀ {r : ℝ}, 1 ≤ r → (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
      ∀ (δ : ℕ → ℝ), (∀ j, 0 < δ j) → (∀ j, 2*δ j ≤ δ (j+1)) → ∀ j : ℕ,
      ∃ hη : 0 < ηstar/(2+(j:ℝ))^2, ∃ hlam : 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2),
      ∀ {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ), Monotone v → ∀ i : Fin d,
        let η := ηstar/(2+(j:ℝ))^2
        let lam := scoreLambda CG r η
        let F := Cdf.cdf δ j
        (∀ t, (∑ g, scoreWeights r η lam hη hlam.le (smoothedProbability F b v t) g ≤ 5) ∧
          scoreWeightTraceOther r η lam hη hlam.le (smoothedProbability F b v t) ≤ 5*lam) ∧
        (∫ t, scoreWeightedSquare (scoreWeights r η lam hη hlam.le (smoothedProbability F b v t))
          (chartScoreColumn F b v r η lam hη hlam.le i t)) ≤
          C * ((2+(j:ℝ))^8) * (1+dist (b i.castSucc) (b i.succ))^2 / δ j := by
  let CG := scoreCG c
  obtain ⟨hCG,hEnergy⟩ := scoreCurvatureColumnEnergy_fixed c
  refine ⟨hCG,?_⟩
  intro ηstar hηstar hηstarmax
  let B := CG * (1/ηstar + 1/ηstar^2)
  let C := 20 * (Cdf.Cmu 1)^2 * B^2
  refine ⟨C,by positivity,?_⟩
  intro G _ _ _ r hr hrow δ h0 h2 j
  let q := 2+(j:ℝ)
  let η := ηstar/q^2
  have hη : 0 < η := by dsimp [η,q]; positivity
  have hq : 1 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq2 : 1 ≤ q^2 := one_le_pow₀ hq
  have hηmax : η ≤ 1/1000 := (div_le_self hηstar.le hq2).trans hηstarmax
  obtain ⟨hlam,hbound⟩ := hEnergy G hr hη hηmax hrow
  refine ⟨hη, hlam, ?_⟩
  intro d b v hv i
  let lam := scoreLambda CG r η
  let F := Cdf.cdf δ j
  let μ := smoothedProbability F b v
  let φ := fun t => deriv F (t-v i)
  let x := b i.castSucc
  let y := b i.succ
  have hF := Cdf.cdf_dist' h0 j
  have hμ0 (t : ℝ) (g : G) : 0 ≤ μ t g :=
    smoothedProbability_nonneg F hF.mono hF.nonneg hF.le_one b v hv t g
  have hm (t : ℝ) : ∑ g, μ t g = 1 := smoothedProbability_mass F b v t
  have hh := hbound μ x y φ hμ0 hm (cdf_shift_square_integrable h0 h2 j (v i))
  refine ⟨hh.1,?_⟩
  have hcol (t : ℝ) : chartScoreColumn F b v r η lam hη hlam.le i t =
      (scorePairDerivative r η lam hη hlam.le (μ t) (scoreJumpVector x y (φ t))).1 :=
    chartScoreColumn_eq F ((Cdf.cdf_smooth h0 j).differentiable (by simp)) b v r η lam hη hlam.le i t
  change (∫ t, scoreWeightedSquare (scoreWeights r η lam hη hlam.le (μ t))
    (chartScoreColumn F b v r η lam hη hlam.le i t)) ≤ C*q^8*(1+dist x y)^2 / δ j
  simp_rw [hcol]
  refine hh.2.trans ?_
  have hn : 0 ≤ lam/r := by positivity
  have hratio : lam/r ≤ B*q^4 := by simpa only [q,η,lam,B,Nat.cast_add,Nat.cast_one,show (1:ℝ)+((j:ℝ)+1)=2+(j:ℝ) by ring] using scoreLambda_dyadic_eta_bound hCG.le hr hηstar (j+1)
  have hd := cdf_shift_square_bound h0 h2 j (v i)
  calc 5*lam^2*(dist x y/r)^2 * ∫ t, (φ t)^2 ≤
      5*lam^2*(dist x y/r)^2 * (4*(Cdf.Cmu 1)^2/δ j) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 20*(Cdf.Cmu 1)^2 * (lam/r)^2 * (dist x y)^2 / δ j := by ring
    _ ≤ 20*(Cdf.Cmu 1)^2 * (B * q^4)^2 * (1+dist x y)^2 / δ j := by
      have hdist : (dist x y)^2 ≤ (1+dist x y)^2 :=
        pow_le_pow_left₀ dist_nonneg (by linarith) 2
      refine div_le_div_of_nonneg_right ?_ (h0 j).le
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hratio 2) (by positivity)) hdist
        (by positivity) (by positivity)
    _ = _ := by dsimp [C]; ring

theorem chartScoreColumnEstimate (c : ℝ) : ∃ CG : ℝ, 0 < CG ∧
    ∀ (ηstar : ℝ), 0 < ηstar → ηstar ≤ 1/1000 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
      ∀ {r : ℝ}, 1 ≤ r → (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
      ∀ (δ : ℕ → ℝ), (∀ j, 0 < δ j) → (∀ j, 2*δ j ≤ δ (j+1)) → ∀ j : ℕ,
      ∃ hη : 0 < ηstar/(2+(j:ℝ))^2, ∃ hlam : 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2),
      ∀ {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ), Monotone v → ∀ i : Fin d,
        let η := ηstar/(2+(j:ℝ))^2
        let lam := scoreLambda CG r η
        let F := Cdf.cdf δ j
        (∀ t, (∑ g, scoreWeights r η lam hη hlam.le (smoothedProbability F b v t) g ≤ 5) ∧
          scoreWeightTraceOther r η lam hη hlam.le (smoothedProbability F b v t) ≤ 5*lam) ∧
        (∫ t, scoreWeightedSquare (scoreWeights r η lam hη hlam.le (smoothedProbability F b v t))
          (chartScoreColumn F b v r η lam hη hlam.le i t)) ≤
          C * ((2+(j:ℝ))^8) * (1+dist (b i.castSucc) (b i.succ))^2 / δ j := by
  exact ⟨scoreCG c,chartScoreColumnEstimate_fixed c⟩


variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem chartScoreColumn_memLp {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (b : Fin (d+1) → G)
    (v : Fin d → ℝ) {r η lam : ℝ} (hr : 0 < r) (hη : 0 < η) (hlam : 0 < lam) (i : Fin d)
    (hφ : Integrable (fun t => (deriv F (t-v i))^2)) (C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ t, scoreWeightTraceOther r η lam hη hlam.le (smoothedProbability F b v t) ≤ C*lam) :
    MemLp (cutNormalizedColumn (fun t => scoreWeights r η lam hη hlam.le (smoothedProbability F b v t))
      (chartScoreColumn F b v r η lam hη hlam.le i)) 2 cutKernelMeasure := by
  let μ := smoothedProbability F b v
  let w := fun t => scoreWeights r η lam hη hlam.le (μ t)
  let X := chartScoreColumn F b v r η lam hη hlam.le i
  let A := fun t => C*lam^2*(dist (b i.castSucc) (b i.succ)/r)^2*(deriv F (t-v i))^2
  have hw0 (t : ℝ) (g : G) : 0 ≤ w t g := div_nonneg (scoreFunction_monotone hη hlam.le).deriv_nonneg hlam.le
  have hw (g : G) : Measurable (fun t => w t g) :=
    (scoreWeights_continuous r η lam hη hlam.le μ (smoothedProbability_continuous F hF.continuous b v) g).measurable
  have hX (g : G) : Measurable (fun t => X t g) :=
    ((continuous_apply g).comp (chartScoreColumn_continuous F hF b v r η lam hη hlam.le i)).measurable
  have hbound (t : ℝ) : scoreWeightedSquare (w t) (X t) ≤ A t := by
    have hnon := scoreWeightedSquare_nonneg (hw0 t) (X t)
    rw [show X t = _ from chartScoreColumn_eq F (hF.differentiable (by norm_num)) b v r η lam hη hlam.le i t] at hnon ⊢
    have h := scorePairJumpWeightedBound hr hη hlam (μ t) (b i.castSucc) (b i.succ) (deriv F (t-v i)) C hC (htrace t)
    have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt hnon] at h'
    simpa only [A,w,mul_pow,Real.sq_sqrt hC,sq_abs,mul_assoc,mul_comm,mul_left_comm] using h'
  exact cutNormalizedColumn_memLp w X hw0 hw hX A (hφ.const_mul _) (fun _ => by dsimp [A]; positivity) hbound

end
end Novikov
