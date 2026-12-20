module

public import Novikov.Curvature.TimeKernel
public import Novikov.ScoresTransport

@[expose] public section

open scoped BigOperators Matrix
open Matrix Finset

namespace Novikov

noncomputable section

theorem scoreKernel_lipschitz {G : Type*} [PseudoMetricSpace G] {r : ℝ} (hr : 0 < r)
    (x y z : G) : |scoreKernel r z x - scoreKernel r z y| ≤ dist x y / r := by
  unfold scoreKernel
  have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 (2-dist z x/r)) 1 (max 0 (2-dist z y/r))
  have h1' := h1.trans (max_le (by simp) le_rfl)
  have h2 := abs_max_sub_max_le_max (0 : ℝ) (2-dist z x/r) 0 (2-dist z y/r)
  have h2' := h2.trans (max_le (by simp) le_rfl)
  refine h1'.trans (h2'.trans ?_)
  rw [show 2-dist z x/r-(2-dist z y/r) = (dist z y-dist z x)/r by ring,
    abs_div, abs_of_pos hr, dist_comm z y, dist_comm z x]
  exact div_le_div_of_nonneg_right ((abs_dist_sub_le y x z).trans_eq (dist_comm y x)) hr.le

def scoreJumpVector {G : Type*} [DecidableEq G] (x y : G) (a : ℝ) : G → ℝ :=
  fun g => a * (labelDelta x g - labelDelta y g)

theorem scoreJumpVector_bound {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {r : ℝ} (hr : 0 < r) (x y : G) (a : ℝ) :
    ‖(Matrix.of (scoreKernel r) : Matrix G G ℝ) *ᵥ scoreJumpVector x y a‖ ≤
      |a| * (dist x y / r) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |a| * (dist x y/r))).mpr
  intro z
  have h : ((Matrix.of (scoreKernel r) : Matrix G G ℝ) *ᵥ scoreJumpVector x y a) z =
      a * (scoreKernel r z x - scoreKernel r z y) := by
    unfold Matrix.mulVec dotProduct scoreJumpVector labelDelta
    simp only [Matrix.of_apply]
    have hsum : ∑ g, scoreKernel r z g * (a * ((if x=g then (1:ℝ) else 0) - if y=g then 1 else 0)) =
      a * (∑ g, scoreKernel r z g * ((if x=g then (1:ℝ) else 0) - if y=g then 1 else 0)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    congr 1
    simp [mul_sub, Finset.sum_sub_distrib, mul_ite]
  rw [h, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (scoreKernel_lipschitz hr x y z) (abs_nonneg _)


variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

def scoreMatrix (r : ℝ) : Matrix G G ℝ := Matrix.of (scoreKernel r)

omit [Fintype G] [DecidableEq G] in
theorem scoreMatrix_symm (r : ℝ) : (scoreMatrix (G := G) r).IsSymm := by
  ext i j
  exact scoreKernel_symm r j i

omit [Fintype G] [DecidableEq G] in
theorem scoreMatrix_nonneg (r : ℝ) (i j : G) : 0 ≤ scoreMatrix r i j := scoreKernel_nonneg r i j

omit [Fintype G] [DecidableEq G] in
theorem scoreMatrix_le_one (r : ℝ) (i j : G) : scoreMatrix r i j ≤ 1 := scoreKernel_le_one r i j

def scorePair (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam) :
    (G → ℝ) → ((G → ℝ) × (G → ℝ)) :=
  scorePairMap (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη hlam

def scoreWeights (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam) (μ : G → ℝ) (i : G) : ℝ :=
  deriv (scoreFunction η lam) ((scoreMatrix r *ᵥ (scorePair r η lam hη hlam μ).2) i) / lam

def scoreWeightTraceOther (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam) (μ : G → ℝ) : ℝ :=
  ∑ i, deriv (scoreFOdd (scoreFunction η lam))
    ((scoreMatrix r *ᵥ (μ - (scorePair r η lam hη hlam μ).1)) i)

def scorePairDerivative (r η lam : ℝ) (hη : 0 < η) (hlam : 0 ≤ lam)
    (μ h : G → ℝ) := fderiv ℝ (scorePair r η lam hη hlam) μ h

theorem scorePairJumpWeightedBound {r η lam : ℝ} (hr : 0 < r) (hη : 0 < η) (hlam : 0 < lam)
    (μ : G → ℝ) (x y : G) (a : ℝ) (C : ℝ) (hC : 0 ≤ C)
    (htrace : scoreWeightTraceOther r η lam hη hlam.le μ ≤ C * lam) :
    Real.sqrt (scoreWeightedSquare (scoreWeights r η lam hη hlam.le μ)
      (scorePairDerivative r η lam hη hlam.le μ (scoreJumpVector x y a)).1) ≤
      Real.sqrt C * lam * (|a| * (dist x y / r)) := by
  let M : Matrix G G ℝ := scoreMatrix r
  let S := scorePair r η lam hη hlam.le μ
  let h := scoreJumpVector x y a
  let u := scorePairDerivative r η lam hη hlam.le μ h
  let D (i : G) := deriv (scoreFunction η lam) ((M *ᵥ S.2) i)
  let E (i : G) := deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-S.1)) i)
  have hD (i : G) : 0 ≤ D i := (scoreFunction_monotone hη hlam.le).deriv_nonneg
  have hE (i : G) : 0 ≤ E i := (scoreFOdd_monotone (scoreFunction_monotone hη hlam.le)).deriv_nonneg
  have hlin : (∀ i, u.1 i = D i*(M *ᵥ u.2) i) ∧ (∀ i, u.2 i = E i*(M *ᵥ (h-u.1)) i) :=
    scorePairMap_linearized (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη hlam.le μ h
  have hs : Real.sqrt (scoreWeightedSquare (fun i => D i/lam) u.1) ≤
      Real.sqrt C * lam * ‖M *ᵥ h‖ :=
    scoreLinearized_weighted_bound (scoreMatrix_symm r) hD hE hlin.1 hlin.2 hlam hC htrace
  exact hs.trans (mul_le_mul_of_nonneg_left (scoreJumpVector_bound hr x y a) (by positivity))



open MeasureTheory Filter

theorem scoreJumpWeightedIntegralBound {r η lam : ℝ} (hr : 0 < r) (hη : 0 < η) (hlam : 0 < lam)
    (μ : ℝ → G → ℝ) (x y : G) (φ : ℝ → ℝ) (hφ : Integrable (fun t => (φ t)^2))
    (C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ t, scoreWeightTraceOther r η lam hη hlam.le (μ t) ≤ C * lam) :
    (∫ t, scoreWeightedSquare (scoreWeights r η lam hη hlam.le (μ t))
      (scorePairDerivative r η lam hη hlam.le (μ t) (scoreJumpVector x y (φ t))).1) ≤
      C * lam^2 * (dist x y / r)^2 * ∫ t, (φ t)^2 := by
  let f := fun t => scoreWeightedSquare (scoreWeights r η lam hη hlam.le (μ t))
      (scorePairDerivative r η lam hη hlam.le (μ t) (scoreJumpVector x y (φ t))).1
  let c := C * lam^2 * (dist x y / r)^2
  have hf (t : ℝ) : 0 ≤ f t := by
    apply scoreWeightedSquare_nonneg
    intro i
    exact div_nonneg ((scoreFunction_monotone hη hlam.le).deriv_nonneg) hlam.le
  have hb (t : ℝ) : f t ≤ c * (φ t)^2 := by
    have h := scorePairJumpWeightedBound hr hη hlam (μ t) x y (φ t) C hC (htrace t)
    have h' := (pow_le_pow_left₀ (Real.sqrt_nonneg (f t)) h 2)
    rw [Real.sq_sqrt (hf t)] at h'
    simpa only [c, mul_pow, Real.sq_sqrt hC, sq_abs, mul_assoc, mul_left_comm, mul_comm] using h'
  change (∫ t, f t) ≤ c * ∫ t, (φ t)^2
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall hf) (hφ.const_mul c) (Eventually.of_forall hb)


theorem scoreCurvatureColumnEnergy_fixed (c : ℝ) : let CG := scoreCG c; 0 < CG ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
      ∀ {r η : ℝ}, 1 ≤ r → (hη : 0 < η) → η ≤ 1/1000 →
      (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
      ∃ hlam : 0 < scoreLambda CG r η,
      ∀ (μ : ℝ → G → ℝ) (x y : G) (φ : ℝ → ℝ),
        (∀ t i, 0 ≤ μ t i) → (∀ t, ∑ i, μ t i = 1) →
        Integrable (fun t => (φ t)^2) →
        let lam := scoreLambda CG r η
        (∀ t, (∑ i, scoreWeights r η lam hη hlam.le (μ t) i ≤ 5) ∧
          scoreWeightTraceOther r η lam hη hlam.le (μ t) ≤ 5*lam) ∧
        (∫ t, scoreWeightedSquare (scoreWeights r η lam hη hlam.le (μ t))
          (scorePairDerivative r η lam hη hlam.le (μ t) (scoreJumpVector x y (φ t))).1) ≤
          5 * lam^2 * (dist x y / r)^2 * ∫ t, (φ t)^2 := by
  let CG := scoreCG c
  have hCG : 0<CG := by dsimp [CG]; linarith [scoreCG_ge_four c]
  have huniform := (scoreLambda_trace_fixed (c:=c))
  refine ⟨hCG,?_⟩
  intro G _ _ _ r η hr hη hηmax hrow
  let lam := scoreLambda CG r η
  have heta1 : η ≤ 1 := by linarith
  have hlog : 0 ≤ Real.log (1/η) := Real.log_nonneg ((le_div_iff₀ hη).2 (by simpa using heta1))
  have hlam : 0 < lam := by unfold lam scoreLambda; positivity
  refine ⟨hlam, fun μ x y φ hμ hm hφ => ?_⟩
  have ht (t : ℝ) : (∑ i, deriv (scoreFunction η lam)
      ((scoreMatrix r *ᵥ (scorePair r η lam hη hlam.le (μ t)).2) i)) +
      scoreWeightTraceOther r η lam hη hlam.le (μ t) ≤ 5*lam := by
    let a := scoreSolutionMap (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη hlam.le (μ t)
    exact (huniform G hr hη hηmax (scoreMatrix_symm r) (scoreMatrix_nonneg r) hrow (hμ t) (hm t) a).2
  have htrace0 (t : ℝ) : 0 ≤ scoreWeightTraceOther r η lam hη hlam.le (μ t) :=
    Finset.sum_nonneg (fun i _ => (scoreFOdd_monotone (scoreFunction_monotone hη hlam.le)).deriv_nonneg)
  have htrace1 (t : ℝ) : 0 ≤ ∑ i, deriv (scoreFunction η lam)
      ((scoreMatrix r *ᵥ (scorePair r η lam hη hlam.le (μ t)).2) i) :=
    Finset.sum_nonneg (fun i _ => (scoreFunction_monotone hη hlam.le).deriv_nonneg)
  constructor
  · intro t
    constructor
    · unfold scoreWeights
      rw [← Finset.sum_div, div_le_iff₀ hlam]
      linarith [ht t, htrace0 t]
    · linarith [ht t, htrace1 t]
  · refine scoreJumpWeightedIntegralBound (lt_of_lt_of_le zero_lt_one hr) hη hlam μ x y φ hφ 5 (by norm_num) ?_
    intro t
    linarith [ht t, htrace1 t]

theorem scoreCurvatureColumnEnergy (c : ℝ) : ∃ CG : ℝ, 0 < CG ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
      ∀ {r η : ℝ}, 1 ≤ r → (hη : 0 < η) → η ≤ 1/1000 →
      (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
      ∃ hlam : 0 < scoreLambda CG r η,
      ∀ (μ : ℝ → G → ℝ) (x y : G) (φ : ℝ → ℝ),
        (∀ t i, 0 ≤ μ t i) → (∀ t, ∑ i, μ t i = 1) →
        Integrable (fun t => (φ t)^2) →
        let lam := scoreLambda CG r η
        (∀ t, (∑ i, scoreWeights r η lam hη hlam.le (μ t) i ≤ 5) ∧
          scoreWeightTraceOther r η lam hη hlam.le (μ t) ≤ 5*lam) ∧
        (∫ t, scoreWeightedSquare (scoreWeights r η lam hη hlam.le (μ t))
          (scorePairDerivative r η lam hη hlam.le (μ t) (scoreJumpVector x y (φ t))).1) ≤
          5 * lam^2 * (dist x y / r)^2 * ∫ t, (φ t)^2 := by
  exact ⟨scoreCG c,scoreCurvatureColumnEnergy_fixed c⟩


theorem scoreLambda_ratio_bound {CG r η : ℝ} (hCG : 0 ≤ CG) (hr : 1 ≤ r) (hη : 0 < η) :
    scoreLambda CG r η / r ≤ CG * (1/η + 1/η^2) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hlog : Real.log (1/η) ≤ 1/η := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1/η)
    linarith
  have h : r + Real.log (1/η) ≤ r * (1+1/η) := by
    have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ 1/η by positivity)
    linarith
  unfold scoreLambda
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hCG) hη.le) hr0.le).trans_eq ?_
  field_simp

theorem scoreLambda_dyadic_eta_bound {CG r ηstar : ℝ} (hCG : 0 ≤ CG) (hr : 1 ≤ r)
    (hη : 0 < ηstar) (j : ℕ) :
    scoreLambda CG r (ηstar/(1+(j:ℝ))^2) / r ≤
      CG * (1/ηstar+1/ηstar^2) * (1+(j:ℝ))^4 := by
  let q := 1+(j:ℝ)
  have hq : 1 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h := scoreLambda_ratio_bound hCG hr (show 0 < ηstar/q^2 by positivity)
  refine h.trans ?_
  have he : 1/(ηstar/q^2) + 1/(ηstar/q^2)^2 = q^2/ηstar + q^4/ηstar^2 := by
    field_simp
  rw [he]
  calc CG * (q^2/ηstar + q^4/ηstar^2) ≤ CG * (q^4/ηstar + q^4/ηstar^2) := by
        apply mul_le_mul_of_nonneg_left _ hCG
        exact add_le_add_left (div_le_div_of_nonneg_right (pow_le_pow_right₀ hq (by decide : (2:ℕ) ≤ 4)) hη.le) _
    _ = _ := by dsimp [q]; ring


omit [DecidableEq G] in
theorem scorePairDerivative_mass_bound {r η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (μ h : G → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (htraceD : ∑ i, scoreWeights r η lam hη hlam.le μ i ≤ C)
    (htraceE : scoreWeightTraceOther r η lam hη hlam.le μ ≤ C * lam) :
    scoreMass (scorePairDerivative r η lam hη hlam.le μ h).1 ≤ C * lam * ‖scoreMatrix r *ᵥ h‖ := by
  let M : Matrix G G ℝ := scoreMatrix r
  let S := scorePair r η lam hη hlam.le μ
  let u := scorePairDerivative r η lam hη hlam.le μ h
  let D (i : G) := deriv (scoreFunction η lam) ((M *ᵥ S.2) i)
  let E (i : G) := deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-S.1)) i)
  have hD (i : G) : 0 ≤ D i := (scoreFunction_monotone hη hlam.le).deriv_nonneg
  have hE (i : G) : 0 ≤ E i := (scoreFOdd_monotone (scoreFunction_monotone hη hlam.le)).deriv_nonneg
  have hlin : (∀ i, u.1 i = D i*(M *ᵥ u.2) i) ∧ (∀ i, u.2 i = E i*(M *ᵥ (h-u.1)) i) :=
    scorePairMap_linearized (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη hlam.le μ h
  have hW : ∑ i, D i ≤ C*lam := by
    change ∑ i, D i/lam ≤ C at htraceD
    rwa [← Finset.sum_div, div_le_iff₀ hlam] at htraceD
  have htraceE' : ∑ i, E i ≤ C*lam := htraceE
  have h0 : scoreMass u.1 ^ 2 ≤ (∑ i,D i)*scoreWeightedSquare D u.1 :=
    scoreMass_sq_le hD (fun i hi => by rw [hlin.1 i,hi,zero_mul])
  have h1 : scoreWeightedSquare D u.1 ≤ (∑ i,E i)*‖M *ᵥ h‖^2 :=
    scoreLinearized_bound (scoreMatrix_symm r) hD hE hlin.1 hlin.2
  have hWS := scoreWeightedSquare_nonneg hD u.1
  have h2 := mul_le_mul hW (h1.trans (mul_le_mul_of_nonneg_right htraceE' (sq_nonneg _))) hWS (by positivity)
  have h3 : scoreMass u.1 ^ 2 ≤ (C*lam*‖M *ᵥ h‖)^2 := by
    refine h0.trans (h2.trans_eq ?_)
    ring
  rw [sq_le_sq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), abs_of_nonneg (by positivity)] at h3
  exact h3

omit [DecidableEq G] in
theorem scoreMatrix_mulVec_le_mass (r : ℝ) (h : G → ℝ) : ‖scoreMatrix r *ᵥ h‖ ≤ scoreMass h := by
  have hmass : 0 ≤ scoreMass h := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hmass).mpr
  intro g
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (scoreMatrix_nonneg _ _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (scoreMatrix_le_one _ _ _)

end
end Novikov
