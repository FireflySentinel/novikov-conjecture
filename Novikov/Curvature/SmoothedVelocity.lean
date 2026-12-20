module

public import Novikov.Curvature.Density
public import Novikov.Curvature.TimeKernel

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem smoothedProbability_measurable {d : ℕ} {F : ℝ → ℝ} (hF : Measurable F)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (g : G) : Measurable (fun t => smoothedProbability F b v t g) := by
  unfold smoothedProbability
  exact measurable_const.add (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hF.comp (measurable_id.sub measurable_const)))

theorem smoothedProbability_le_one {d : ℕ} {F : ℝ → ℝ} {a : ℝ} (hF : Cdf.Dist F a)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (hv : Monotone v) (t : ℝ) (g : G) :
    smoothedProbability F b v t g ≤ 1 := by
  have h := Finset.single_le_sum (f := fun g => smoothedProbability F b v t g)
    (fun i _ => smoothedProbability_nonneg F hF.mono hF.nonneg hF.le_one b v hv t i) (Finset.mem_univ g)
  rwa [smoothedProbability_mass] at h

omit [Fintype G] in
theorem smoothedProbability_cv {d : ℕ} {F : ℝ → ℝ} {a ρ : ℝ} (hF : Cdf.Dist F a) (hρ : 0 < ρ)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (g : G) (t : ℝ) :
    smoothedProbability (Cdf.cv ρ F) b v t g = Cdf.cv ρ (fun t => smoothedProbability F b v t g) t := by
  let c := labelDelta (b 0) g
  let a (i : Fin d) := labelDelta (b i.succ) g - labelDelta (b i.castSucc) g
  let f (i : Fin d) (s : ℝ) := Cdf.mo ρ s * F (t-v i-s)
  have hi (i : Fin d) : Integrable (f i) := hF.mul_int (Cdf.mo_integrable hρ) (t-v i)
  have hg (i : Fin d) : Integrable (fun s => a i * f i s) := (hi i).const_mul _
  have hsum : (fun s => Cdf.mo ρ s * smoothedProbability F b v (t-s) g) =
      (fun s => c * Cdf.mo ρ s + ∑ i, a i * f i s) := by
    ext s
    unfold smoothedProbability c a f
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by rw [show t-s-v i = t-v i-s by ring]; ring
  unfold Cdf.cv
  rw [hsum, integral_add ((Cdf.mo_integrable hρ).const_mul _) (integrable_finsetSum _ fun i _ => hg i),
    integral_const_mul, Cdf.mo_int hρ, mul_one, integral_finsetSum _ (fun i _ => hg i)]
  simp_rw [integral_const_mul]
  rfl

theorem smoothedProbability_cv_timeDerivativeMass {d : ℕ} {F : ℝ → ℝ} {a ρ : ℝ}
    (hF : Cdf.Dist F a) (hρ : 0 < ρ) (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (hv : Monotone v) (t : ℝ) :
    ∑ g, |deriv (fun s => smoothedProbability (Cdf.cv ρ F) b v s g) t| ≤ Cdf.Cmu 1 / ρ := by
  let μ := smoothedProbability F b v
  let m := deriv (Cdf.mo ρ)
  have hμ0 (s : ℝ) (g : G) : 0 ≤ μ s g := smoothedProbability_nonneg F hF.mono hF.nonneg hF.le_one b v hv s g
  have hμ1 (s : ℝ) (g : G) : μ s g ≤ 1 := smoothedProbability_le_one hF b v hv s g
  have hmeas (g : G) : Measurable (fun s => μ s g) := smoothedProbability_measurable hF.meas b v g
  have hloc (g : G) : LocallyIntegrable (fun s => μ s g) :=
    (locallyIntegrable_const (μ := volume) (1:ℝ)).mono (hmeas g).aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (hμ0 s g)]; simpa using hμ1 s g)
  have hi : Integrable m := by simpa [m] using Cdf.mo_iter_integrable hρ 1
  have hmi (g : G) : Integrable (fun w => |m w| * μ (t-w) g) :=
    hi.abs.mul_bdd (c := 1) ((hmeas g).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hμ0 _ _)]; exact hμ1 _ _)
  have hder (g : G) : deriv (fun s => smoothedProbability (Cdf.cv ρ F) b v s g) t =
      ∫ w, m w * μ (t-w) g := by
    have he : (fun s => smoothedProbability (Cdf.cv ρ F) b v s g) = Cdf.cv ρ (fun s => μ s g) :=
      funext (smoothedProbability_cv hF hρ b v g)
    rw [he]
    simpa [m] using Cdf.cv_iter hρ (hloc g) 1 t
  simp_rw [hder]
  calc ∑ g, |∫ w, m w * μ (t-w) g| ≤ ∑ g, ∫ w, |m w| * μ (t-w) g := by
          refine Finset.sum_le_sum fun g _ => ?_
          simpa only [abs_mul,abs_of_nonneg (hμ0 _ _)] using
            (abs_integral_le_integral_abs (f := fun w => m w * μ (t-w) g))
    _ = ∫ w, |m w| := by
      rw [← integral_finsetSum _ (fun g _ => hmi g)]
      congr 1
      ext w
      rw [← Finset.mul_sum, show (∑ g, μ (t-w) g) = 1 from smoothedProbability_mass F b v _,mul_one]
    _ = _ := by
      simp only [m]
      have hh := Cdf.mo_iter_int hρ 1
      rw [iteratedDeriv_one,pow_one] at hh
      rw [hh,div_eq_inv_mul]

theorem smoothedProbability_cdf_timeDerivativeMass {d : ℕ} {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (hv : Monotone v) (j : ℕ) (t : ℝ) :
    ∑ g, |deriv (fun s => smoothedProbability (Cdf.cdf δ j) b v s g) t| ≤ Cdf.Cmu 1 / δ j := by
  cases j with
  | zero => exact smoothedProbability_cv_timeDerivativeMass Cdf.heav_dist (h0 0) b v hv t
  | succ j => exact smoothedProbability_cv_timeDerivativeMass (Cdf.cdf_dist' h0 j) (h0 (j+1)) b v hv t

theorem smoothedProbability_cv_timeJetMass {d : ℕ} {F : ℝ → ℝ} {a ρ : ℝ}
    (hF : Cdf.Dist F a) (hρ : 0 < ρ) (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (hv : Monotone v) (k : ℕ) (t : ℝ) :
    ∑ g, |iteratedDeriv k (fun s => smoothedProbability (Cdf.cv ρ F) b v s g) t| ≤ (ρ⁻¹)^k*Cdf.Cmu k := by
  let μ := smoothedProbability F b v
  let m := iteratedDeriv k (Cdf.mo ρ)
  have hμ0 (s : ℝ) (g : G) : 0 ≤ μ s g := smoothedProbability_nonneg F hF.mono hF.nonneg hF.le_one b v hv s g
  have hμ1 (s : ℝ) (g : G) : μ s g ≤ 1 := smoothedProbability_le_one hF b v hv s g
  have hmeas (g : G) : Measurable (fun s => μ s g) := smoothedProbability_measurable hF.meas b v g
  have hloc (g : G) : LocallyIntegrable (fun s => μ s g) :=
    (locallyIntegrable_const (μ := volume) (1:ℝ)).mono (hmeas g).aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (hμ0 s g)]; simpa using hμ1 s g)
  have hi : Integrable m := by simpa [m] using Cdf.mo_iter_integrable hρ k
  have hmi (g : G) : Integrable (fun w => |m w| * μ (t-w) g) :=
    hi.abs.mul_bdd (c := 1) ((hmeas g).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hμ0 _ _)]; exact hμ1 _ _)
  have hder (g : G) : iteratedDeriv k (fun s => smoothedProbability (Cdf.cv ρ F) b v s g) t =
      ∫ w, m w * μ (t-w) g := by
    have he : (fun s => smoothedProbability (Cdf.cv ρ F) b v s g) = Cdf.cv ρ (fun s => μ s g) :=
      funext (smoothedProbability_cv hF hρ b v g)
    rw [he]
    simpa [m] using Cdf.cv_iter hρ (hloc g) k t
  simp_rw [hder]
  calc ∑ g, |∫ w, m w * μ (t-w) g| ≤ ∑ g, ∫ w, |m w| * μ (t-w) g := by
          refine Finset.sum_le_sum fun g _ => ?_
          simpa only [abs_mul,abs_of_nonneg (hμ0 _ _)] using
            (abs_integral_le_integral_abs (f := fun w => m w * μ (t-w) g))
    _ = ∫ w, |m w| := by
      rw [← integral_finsetSum _ (fun g _ => hmi g)]
      congr 1
      ext w
      rw [← Finset.mul_sum, show (∑ g, μ (t-w) g) = 1 from smoothedProbability_mass F b v _,mul_one]
    _ = _ := by
      simp only [m]
      exact Cdf.mo_iter_int hρ k

theorem smoothedProbability_cdf_timeJetMass {d : ℕ} {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (hv : Monotone v) (j k : ℕ) (t : ℝ) :
    ∑ g, |iteratedDeriv k (fun s => smoothedProbability (Cdf.cdf δ j) b v s g) t| ≤ ((δ j)⁻¹)^k*Cdf.Cmu k := by
  cases j with
  | zero => exact smoothedProbability_cv_timeJetMass Cdf.heav_dist (h0 0) b v hv k t
  | succ j => exact smoothedProbability_cv_timeJetMass (Cdf.cdf_dist' h0 j) (h0 (j+1)) b v hv k t

end
end Novikov
