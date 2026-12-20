module

public import Novikov.Curvature.AugmentedDerivativeFactors

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov.CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

omit [Group G] in
theorem motionRate_contDiff (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    {d : ℕ} (b : Fin (d+1)→G) : ContDiff ℝ ∞ (fun v=>p.motionRate b v τ) := by
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  unfold motionRate
  exact (ContDiff.sum fun i _=>p.theta_smooth b hτ i).neg

theorem prefixScalar_augmented_derivs_bound (s : ℕ) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
      (Q : TraceChart G) (n m : ℕ), Q.n=n+m → ∀ a : PrefixFactor,
      (a.degree ≠ 2 → a.motions < m) → ∀ w,absoluteChronological n m w →
      ∀ T B : ℝ,0 ≤ T → 1 ≤ B → AbsoluteTimeLimit n m w T →
      p.AugmentedJetBound τ Q s B →
      Gr.CD ∞ (fun z=>p.prefixScalar Q n z τ a) ∧
      ∀ l : List ℤ,l.length ≤ s →
      |formCoordinateDerivs l (fun z=>p.prefixScalar Q n z τ a) w| ≤
        p.prefixScalar Q n w τ a*K*(B*max 1 T)^s := by
  obtain ⟨K₀,hK₀,hExp⟩ := coordinateDerivatives_exp_normalized_bound s
  let K := K₀*((2:ℝ)^(s+1))^s
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hK₀ (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  refine ⟨K,hK,?_⟩
  intro p τ Q n m hQ a ha w hw T B hT hB ht hjet
  have hBT : 1 ≤ B*max 1 T := one_le_mul_of_one_le_of_one_le hB (le_max_left _ _)
  by_cases hd : a.degree=2
  · simp only [prefixScalar,hd,ite_true]
    refine ⟨Gr.CD.const _,?_⟩
    intro l hl
    cases l with
    | nil =>
      have h := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hBT (n:=s))
      simpa [formCoordinateDerivs] using h
    | cons i l =>
      have hdep : DependsOnAxes ∅ (fun _ : ℤ→ℝ=>(1:ℝ)) := by intro v z he; rfl
      rw [formCoordinateDerivs_zero_outside _ _ _ hdep ⟨i,by simp,by simp⟩,abs_zero]
      positivity
  · have hr := ha hd
    let F := fun v=>p.motionRate Q.labels v τ
    let f (z : ℤ→ℝ) := ∫ t in prefixTime n a.motions z..prefixTime n (a.motions+1) z,
      F (fun i=>physicalCuts n z i.val-t)
    have hF : ContDiff ℝ ∞ F := p.motionRate_contDiff τ Q.labels
    have hFjet (v : Fin Q.n→ℝ) (hv : Monotone v) (r : List (Fin Q.n→ℝ)) (hr : r.length ≤ s)
        (hdir : ∀ x∈r,x∈Set.range (@chartMotionDirection Q.n)) :
        |directionalJets r F v| ≤ B := by
      simpa only [F,p.motionRate_eq_interior τ Q.labels] using (hjet v hv r hr hdir ∅).2.2
    have hQ' : Q.n≤n+m+1 := by omega
    have hjetBounds (l : List ℤ) (hl : l.length ≤ s) : Gr.CD ∞ f ∧
        |formCoordinateDerivs l f w| ≤ (2:ℝ)^(l.length+1)*(B*max 1 T) :=
      primitiveSegment_jetBounds n m Q.n a.motions hQ' hr F hF s B (zero_le_one.trans hB)
        hFjet w hw T hT ht l hl
    have hcd := (hjetBounds [] (by simp)).1
    let M := (2:ℝ)^(s+1)*(B*max 1 T)
    have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hBT
    have hBound (l : List ℤ) (hl : l.length ≤ s) : |formCoordinateDerivs l f w| ≤ M :=
      (hjetBounds l hl).2.trans (by
          unfold M
          apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega))
          positivity)
    have he : (fun z=>p.prefixScalar Q n z τ a)=fun z=>Real.exp (f z) := by
      funext z
      simp [prefixScalar,hd,prefixWeight,f,F]
    rw [he]
    refine ⟨?_,?_⟩
    · intro U z
      exact (hcd U z).exp
    · intro l hl
      have hh := hExp f hcd w M hM (fun l _ hl=>hBound l hl) l hl
      refine hh.trans_eq ?_
      rw [congrFun he w]
      unfold M K
      rw [mul_pow]
      ring

end Novikov.CurvatureParameters
end
