module

public import Novikov.ScoresTransport

@[expose] public section

open scoped BigOperators Matrix ContDiff Classical
open Matrix Finset

namespace Novikov

noncomputable section

universe u v

theorem scores {G : Type u} {A : Type v} [Group G] [Fintype A] (P : Group.Generators G A) :
    letI := P.normedGroup
    ∃ CG : ℝ, 0 < CG ∧
    ∀ r : ℝ, 1 ≤ r → ∃ B : ℕ → Polynomial ℝ,
    ∀ η : ℝ, 0 < η → η ≤ 1/1000 →
    let lam := scoreLambda CG r η
    ∃ Y : (G →₀ ℝ) → (G →₀ ℝ),
      (∀ μ g, Y (μ.mapDomain (Equiv.mulLeft g)) =
        (Y μ).mapDomain (Equiv.mulLeft g)) ∧
      (∀ (μ : G →₀ ℝ), (∀ i, 0 ≤ μ i) → μ.sum (fun _ a => a) = 1 →
        (∀ i, 0 ≤ Y μ i) ∧
        (Y μ).sum (fun _ a => |a|) ≤ 4 ∧
        (∀ i, Y μ i ≠ 0 → ∃ j, μ j ≠ 0 ∧ dist i j < 4*r) ∧
        (∀ i, |scoreGlobalAction r (Y μ - μ) i| ≤ 2*η)) ∧
      ∀ T : Finset G, ∃ S : Finset G, T ⊆ S ∧
        ∃ F : (S → ℝ) → (S → ℝ), ContDiff ℝ ∞ F ∧
        (∀ (μ : G →₀ ℝ), μ.support ⊆ T →
          Y μ = scoreFiniteExtend S (F fun i : S => μ i)) ∧
        ∀ (μ : S → ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
          let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
          (∃ w : S → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 5 ∧
            ∀ h : S → ℝ, (∀ i, w i = 0 → fderiv ℝ F μ h i = 0) ∧
            Real.sqrt (∑ i, (fderiv ℝ F μ h i)^2 / w i) ≤
              Real.sqrt 5 * lam * ‖M *ᵥ h‖) ∧
          (∀ k : ℕ, ∀ h : Fin k → S → ℝ, (∀ a, (∑ i, |h a i|) ≤ 1) →
            (∑ i, |iteratedFDeriv ℝ k F μ h i|) ≤ (B k).eval (1/η)) := by
  let := P.normedGroup
  obtain ⟨CG,hCG,hY,hB⟩ := lem_scores P
  refine ⟨CG,by linarith,?_⟩
  intro r hr
  obtain ⟨B,hB⟩ := hB r hr
  refine ⟨B,?_⟩
  intro η hη hηmax lam
  have hr' : 0 < r := by linarith
  have hlam := scoreLambda_positive (show 0 < CG by linarith) hr hη (by linarith)
  let hballs := fun k : G => scoreWordMetric_ball_finite P k (6*r)
  let Y := scoreGlobalMapSigned hr' hη hlam.le hballs
  obtain ⟨hp,he⟩ := hY r η hr hη hηmax
  refine ⟨Y,fun μ g => he μ (Equiv.mulLeft g) (fun i j => dist_mul_left g i j),hp,?_⟩
  intro T
  let S := T.biUnion fun k => (hballs k).toFinset
  have hs (i k : G) (hk : k ∈ T) (hd : dist i k < 6*r) : i ∈ S :=
    Finset.mem_biUnion.mpr ⟨k,hk,(hballs k).mem_toFinset.mpr hd⟩
  have hTS : T ⊆ S := fun i hi => hs i i hi (by rw [dist_self]; positivity)
  let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
  have hM : M.IsSymm := by ext i j; exact scoreKernel_symm r j i
  let F := scoreMap hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam.le
  refine ⟨S,hTS,F,scoreMap_smooth hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam.le,?_,?_⟩
  · intro μ hμ
    exact scoreGlobalMap_restrict_of_contains hr' hη hlam.le hballs μ S fun i k hk =>
      hs i k (hμ (Finsupp.mem_support_iff.mpr hk))
  · intro μ hμ hm
    exact (hB S η hη hηmax μ hμ hm).2

end

end Novikov
