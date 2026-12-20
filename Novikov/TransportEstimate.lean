module

public import Novikov.Transport

@[expose] public section

noncomputable section

namespace Novikov

open MeasureTheory
open scoped BigOperators Classical

universe u v

theorem transport :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ Tstar : ℝ, ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ {H : Type u} {A : Type v} [Group H] [Fintype A]
      (P : Group.Generators H A) (cG L n : ℝ) (hL : 1 ≤ L) (hn : 0 < n)
      (ηstar : ℝ) (hη0 : 0 < ηstar) (hη1 : ηstar ≤ 1/1000)
      (J : ℕ) (_ : 0 < J) (hJ : dyadicRadius L n J ≤ 1/32)
      (_ : 1/32 < dyadicRadius L n (J+1))
      {d : ℕ} (labels : Fin (d+1) → H) (cuts : Fin d → ℝ) (_ : Monotone cuts)
      (τ : Set.Icc (0:ℝ) 1) (T Vstar : ℝ), 2 ≤ T → T ≤ Tstar →
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P cG L n hL hn ηstar hη0 hη1 J hJ
    let q (s : ℝ) := scorePositionQ labels (fun i => cuts i - s) L n J
    let π (s : ℝ) := scorePositionLp
      (scoreChartPositionVector labels (fun i => cuts i - s) L n J p.balls)
    let ρ := Real.exp (∫ s in (0:ℝ)..T, -(∑ i, p.theta labels (fun j => cuts j - s) τ i))
    scorePathTotalJump (labels 0) (scoreChartCuts labels cuts) ≤ Vstar →
      Real.log ρ ≤ (τ:ℝ) * (20*Tstar*ηstar*n + 2*Vstar/L
        - c₀*n*(if min (q 0) (q T) ≤ 72/100 then 1 else 0)
        - c₁*n^(9/8:ℝ)*dist (π T) (π 0)^2) := by
  refine ⟨scorePositionRadius/5,div_pos scorePositionRadius_pos (by norm_num),?_⟩
  intro Tstar
  have hc₁ := (scorePosition_transport_constants_pos (le_max_left 0 Tstar)).2
  refine ⟨scoreTransportConstant scorePositionRoot (max 0 Tstar),hc₁,?_⟩
  intro H A _ _ P cG L n hL hn ηstar hη0 hη1 J hJ0 hJ hJmax d labels cuts hcuts τ T Vstar hT hTT
  let := P.normedGroup
  intro p q π ρ hV
  change Real.log (Real.exp (∫ s in (0:ℝ)..T,-(∑ i,p.theta labels (fun j=>cuts j-s) τ i))) ≤ _
  rw [Real.log_exp,intervalIntegral.integral_of_le (by linarith : 0≤T),←integral_Icc_eq_integral_Ioc]
  simp_rw [p.theta_shift]
  rw [max_eq_right (by linarith : 0≤Tstar)]
  have h := chartGlobalTheta_transport_bound labels cuts hcuts hL hn (scoreCG_ge_four cG)
    hη0 hη1 J hJ0 hJ hJmax hT hTT τ.property.1 τ.property.2 hV
    p.eta_pos p.lambda_pos p.balls
  dsimp only [p,q,π,CurvatureParameters.ofScore]
  exact h

end Novikov
