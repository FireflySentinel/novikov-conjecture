module

public import Novikov.KernelControl

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped Matrix.Norms.Operator ENNReal

variable {G K A : Type*} [Group G] [DecidableEq G] [Fintype K]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] {D T κ₀ : ℝ}

theorem kernelControl_eventually (P : Group.Generators G K) (p : Matrix d d (CutAlgebra α))
    (hκ : 0 < κ₀)
    (hp : letI := P.normedGroup
          Summable fun g => Real.exp (κ₀*‖g‖) * pointWeight p g)
    (s : ℕ) (hD : 1 ≤ D) (hT : 1 ≤ T) :
    ∃ ζ γ c H : ℝ, 0 < ζ ∧ 0 < γ ∧ 0 < c ∧ ∃ N : ℕ, ∀ᶠ n : ℕ in atTop,
      letI := P.normedGroup
      letI := countable_of_generators P
      Nonempty (KernelControl p κ₀ D H T ζ γ c s N n) := by
  let := P.normedGroup
  let := countable_of_generators P
  let γ := (scorePositionRadius/5)/1000
  have hγ : 0 < γ := by unfold γ; linarith [scorePositionRadius_pos]
  have hγ' : 101*γ ≤ scorePositionRadius/5 := by unfold γ; linarith [scorePositionRadius_pos]
  obtain ⟨H,hH,hrows⟩ := kernelRows_eventually P s (show 0 < κ₀/12 by positivity)
    (show 4*(κ₀/12) ≤ κ₀/2 by linarith) hγ hT
  have hp' : Summable fun g => Real.exp (2*(κ₀/2)*‖g‖) * pointWeight p g := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hp
  obtain ⟨ζ,c,hζ,hc,he⟩ := envelope_eventually p (half_pos hκ) hp' hD hH hT hγ hγ'
  obtain ⟨N,hr⟩ := hrows ζ hζ
  refine ⟨ζ,γ,c,H,hζ,hγ,hc,N,?_⟩
  filter_upwards [hr,he ζ hζ le_rfl,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/ζ))] with n h₁ h₂ h₃
  obtain ⟨h₁⟩ := h₁
  have hz : 1 ≤ ζ*(n:ℝ) := by linarith [(div_le_iff₀ hζ).mp h₃]
  exact ⟨h₁,h₂,hκ,hD,hH,hζ,hz⟩

end Novikov.PathCalculus
