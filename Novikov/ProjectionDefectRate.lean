module

public import Novikov.ProjectionCommonMesh

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus.ProjectionWeightedProduct

open Cut Filter

def defectBound (d : Type) [Fintype d] (K : ℕ) (M γ c : ℝ) (n : ℕ) :=
  (Fintype.card (FourIndex d) : ℝ) * ((Fintype.card (Fin 4 × Fin 4) : ℝ) *
    ((Fintype.card (Fin 4) : ℝ) * (K:ℝ)^2 * (M^2 * meshError d γ c n)))

private theorem meshError_le (d : Type) [Fintype d] (M : ℝ) (hM : 0 ≤ M)
    {γ c : ℝ} {n : ℕ} (h₁ : 1 ≤ Real.exp (γ*n))
    (h₂ : M * (1+4*(Fintype.card d : ℝ)^2) ≤ Real.exp (γ*n)) :
    M * meshError d γ c n ≤ Real.exp (2*(γ*n)-c*(n:ℝ)^2) := by
  have hn := Real.exp_pos (-(c*(n:ℝ)^2))
  rw [meshError,neg_mul]
  calc
    _ ≤ M * (Real.exp (γ*n)*Real.exp (-(c*(n:ℝ)^2)) +
        4*(Fintype.card d : ℝ)^2 * Real.exp (γ*n) * Real.exp (-(c*(n:ℝ)^2))) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left hn.le h₁) _) hM
    _ = M * (1+4*(Fintype.card d : ℝ)^2) * Real.exp (γ*n) * Real.exp (-(c*(n:ℝ)^2)) := by ring
    _ ≤ Real.exp (γ*n) * Real.exp (γ*n) * Real.exp (-(c*(n:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le) hn.le
    _ = _ := by rw [← Real.exp_add,← Real.exp_add,two_mul,sub_eq_add_neg]

theorem eventually_defectBound (d : Type) [Fintype d] (K : ℕ) (M : ℝ)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, defectBound d K M γ c n ≤ Real.exp (-(c/2*(n:ℝ)^2)) ∧
      4 * defectBound d K M γ c n < 1 ∧
      (Fintype.card (FourIndex d) : ℝ)^2 * defectBound d K M γ c n ≤
        Real.exp (-(c/2*(n:ℝ)^2)) := by
  let C := (Fintype.card (FourIndex d) : ℝ) * ((Fintype.card (Fin 4 × Fin 4) : ℝ) *
    ((Fintype.card (Fin 4) : ℝ) * (K:ℝ)^2 * M^2))
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_stage_scales (FourIndex d) hγ hc,
    exp_eventually_ge hγ (C*(1+4*(Fintype.card d : ℝ)^2)),eventually_gt_atTop 0]
    with n hscale hbound hn
  obtain ⟨hl,_,hd,hq⟩ := hscale
  have he : defectBound d K M γ c n = C * meshError d γ c n := by
    simp only [defectBound,C,mul_assoc]
  have hb := meshError_le (c:=c) d C hC (show 1 ≤ Real.exp (γ*n) by linarith) hbound
  have hpos : 0 < γ*(n:ℝ) := by positivity
  have hu (x : ℝ) (hx : x ≤ Real.exp (γ*n)) :
      x * defectBound d K M γ c n ≤ Real.exp (-(c/2*(n:ℝ)^2)) := by
    rw [he]
    refine (mul_le_mul hx hb (mul_nonneg hC (meshError_nonneg _ _ _ _))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  exact ⟨by simpa only [one_mul] using hu 1 (by linarith),(hu 4 (by linarith)).trans_lt (Real.exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity))),hu _ hd⟩

end Novikov.PathCalculus.ProjectionWeightedProduct
