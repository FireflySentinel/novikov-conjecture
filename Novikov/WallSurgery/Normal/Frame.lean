module

public import Novikov.WallSurgery.Normal.Extend
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Novikov.WallSurgery.Normal.FrameStabilize
public import Novikov.WallSurgery.Normal.FrameLinkContinuous
public import Novikov.WallSurgery.Normal.FrameCentreContinuous

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism SurgeryTube Surgery HandleSphere openUnitBall handleCollar rimPoint
  norm_rimPoint_le handlePoint contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Sigma

variable {q m : ℕ}

theorem continuousOn_handleTwist : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) => handleTwist p.1 p.2)
    {p | ‖p.2‖ ≤ 1} := by
  set A : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :=
    {p | ‖p.2‖ ≤ 1 ∧ 1 / 2 ≤ ‖p.1‖} with hA
  set B : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :=
    {p | ‖p.2‖ ≤ 1 ∧ 1 / 4 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 / 2} with hB
  set C : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :=
    {p | ‖p.2‖ ≤ 1 ∧ ‖p.1‖ ≤ 1 / 4} with hC
  have hx : Continuous fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖p.1‖ := continuous_fst.norm
  have hz : IsClosed {p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) |
      ‖p.2‖ ≤ 1} := isClosed_le continuous_snd.norm continuous_const
  have hAc : IsClosed A := hz.inter (isClosed_le continuous_const hx)
  have hBc : IsClosed B :=
    hz.inter ((isClosed_le continuous_const hx).inter (isClosed_le hx continuous_const))
  have hCc : IsClosed C := hz.inter (isClosed_le hx continuous_const)
  have hcA : ContinuousOn (fun p => handleTwist p.1 p.2) A := by
    refine (continuousOn_linkMap.mono fun p hp => ?_).congr fun p hp => ?_
    · have : (0 : ℝ) < ‖p.1‖ := by linarith [hp.2]
      exact ⟨norm_ne_zero_iff.1 this.ne', hp.1⟩
    · exact ite_eq_left hp.2
  have hcB : ContinuousOn (fun p => handleTwist p.1 p.2) B := by
    have hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
        ((2 * ‖p.1‖)⁻¹ • p.1, (4 * ‖p.1‖ - 1) • p.2)) B := by
      have hinv : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
          (2 * ‖p.1‖)⁻¹) B :=
        (continuous_const.mul hx).continuousOn.inv₀ fun p hp =>
          (by linarith [hp.2.1] : (0 : ℝ) < 2 * ‖p.1‖).ne'
      exact (hinv.smul continuous_fst.continuousOn).prodMk
        (((continuous_const.mul hx).sub continuous_const).smul continuous_snd).continuousOn
    refine (continuousOn_linkMap.comp hf fun p hp => ⟨?_, ?_⟩).congr fun p hp => ?_
    · have h₀ : (0 : ℝ) < ‖p.1‖ := by linarith [hp.2.1]
      exact smul_ne_zero (inv_ne_zero (by positivity)) (norm_ne_zero_iff.1 h₀.ne')
    · change ‖(4 * ‖p.1‖ - 1) • p.2‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hp.2.1] : (0 : ℝ) ≤ 4 * ‖p.1‖ - 1)]
      calc (4 * ‖p.1‖ - 1) * ‖p.2‖ ≤ 1 * 1 :=
            mul_le_mul (by linarith [hp.2.2]) hp.1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · change handleTwist p.1 p.2 = linkMap ((2 * ‖p.1‖)⁻¹ • p.1) ((4 * ‖p.1‖ - 1) • p.2)
      unfold handleTwist
      split_ifs with h₁
      · have h : ‖p.1‖ = 1 / 2 := le_antisymm hp.2.2 h₁
        rw [h, show (2 * (1 / 2) : ℝ)⁻¹ = 1 by norm_num,
          show (4 * (1 / 2) - 1 : ℝ) = 1 by norm_num, one_smul, one_smul]
      · rfl
      · exact absurd hp.2.1 ‹_›
  have hcC : ContinuousOn (fun p => handleTwist p.1 p.2) C := by
    refine (continuous_centreMap.comp continuous_fst).continuousOn.congr fun p hp => ?_
    change handleTwist p.1 p.2 = centreMap p.1
    unfold handleTwist
    split_ifs with h₁ h₂
    · exact absurd (h₁.trans hp.2) (by norm_num)
    · have h : ‖p.1‖ = 1 / 4 := le_antisymm hp.2 h₂
      set u : EuclideanSpace ℝ (Fin q) := (4 : ℝ) • p.1 with hu
      have hun : ‖u‖ = 1 := by
        rw [hu, norm_smul, h]
        norm_num
      have e₁ : (2 * ‖p.1‖)⁻¹ • p.1 = (1 / 2 : ℝ) • u := by
        rw [h, hu, smul_smul]
        norm_num
      have e₂ : (4 * ‖p.1‖ - 1) • p.2 = 0 := by
        rw [h, show (4 * (1 / 4) - 1 : ℝ) = 0 by norm_num, zero_smul]
      have e₃ : (1 / 4 : ℝ) • u = p.1 := by
        rw [hu, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul]
      rw [e₁, e₂, linkMap_half u hun, e₃]
    · rfl
  refine (((hcA.union_of_isClosed hcB hAc hBc).union_of_isClosed hcC (hAc.union hBc) hCc)).mono
    fun p (hp : ‖p.2‖ ≤ 1) => ?_
  rcases le_total (1 / 2) ‖p.1‖ with h | h
  · exact Or.inl (Or.inl ⟨hp, h⟩)
  rcases le_total (1 / 4) ‖p.1‖ with h' | h'
  · exact Or.inl (Or.inr ⟨hp, h', h⟩)
  · exact Or.inr ⟨hp, h'⟩

end Sigma

end Novikov.WallSurgery.Normal
