module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section

open scoped ZeroAtInfty

namespace Novikov.Banach

variable {Y E : Type*} [TopologicalSpace Y]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E] [StarModule ℂ E]

theorem suspensionContinuousStar : ContinuousStar C₀(Y,E) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let t : E →L[ℝ] E :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x => by
        change star ((r:ℂ) • x)=(r:ℂ) • star x
        simp
      cont := continuous_star }
  have h : LipschitzWith ‖t‖₊ (star : C₀(Y,E) → C₀(Y,E)) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm, ← star_sub]
    change ‖(star (f-g)).toBCF‖≤‖t‖*‖f-g‖
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro y
    change ‖t ((f-g) y)‖≤‖t‖*‖(f-g).toBCF‖
    exact (t.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((f-g).toBCF.norm_coe_le_norm y) (norm_nonneg t))
  exact ⟨h.continuous⟩

end Novikov.Banach
