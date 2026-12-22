module

public import Novikov.WallSurgery.Normal.Extend

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism SurgeryTube Surgery HandleSphere openUnitBall handleCollar rimPoint
  norm_rimPoint_le handlePoint contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Stabilize

theorem appendStab_apply (s j : ℕ) (a : Fin s → ℝ) (b : Fin j → ℝ) :
    appendStab s j (a, b) = Fin.append a b := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · rw [Fin.append_left]
    change Sum.elim a b (finSumFinEquiv.symm (Fin.castAdd j l)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [Fin.append_right]
    change Sum.elim a b (finSumFinEquiv.symm (Fin.natAdd s r)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl

theorem appendStab_symm_apply (s j : ℕ) (c : Fin (s + j) → ℝ) :
    (appendStab s j).symm c = (c ∘ Fin.castAdd j, c ∘ Fin.natAdd s) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, appendStab_apply]
  exact (Fin.append_castAdd_natAdd (f := c)).symm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {η : ProjectionBundle M} {s : ℕ} [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem stabilize_apply (F : StableFraming I η s) (j : ℕ) (x : M) (v : TangentSpace I x)
    (w : Fin η.amb → ℝ) (c : Fin (s + j) → ℝ) :
    (F.stabilize j).toFun x (v, w, c) =
      ((F.toFun x (v, w, c ∘ Fin.castAdd j)).1, (F.toFun x (v, w, c ∘ Fin.castAdd j)).2.1,
        Fin.append (F.toFun x (v, w, c ∘ Fin.castAdd j)).2.2 (c ∘ Fin.natAdd s)) := by
  change (splitStab E (Fin η.rank → ℝ) s j).symm
    (F.toFun x (v, w, ((appendStab s j).symm c).1), ((appendStab s j).symm c).2) = _
  rw [appendStab_symm_apply]
  change ((F.toFun x (v, w, c ∘ Fin.castAdd j)).1, (F.toFun x (v, w, c ∘ Fin.castAdd j)).2.1,
    appendStab s j ((F.toFun x (v, w, c ∘ Fin.castAdd j)).2.2, c ∘ Fin.natAdd s)) = _
  rw [appendStab_apply]

end Stabilize

end Novikov.WallSurgery.Normal
