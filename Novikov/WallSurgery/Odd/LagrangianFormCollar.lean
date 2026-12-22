module

public import Novikov.WallSurgery.Odd.LagrangianFormModel

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Even (UniversalCover Cover sphereSign Orientation)

universe u v

section Collar

variable {k : ℕ} (a b : HandleSphere (k + 1))

def collarTorusChart : C(Fin (2 * k) → ℝ, TubeTorus k) :=
  ((⟨fun u => shiftChart k a ((PiLp.homeomorph 2 fun _ : Fin k => ℝ).symm u),
      (shiftChart k a).continuous.comp
        (PiLp.homeomorph 2 fun _ : Fin k => ℝ).symm.continuous⟩ :
      C(Fin k → ℝ, HandleSphere (k + 1))).prodMap (sphereGraph b)).comp
    ⟨torusCoordinates k, (torusCoordinates k).continuous⟩

theorem isOpenEmbedding_collarTorusChart : IsOpenEmbedding (collarTorusChart a b) := by
  have h1 : IsOpenEmbedding fun u : Fin k → ℝ =>
      shiftChart k a ((PiLp.homeomorph 2 fun _ : Fin k => ℝ).symm u) :=
    (isOpenEmbedding_shiftChart a).comp
      (PiLp.homeomorph 2 fun _ : Fin k => ℝ).symm.isOpenEmbedding
  exact (h1.prodMap (isOpenEmbedding_sphereGraph b)).comp
    (torusCoordinates k).toHomeomorph.isOpenEmbedding

theorem collarTorusChart_zero : collarTorusChart a b 0 = (a, b) := by
  change (shiftChart k a (WithLp.toLp 2 (torusCoordinates k 0).1),
    sphereGraph b (torusCoordinates k 0).2) = (a, b)
  rw [map_zero]
  exact Prod.ext (shiftChart_zero a) (sphereGraph_zero b)

def tubeCollarMap (q : ℝ × (Fin (2 * k) → ℝ)) :
    HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) :=
  ((collarTorusChart a b q.2).1, Real.exp q.1 • (collarTorusChart a b q.2).2.1)

theorem isOpenEmbedding_tubeCollarMap : IsOpenEmbedding (tubeCollarMap a b) := by
  have h0 : IsOpenEmbedding fun u : Fin k → ℝ =>
      shiftChart k a ((PiLp.homeomorph 2 fun _ : Fin k => ℝ).symm u) :=
    (isOpenEmbedding_shiftChart a).comp
      (PiLp.homeomorph 2 fun _ : Fin k => ℝ).symm.isOpenEmbedding
  have h1 := h0.prodMap (isOpenEmbedding_collarPolar (k := k) b)
  let e1 : ℝ × (Fin (2 * k) → ℝ) ≃ₜ (Fin k → ℝ) × (ℝ × (Fin k → ℝ)) :=
    { toFun := fun q => ((torusCoordinates k q.2).1, q.1, (torusCoordinates k q.2).2)
      invFun := fun p => (p.2.1, (torusCoordinates k).symm (p.1, p.2.2))
      left_inv := fun q => Prod.ext rfl ((torusCoordinates k).symm_apply_apply q.2)
      right_inv := fun p => by
        simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.mk.eta]
      continuous_toFun :=
        (continuous_fst.comp ((torusCoordinates k).continuous.comp continuous_snd)).prodMk
          (continuous_fst.prodMk
            (continuous_snd.comp ((torusCoordinates k).continuous.comp continuous_snd)))
      continuous_invFun :=
        (continuous_fst.comp continuous_snd).prodMk ((torusCoordinates k).symm.continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))) }
  have e : tubeCollarMap a b =
      (Prod.map (fun u : Fin k → ℝ =>
          shiftChart k a ((PiLp.homeomorph 2 fun _ : Fin k => ℝ).symm u))
        fun p : ℝ × (Fin k → ℝ) => Real.exp p.1 • (sphereGraph b p.2 : EuclideanSpace ℝ (Fin (k + 1)))) ∘
          e1 := funext fun _ => rfl
  rw [e]
  exact h1.comp e1.isOpenEmbedding

theorem norm_snd_tubeCollarMap (q : ℝ × (Fin (2 * k) → ℝ)) :
    ‖(tubeCollarMap a b q).2‖ = Real.exp q.1 := by
  change ‖Real.exp q.1 • (collarTorusChart a b q.2).2.1‖ = _
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    mem_sphere_zero_iff_norm.1 (collarTorusChart a b q.2).2.2, mul_one]

end Collar

end Novikov.WallSurgery.Odd
