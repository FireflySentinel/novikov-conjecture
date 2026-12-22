module

public import Novikov.WallSurgery.Tori.CobordismOfEquivRot
public import Novikov.WallSurgery.Tori.CobordismOfEquivDeriv

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

variable {y' : StructureRep k n} (D : FaceHomotopy y y')

theorem injective_faceJet (p : FaceProduct y) :
    Injective fun ν : Fin (k + 1 + n) → ℝ => (faceY y p ν, faceS y p ν) := fun a b h =>
  injective_mfderiv_faceProduct_val y p
    ((mfderiv_faceVal y p a).trans (h.trans (mfderiv_faceVal y p b).symm))

theorem surjective_faceJet (p : FaceProduct y) :
    Surjective fun ν : Fin (k + 1 + n) → ℝ => (faceY y p ν, faceS y p ν) := by
  have h : Module.finrank ℝ (Fin (k + 1 + n) → ℝ) =
      Module.finrank ℝ ((Fin (k + n) → ℝ) × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_self]
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((faceY y p).prod (faceS y p)).toLinearMap) h).1 (injective_faceJet y p)

end Novikov.WallSurgery.Tori
