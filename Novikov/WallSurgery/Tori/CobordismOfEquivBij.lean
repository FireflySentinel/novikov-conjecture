module

public import Novikov.WallSurgery.Tori.CobordismOfEquivInj
public import Novikov.WallSurgery.Tori.CobordismOfEquivSurj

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

section Framing

variable (ξ : Coefficient k n ⊤)
  (F₀ : StableFraming (manifoldModel (k + n)) (ξ.bundle.pullback y.map) 0)
  (T : C(FaceProduct y, (Fin ξ.bundle.amb → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ)))
  (hT : ∀ p, BijOn (T p) {v | ξ.bundle.proj (faceProj (faceMap y D p)) v = v}
    {v | ξ.bundle.proj (y.map (p.val y).1) v = v})

def faceStableFraming : StableFraming (manifoldModel (k + 1 + n))
    ((faceCoefficient ξ).bundle.pullback (faceMap y D)) 0 where
  toFun p := faceFraming y D ξ F₀ T p
  continuous := continuous_faceFraming y D ξ F₀ T
  apply_proj p v w u := faceFraming_proj y D ξ F₀ T p v w u
  bijOn p := ⟨fun _ _ => mem_univ _, injOn_faceFraming y D ξ F₀ T hT p,
    surjOn_faceFraming y D ξ F₀ T hT p⟩

end Framing

end Novikov.WallSurgery.Tori
