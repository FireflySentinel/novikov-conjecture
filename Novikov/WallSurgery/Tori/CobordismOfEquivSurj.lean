module

public import Novikov.WallSurgery.Tori.CobordismOfEquivJet
public import Novikov.WallSurgery.Tori.CobordismOfEquivFraming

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

include hT in
theorem surjOn_faceFraming (p : FaceProduct y) :
    SurjOn (faceFraming y D ξ F₀ T p)
      {z | ξ.bundle.proj (faceProj (faceMap y D p)) z.2.1 = z.2.1} univ := by
  rintro ⟨a, b, c⟩ -
  obtain ⟨⟨z, δ⟩, hz⟩ := surjective_faceRot y p a
  obtain ⟨⟨v, w, u⟩, hw, hv⟩ := (F₀.bijOn (p.val y).1).surjOn (mem_univ (z, b, c))
  change ξ.bundle.proj (y.map (p.val y).1) w = w at hw
  obtain ⟨w', hw', hwT⟩ := (hT p).surjOn
    (show w ∈ {v | ξ.bundle.proj (y.map (p.val y).1) v = v} from hw)
  change ξ.bundle.proj (faceProj (faceMap y D p)) w' = w' at hw'
  obtain ⟨ν, hν⟩ := surjective_faceJet y p (v, δ)
  obtain ⟨hν1, hν2⟩ := Prod.ext_iff.1 hν
  change faceY y p ν = v at hν1
  change faceS y p ν = δ at hν2
  refine ⟨(ν, w', u), hw', ?_⟩
  have h1 : faceBaseFraming y D ξ F₀ T p (ν, w', u) = (z, b, c) := by
    rw [faceBaseFraming_apply, hw', hν1, hwT]
    exact hv
  rw [faceFraming_apply, h1, hν2]
  exact Prod.ext hz rfl

end Framing

end Novikov.WallSurgery.Tori
