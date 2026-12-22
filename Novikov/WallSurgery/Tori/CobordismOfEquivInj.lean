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
theorem injOn_faceFraming (p : FaceProduct y) :
    InjOn (faceFraming y D ξ F₀ T p)
      {z | ξ.bundle.proj (faceProj (faceMap y D p)) z.2.1 = z.2.1} := by
  rintro ⟨ν, w, u⟩ hw ⟨ν', w', u'⟩ hw' h
  change ξ.bundle.proj (faceProj (faceMap y D p)) w = w at hw
  change ξ.bundle.proj (faceProj (faceMap y D p)) w' = w' at hw'
  rw [faceFraming_apply, faceFraming_apply] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (injective_faceRot y p h1)
  have h5 : faceBaseFraming y D ξ F₀ T p (ν, w, u) =
      faceBaseFraming y D ξ F₀ T p (ν', w', u') := Prod.ext h3 h2
  rw [faceBaseFraming_apply, faceBaseFraming_apply, hw, hw'] at h5
  have m : ∀ w : Fin ξ.bundle.amb → ℝ, ξ.bundle.proj (faceProj (faceMap y D p)) w = w →
      ξ.bundle.proj (y.map (p.val y).1) (T p w) = T p w := fun w hw => (hT p).mapsTo hw
  have h6 := (F₀.bijOn (p.val y).1).injOn
    (x₁ := (faceY y p ν, T p w, u)) (m w hw) (x₂ := (faceY y p ν', T p w', u')) (m w' hw') h5
  obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
  obtain ⟨h9, h10⟩ := Prod.ext_iff.1 h8
  have h11 : w = w' := (hT p).injOn hw hw' h9
  have h12 : ν = ν' := injective_faceJet y p (Prod.ext h7 h4)
  exact Prod.ext h12 (Prod.ext h11 h10)

end Framing

end Novikov.WallSurgery.Tori
