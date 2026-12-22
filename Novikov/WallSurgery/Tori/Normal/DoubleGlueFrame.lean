module

public import Novikov.WallSurgery.Tori.Normal.DoubleChart

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal (Glued glueInl glueInr)

variable {k n r m K : ℕ} {y : StructureRep k n}
  [ChartedSpace (Fin (k + n) → ℝ) (Double y)]
  [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)]

def coreDer (a : CoreInterior y) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) (Double.core y) a

def outerDer (b : outerSet k n) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) (Double.outer y) b

def coreInv (hl : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞
    (Double.core y)) (a : CoreInterior y) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  ((hl a).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap

def outerInv (hr : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞
    (Double.outer y)) (b : outerSet k n) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  ((hr b).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap

variable (hl : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞
    (Double.core y))
  (hr : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double.outer y))

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem coreInv_coreDer (a : CoreInterior y) (ξ : Fin (k + n) → ℝ) :
    coreInv hl a (coreDer a ξ) = ξ :=
  ((hl a).mfderivToContinuousLinearEquiv (by simp)).symm_apply_apply ξ

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem coreDer_coreInv (a : CoreInterior y) (ξ : Fin (k + n) → ℝ) :
    coreDer a (coreInv hl a ξ) = ξ :=
  ((hl a).mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply ξ

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem outerInv_outerDer (b : outerSet k n) (ξ : Fin (k + n) → ℝ) :
    outerInv hr b (outerDer (y := y) b ξ) = ξ :=
  ((hr b).mfderivToContinuousLinearEquiv (by simp)).symm_apply_apply ξ

namespace NormalFraming

variable (F : NormalFraming y r m K)

def leftFrame (a : CoreInterior y) :
    ((Fin (k + n) → ℝ) × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ) :=
  (F.coreFrame a).comp ((coreInv hl a).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ)))

def rightFrame (b : outerSet k n) :
    ((Fin (k + n) → ℝ) × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ) :=
  (F.outerFrame b).comp ((outerInv hr b).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ)))

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
include hl hr in
theorem frame_compatible (a : CoreInterior y) (b : outerSet k n) (hab : Matched y a b) :
    F.leftFrame hl a = F.rightFrame hr b := by
  obtain ⟨g, gs, gv⟩ := (isSmoothMatching_matched y).extendLeft a b hab
  have gab : g a = b := Subtype.ext (gv.self_of_nhds.trans hab.symm)
  have e : Double.core y =ᶠ[𝓝 a] Double.outer y ∘ g :=
    gv.mono fun a' h => Double.core_eq_outer y a' (g a') h
  have gm := gs.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have om : MDifferentiableAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ)
      (Double.outer y) (g a) := (hr (g a)).mdifferentiableAt (by simp)
  have c := e.mfderiv_eq (I := 𝓘(ℝ, Fin (k + n) → ℝ)) (I' := 𝓘(ℝ, Fin (k + n) → ℝ))
  rw [mfderiv_comp (I' := 𝓘(ℝ, Fin (k + n) → ℝ)) a om gm] at c
  refine ContinuousLinearMap.ext fun p => ?_
  obtain ⟨u, w⟩ := p
  set ξ := coreInv hl a u with hξ
  have hu : coreDer a ξ = u := coreDer_coreInv hl a u
  set η := mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) g a ξ with hη
  have hu' : outerDer (y := y) b η = u := by
    rw [← hu, ← gab]
    exact (DFunLike.congr_fun c ξ).symm
  have hi : outerInv hr b u = η := by
    rw [← hu']
    exact outerInv_outerDer hr b η
  change F.coreFrame a (coreInv hl a u, w) = F.outerFrame b (outerInv hr b u, w)
  rw [hi, ← hξ]
  exact (F.frame_overlap a b hab g gs gv gab ξ w).symm

def gluedFrame : Double y → ((Fin (k + n) → ℝ) × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ) :=
  glueLift (isPartialMatching_matched y) (F.leftFrame hl) (F.rightFrame hr)
    (fun a b hab => F.frame_compatible hl hr a b hab)

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem gluedFrame_core (a : CoreInterior y) :
    F.gluedFrame hl hr (Double.core y a) = F.leftFrame hl a :=
  glueLift_inl (isPartialMatching_matched y) _ _
    (fun a b hab => F.frame_compatible hl hr a b hab) a

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem gluedFrame_outer (b : outerSet k n) :
    F.gluedFrame hl hr (Double.outer y b) = F.rightFrame hr b :=
  glueLift_inr (isPartialMatching_matched y) _ _
    (fun a b hab => F.frame_compatible hl hr a b hab) b

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
include hl hr in
theorem injective_gluedFrame (z : Double y) : Injective (F.gluedFrame hl hr z) := by
  rcases glued_cases (isPartialMatching_matched y) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change Injective (F.gluedFrame hl hr (Double.core y a))
    rw [F.gluedFrame_core]
    intro p q h
    have h' := F.injective_coreFrame a h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact Prod.ext (((hl a).mfderivToContinuousLinearEquiv (by simp)).symm.injective h1) h2
  · change Injective (F.gluedFrame hl hr (Double.outer y b))
    rw [F.gluedFrame_outer]
    intro p q h
    have h' := F.injective_outerFrame b h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact Prod.ext (((hr b).mfderivToContinuousLinearEquiv (by simp)).symm.injective h1) h2

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
include hl hr in
theorem proj_gluedFrame (z : Double y) (u : (Fin (k + n) → ℝ) × (Fin r → ℝ)) :
    F.projField 1 z *ᵥ F.gluedFrame hl hr z u = F.gluedFrame hl hr z u := by
  rcases glued_cases (isPartialMatching_matched y) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change F.projField 1 (Double.core y a) *ᵥ F.gluedFrame hl hr (Double.core y a) u =
      F.gluedFrame hl hr (Double.core y a) u
    rw [F.gluedFrame_core, show F.projField 1 (Double.core y a) = F.coreProj 1 a.val from
      F.projField_core 1 a]
    exact F.proj_coreFrame a _
  · change F.projField 1 (Double.outer y b) *ᵥ F.gluedFrame hl hr (Double.outer y b) u =
      F.gluedFrame hl hr (Double.outer y b) u
    rw [F.gluedFrame_outer, show F.projField 1 (Double.outer y b) = F.normalProj from
      F.projField_outer 1 b]
    exact F.proj_outerFrame b _

end NormalFraming

end Novikov.WallSurgery.Tori
