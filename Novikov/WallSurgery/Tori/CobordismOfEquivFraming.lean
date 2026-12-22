module

public import Novikov.WallSurgery.Tori.CobordismOfEquivRot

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

def faceInput (p : FaceProduct y) :
    ((Fin (k + 1 + n) → ℝ) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
      ((Fin (k + n) → ℝ) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ)) :=
  (faceY y p).prodMap (((T p).comp (ξ.bundle.proj (faceProj (faceMap y D p)))).prodMap
    (ContinuousLinearMap.id ℝ _))

def faceBaseFraming (p : FaceProduct y) :
    ((Fin (k + 1 + n) → ℝ) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
      (Fin (k + n) → ℝ) × (Fin ξ.bundle.rank → ℝ) × (Fin 0 → ℝ) :=
  (show ((Fin (k + n) → ℝ) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
      (Fin (k + n) → ℝ) × (Fin ξ.bundle.rank → ℝ) × (Fin 0 → ℝ) from
    F₀.toFun (p.val y).1).comp (faceInput y D ξ T p)

def faceFraming (p : FaceProduct y) :
    ((Fin (k + 1 + n) → ℝ) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
      (Fin (k + 1 + n) → ℝ) × (Fin ξ.bundle.rank → ℝ) × (Fin 0 → ℝ) :=
  ((faceRot y p).comp
    (((ContinuousLinearMap.fst ℝ _ _).comp (faceBaseFraming y D ξ F₀ T p)).prod
      ((faceS y p).comp (ContinuousLinearMap.fst ℝ _ _)))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (faceBaseFraming y D ξ F₀ T p))

theorem faceBaseFraming_apply (p : FaceProduct y) (ν : Fin (k + 1 + n) → ℝ)
    (w : Fin ξ.bundle.amb → ℝ) (u : Fin 0 → ℝ) :
    faceBaseFraming y D ξ F₀ T p (ν, w, u) =
      F₀.toFun (p.val y).1
        (faceY y p ν, T p (ξ.bundle.proj (faceProj (faceMap y D p)) w), u) :=
  rfl

theorem faceBaseFraming_proj (p : FaceProduct y) (ν : Fin (k + 1 + n) → ℝ)
    (w : Fin ξ.bundle.amb → ℝ) (u : Fin 0 → ℝ) :
    faceBaseFraming y D ξ F₀ T p (ν, ξ.bundle.proj (faceProj (faceMap y D p)) w, u) =
      faceBaseFraming y D ξ F₀ T p (ν, w, u) := by
  have h : ξ.bundle.proj (faceProj (faceMap y D p))
      (ξ.bundle.proj (faceProj (faceMap y D p)) w) =
      ξ.bundle.proj (faceProj (faceMap y D p)) w :=
    DFunLike.congr_fun (ξ.bundle.idem _) w
  rw [faceBaseFraming_apply, faceBaseFraming_apply, h]

theorem faceFraming_apply (p : FaceProduct y) (ν : Fin (k + 1 + n) → ℝ)
    (w : Fin ξ.bundle.amb → ℝ) (u : Fin 0 → ℝ) :
    faceFraming y D ξ F₀ T p (ν, w, u) =
      (faceRot y p ((faceBaseFraming y D ξ F₀ T p (ν, w, u)).1, faceS y p ν),
        (faceBaseFraming y D ξ F₀ T p (ν, w, u)).2) :=
  rfl

theorem faceFraming_proj (p : FaceProduct y) (ν : Fin (k + 1 + n) → ℝ)
    (w : Fin ξ.bundle.amb → ℝ) (u : Fin 0 → ℝ) :
    faceFraming y D ξ F₀ T p (ν, ξ.bundle.proj (faceProj (faceMap y D p)) w, u) =
      faceFraming y D ξ F₀ T p (ν, w, u) := by
  rw [faceFraming_apply, faceFraming_apply, faceBaseFraming_proj]

theorem continuous_faceFraming : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n))
    (FaceProduct y) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ) =>
    faceFraming y D ξ F₀ T z.1.proj (z.1.2, z.2) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hproj : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n))
      (FaceProduct y) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ) => z.1.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_fst
  have hX := ((contMDiff_faceTilde y).continuous_tangentMap (by simp)).comp
    (continuous_fst (X := TangentBundle (manifoldModel (k + 1 + n)) (FaceProduct y))
      (Y := (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ)))
  have hS : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n))
      (FaceProduct y) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ) =>
      (show ℝ from faceS y z.1.proj z.1.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
      (((contMDiff_faceTauMap y).continuous_tangentMap (by simp)).comp continuous_fst))
  have hw : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n))
      (FaceProduct y) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ) =>
      T z.1.proj (ξ.bundle.proj (faceProj (faceMap y D z.1.proj)) z.2.1) :=
    (T.continuous.comp hproj).clm_apply ((ξ.bundle.proj.continuous.comp
      (faceProj.continuous.comp ((faceMap y D).continuous.comp hproj))).clm_apply
        (continuous_fst.comp continuous_snd))
  have hB := F₀.continuous.comp (hX.prodMk (hw.prodMk (continuous_snd.comp continuous_snd)))
  have hB' : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n))
      (FaceProduct y) × (Fin ξ.bundle.amb → ℝ) × (Fin 0 → ℝ) =>
      faceBaseFraming y D ξ F₀ T z.1.proj (z.1.2, z.2) := hB
  exact ((continuous_faceRot y).comp (hproj.prodMk
    ((continuous_fst.comp hB').prodMk hS))).prodMk (continuous_snd.comp hB')

end Framing

end Novikov.WallSurgery.Tori
