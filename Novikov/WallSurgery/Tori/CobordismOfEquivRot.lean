module

public import Novikov.WallSurgery.Tori.CobordismOfEquivFrame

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

def faceY (p : FaceProduct y) :
    (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + n))
    (fun q : FaceProduct y => (q.val y).1) p

def faceS (p : FaceProduct y) : (Fin (k + 1 + n) → ℝ) →L[ℝ] ℝ :=
  mfderiv (manifoldModel (k + 1 + n)) 𝓘(ℝ) (fun q : FaceProduct y => (q.val y).2) p

theorem contMDiff_faceTilde : ContMDiff (manifoldModel (k + 1 + n)) (manifoldModel (k + n)) ∞
    (fun q : FaceProduct y => (q.val y).1) :=
  contMDiff_fst.comp (contMDiff_faceProduct_val y)

theorem contMDiff_faceTauMap : ContMDiff (manifoldModel (k + 1 + n)) 𝓘(ℝ) ∞
    (fun q : FaceProduct y => (q.val y).2) :=
  contMDiff_snd.comp (contMDiff_faceProduct_val y)

theorem mfderiv_faceVal (p : FaceProduct y) (ν : Fin (k + 1 + n) → ℝ) :
    mfderiv (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
      (FaceProduct.val y) p ν = (faceY y p ν, faceS y p ν) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h := mfderiv_prodMk ((contMDiff_faceTilde y).mdifferentiableAt hne (x := p))
    ((contMDiff_faceTauMap y).mdifferentiableAt hne (x := p))
  exact DFunLike.congr_fun h ν

def faceRot (p : FaceProduct y) :
    ((Fin (k + n) → ℝ) × ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  (appendStab (k + 1) n).toContinuousLinearMap.comp
    (((faceFrame y p).comp
      (((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin n → ℝ)).comp
        ((appendStab k n).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ _ _))).prod (ContinuousLinearMap.snd ℝ _ _))).prod
      ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin n → ℝ)).comp
        ((appendStab k n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _))))

theorem faceRot_apply (p : FaceProduct y) (z : Fin (k + n) → ℝ) (δ : ℝ) :
    faceRot y p (z, δ) = appendStab (k + 1) n
      (faceFrame y p (((appendStab k n).symm z).1, δ), ((appendStab k n).symm z).2) :=
  rfl

theorem injective_faceRot (p : FaceProduct y) : Injective (faceRot (k := k) y p) := by
  rintro ⟨z, δ⟩ ⟨z', δ'⟩ h
  rw [faceRot_apply, faceRot_apply] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((appendStab (k + 1) n).injective h)
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (injective_faceFrame y p h1)
  exact Prod.ext ((appendStab k n).symm.injective (Prod.ext h3 h2)) h4

theorem surjective_faceRot (p : FaceProduct y) : Surjective (faceRot (k := k) y p) := by
  have h : Module.finrank ℝ ((Fin (k + n) → ℝ) × ℝ) =
      Module.finrank ℝ (Fin (k + 1 + n) → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_self]
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (faceRot y p).toLinearMap) h).1 (injective_faceRot y p)

theorem continuous_faceRot :
    Continuous fun z : FaceProduct y × ((Fin (k + n) → ℝ) × ℝ) => faceRot y z.1 z.2 := by
  have hs : Continuous fun z : FaceProduct y × ((Fin (k + n) → ℝ) × ℝ) =>
      (appendStab k n).symm z.2.1 :=
    (appendStab k n).symm.continuous.comp (continuous_fst.comp continuous_snd)
  exact (appendStab (k + 1) n).continuous.comp (((continuous_faceFrame y).comp
    (continuous_fst.prodMk ((continuous_fst.comp hs).prodMk
      (continuous_snd.comp continuous_snd)))).prodMk (continuous_snd.comp hs))

end Novikov.WallSurgery.Tori
