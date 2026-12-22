module

public import Novikov.WallSurgery.Tori.Normal.DoubleChart

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)

variable {k n r m K : ℕ} {y : StructureRep k n}

theorem continuousOn_tangent_lift {Z : Type*} [TopologicalSpace Z] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ (Fin (k + n) → ℝ) H) [ChartedSpace H Z]
    [IsManifold I ∞ Z] {W : Set (Fin (k + n) → ℝ)} (Wo : IsOpen W)
    {χ : (Fin (k + n) → ℝ) → Z} (hχ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) I ∞ χ W)
    (v : Fin (k + n) → ℝ) :
    ContinuousOn (fun z => (⟨χ z, mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) I χ z v⟩ :
      TangentBundle I Z)) W := by
  have t := hχ.continuousOn_tangentMapWithin (by simp) Wo.uniqueMDiffOn
  have s : Continuous fun z : Fin (k + n) → ℝ =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (k + n) → ℝ)).symm (z, v) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (k + n) → ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  refine (t.comp s.continuousOn fun z hz => hz).congr fun z hz => ?_
  change _ = (⟨χ z, mfderivWithin 𝓘(ℝ, Fin (k + n) → ℝ) I χ W z v⟩ : TangentBundle I Z)
  rw [mfderivWithin_of_isOpen Wo hz]

namespace NormalFraming

variable (F : NormalFraming y r m K)

def chartFrame (χ : (Fin (k + n) → ℝ) → y.manifold) (v : Fin (k + n) → ℝ) (w : Fin r → ℝ)
    (z : Fin (k + n) → ℝ) : Fin m → ℝ :=
  F.twistAmbient 1 (discVec y (χ z))
    (F.D (χ z) (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) χ z v, w))

theorem continuousOn_chartD {W : Set (Fin (k + n) → ℝ)} (Wo : IsOpen W)
    {χ : (Fin (k + n) → ℝ) → y.manifold}
    (hχ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) ∞ χ W)
    (v : Fin (k + n) → ℝ) (w : Fin r → ℝ) :
    ContinuousOn (fun z => F.D (χ z)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) χ z v, w)) W := by
  have T : ContinuousOn (fun z => (⟨χ z,
      mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) χ z v⟩ :
        TangentBundle (manifoldModel (k + n)) y.manifold)) W :=
    continuousOn_tangent_lift (manifoldModel (k + n)) Wo hχ v
  have P : ContinuousOn (fun z => ((⟨χ z,
      mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) χ z v⟩ :
        TangentBundle (manifoldModel (k + n)) y.manifold), w)) W :=
    T.prodMk continuousOn_const
  exact Continuous.comp_continuousOn
    (g := fun p : TangentBundle (manifoldModel (k + n)) y.manifold × (Fin r → ℝ) =>
      F.D p.1.proj (p.1.2, p.2)) F.continuous_D P

theorem continuousOn_chartFrame {W : Set (Fin (k + n) → ℝ)} (Wo : IsOpen W)
    {χ : (Fin (k + n) → ℝ) → y.manifold}
    (hχ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) ∞ χ W)
    (v : Fin (k + n) → ℝ) (w : Fin r → ℝ) : ContinuousOn (F.chartFrame χ v w) W := by
  have D := F.continuousOn_chartD Wo hχ v w
  have d : ContinuousOn (fun z => discVec y (χ z)) W :=
    (continuous_discVec y).comp_continuousOn hχ.continuousOn
  have L : ContinuousOn (fun z => F.twistMatrix 1 (discVec y (χ z))) W :=
    Continuous.comp_continuousOn
      (g := fun p : ℝ × EuclideanSpace ℝ (Fin k) => F.twistMatrix p.1 p.2)
      (f := fun z => ((1 : ℝ), discVec y (χ z))) F.continuous_twistMatrix
      (continuousOn_const.prodMk d)
  have M : Continuous fun p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) => p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have c : ContinuousOn (fun z => F.twistMatrix 1 (discVec y (χ z)) *ᵥ F.D (χ z)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) χ z v, w)) W :=
    M.comp_continuousOn (L.prodMk D)
  refine c.congr fun z _ => ?_
  unfold chartFrame
  exact (F.twistMatrix_mulVec _ _ _).symm

theorem coreFrame_chart (χ : (Fin (k + n) → ℝ) → CoreInterior y) (z : Fin (k + n) → ℝ)
    (hχ : MDifferentiableAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z)
    (v : Fin (k + n) → ℝ) (w : Fin r → ℝ) :
    F.coreFrame (χ z) (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v, w) =
      F.chartFrame (ManifoldInterior.val ∘ χ) v w z := by
  have c := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + n) → ℝ)) z
    ((ManifoldInterior.contMDiff_val (χ z)).mdifferentiableAt (by simp)) hχ
  have e : coreVal (χ z) (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v) =
      mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) (ManifoldInterior.val ∘ χ) z v :=
    (DFunLike.congr_fun c v).symm
  refine (F.coreFrame_apply _ _ _).trans ?_
  rw [e]
  rfl

end NormalFraming

end Novikov.WallSurgery.Tori
