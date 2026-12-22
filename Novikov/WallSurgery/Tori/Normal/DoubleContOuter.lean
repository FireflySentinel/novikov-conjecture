module

public import Novikov.WallSurgery.Tori.Normal.DoubleChart
public import Novikov.WallSurgery.Tori.Normal.DoubleLemmas

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)

variable {k n r m K : ℕ} {y : StructureRep k n}

namespace NormalFraming

variable (F : NormalFraming y r m K)

def chartOuter (χ : (Fin (k + n) → ℝ) → SphereProduct k n) (v : Fin (k + n) → ℝ)
    (w : Fin r → ℝ) (z : Fin (k + n) → ℝ) : Fin m → ℝ :=
  F.J (twistLinear F.extra (sphereAmbient (χ z))
    ((sphereDeriv (χ z) (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v),
      torusDeriv (χ z) (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v)), w))

theorem continuousOn_chartOuter {W : Set (Fin (k + n) → ℝ)} (Wo : IsOpen W)
    {χ : (Fin (k + n) → ℝ) → SphereProduct k n}
    (hχ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ χ W)
    (v : Fin (k + n) → ℝ) (w : Fin r → ℝ) : ContinuousOn (F.chartOuter χ v w) W := by
  have p : ContinuousOn (fun z => sphereAmbient (χ z)) W :=
    (contMDiff_sphereAmbient (k := k) (n := n)).continuous.comp_continuousOn hχ.continuousOn
  have s := continuousOn_sphereDeriv Wo hχ v
  have t := continuousOn_torusDeriv Wo hχ v
  have q := continuous_twistLinear F.extra p s t (continuousOn_const (c := w))
  exact F.J.continuous.comp_continuousOn q

theorem outerFrame_chart (χ : (Fin (k + n) → ℝ) → outerSet k n) (z : Fin (k + n) → ℝ)
    (hχ : MDifferentiableAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z)
    (v : Fin (k + n) → ℝ) (w : Fin r → ℝ) :
    F.outerFrame (χ z) (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v, w) =
      F.chartOuter (fun z' => (χ z').1) v w z := by
  have c := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + n) → ℝ)) z
    (((contMDiff_subtype_val (I := 𝓘(ℝ, Fin (k + n) → ℝ)) (n := ∞)
      (U := outerSet k n)) (χ z)).mdifferentiableAt (by simp)) hχ
  have e : outerVal (χ z) (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v) =
      mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) (fun z' => (χ z').1) z v :=
    (DFunLike.congr_fun c v).symm
  refine (F.outerFrame_apply _ _ _).trans ?_
  rw [e]
  rfl

end NormalFraming

end Novikov.WallSurgery.Tori
