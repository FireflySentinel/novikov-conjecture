module

public import Novikov.WallSurgery.Odd.TrackCubic
public import Novikov.SmoothCobordism.Whitney.Ambient

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

variable {k : ℕ} {ι : Type} [Fintype ι] {Ω : Type*} [TopologicalSpace Ω]
  [ChartedSpace (Fin (2 * k + 1) → ℝ) Ω] [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω]

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "V" => Fin (2 * k + 1) → ℝ

def perturbation (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ) (θ : CubicParameter ι k A.N) (i : ι) (q : ℝ × (S × F₁)) :
    EuclideanSpace ℝ (Fin A.N) :=
  A.e (G i q) + c q • cubicEval i q.2.1 θ

omit [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω] in
theorem perturbation_zero (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ) (i : ι) (q : ℝ × (S × F₁)) :
    perturbation A G c 0 i q = A.e (G i q) := by
  simp [perturbation]

omit [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω] in
theorem perturbation_of_eq_zero (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ) (θ : CubicParameter ι k A.N) (i : ι) (q : ℝ × (S × F₁))
    (h : c q = 0) : perturbation A G c θ i q = A.e (G i q) := by
  simp [perturbation, h]

omit [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω] in
theorem contMDiff_perturbation (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ (G i))
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ) ∞ c) (i : ι) :
    ContMDiff (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
      fun y : CubicParameter ι k A.N × (ℝ × (S × F₁)) => perturbation A G c y.1 i y.2 := by
  have h₁ : ContMDiff (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
      fun y : CubicParameter ι k A.N × (ℝ × (S × F₁)) => A.e (G i y.2) :=
    (A.contMDiff.comp (hG i)).comp contMDiff_snd
  have h₃ : ContMDiff (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
      fun y : CubicParameter ι k A.N × (ℝ × (S × F₁)) => cubicEval i y.2.2.1 y.1 := by
    have e : (fun y : CubicParameter ι k A.N × (ℝ × (S × F₁)) => cubicEval i y.2.2.1 y.1) =
        fun y => ∑ j, cubicMonomial y.2.2.1 j • y.1 i j :=
      funext fun y => cubicEval_apply _ _ _
    rw [e]
    refine contMDiff_finsetSum fun j _ => ?_
    have hp : ContDiff ℝ ∞ fun θ : CubicParameter ι k A.N => θ i j :=
      contDiff_pi.1 (contDiff_pi.1 contDiff_id i) j
    exact ((contMDiff_cubicMonomial j).comp
      (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))).smul
        (hp.contMDiff.comp contMDiff_fst)
  exact h₁.add ((hc.comp contMDiff_snd).smul h₃)

end Novikov.WallSurgery.Odd
