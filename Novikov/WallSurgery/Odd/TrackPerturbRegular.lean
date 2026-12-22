module

public import Novikov.WallSurgery.Odd.TrackPatch
public import Novikov.WallSurgery.Odd.TrackPerturb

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

theorem exists_isPatchRegular_parameter
    (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ)
    {ε r₀ : ℝ} (hr₀ : 0 < r₀) (hc1 : ∀ t ∈ Ioo (ε / 2) (1 - ε / 2), ∀ a : S, c (t, (a, 0)) = 1)
    (hKs : ∀ θ ∈ ball (0 : CubicParameter ι k A.N) r₀, ∀ i q,
      ContMDiffAt (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)))
        𝓘(ℝ, V) ∞ (fun y => A.retract (perturbation A G c y.1 i y.2)) (θ, q))
    (hsub : ∀ θ ∈ ball (0 : CubicParameter ι k A.N) r₀, ∀ i, ∀ t ∈ Ioo (ε / 2) (1 - ε / 2),
      ∀ a : S,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) A.retract
          (perturbation A G c θ i (t, (a, 0))) ∧
        Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) A.retract
          (perturbation A G c θ i (t, (a, 0)))))
    (T : Set S) [Countable T] (Z : Set Ω) [Countable Z] :
    ∃ θ ∈ ball (0 : CubicParameter ι k A.N) r₀,
      IsPatchRegular (m := 2) (r := 1) ε
          (fun i q => A.retract (perturbation A G c θ i q)) T Z (fun _ => 0) (fun _ => 1) ∧
        IsPatchRegular (m := 3) (r := 2) ε
          (fun i q => A.retract (perturbation A G c θ i q)) T Z (fun _ => 0) Fin.succ ∧
        IsPatchRegular (m := 4) (r := 2) ε
          (fun i q => A.retract (perturbation A G c θ i q)) T Z ![0, 2] ![1, 3] := by
  classical
  let K (θ : CubicParameter ι k A.N) (i : ι) (q : ℝ × (S × F₁)) : Ω :=
    A.retract (perturbation A G c θ i q)
  have wcore (θ) (i) (t : ℝ) (ht : t ∈ Ioo (ε / 2) (1 - ε / 2)) (a : S) :
      perturbation A G c θ i (t, (a, 0)) = A.e (G i (t, (a, 0))) + cubicEval i a θ := by
    rw [perturbation, hc1 t ht a, one_smul]
  let : MeasurableSpace (CubicParameter ι k A.N) := borel _
  have : BorelSpace (CubicParameter ι k A.N) := ⟨rfl⟩
  let μ : Measure (CubicParameter ι k A.N) := Measure.addHaar
  have patches {m r : ℕ} (p q : Fin r → Fin m) (hm : m ≤ 4) (hq : Injective q)
      (hpq : ∀ e e', p e ≠ q e') (hdim : 1 + m * k ≤ r * (2 * k + 1)) :
      ∀ᵐ θ ∂μ, θ ∈ ball (0 : CubicParameter ι k A.N) r₀ →
        IsPatchRegular ε (K θ) T Z p q := by
    have h : ∀ᵐ θ ∂μ, ∀ (x₀ : Fin m → ι × T) (z : Fin r → Z),
        θ ∈ ball (0 : CubicParameter ι k A.N) r₀ → ∀ u,
        IsPatchPoint ε (K θ) (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1))))
          (fun j => (z j).1) p q u →
        patchMap (K θ) (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1))))
          (fun j => (z j).1) p q u = 0 →
        Surjective (fderiv ℝ (patchMap (K θ)
          (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1)))) (fun j => (z j).1) p q) u) := by
      refine ae_all_iff.2 fun x₀ => ae_all_iff.2 fun z => ?_
      refine ae_surjective_patchMap μ A (fun i t a => A.e (G i (t, (a, 0))))
        (fun i a => cubicEval i a) K
        (ball 0 r₀) ε hKs (fun θ i t ht a => congrArg A.retract (wcore θ i t ht a))
        (fun θ hθ i t ht a => ?_) (fun x hx y => ?_) _ _ p q hq hpq hdim
      · rw [← wcore θ i t ht a]
        exact hsub θ hθ i t ht a
      · obtain ⟨s, hs⟩ := exists_cubic_interpolation hm x hx y
        exact ⟨s, fun l => (cubicEval_apply _ _ _).trans (hs l)⟩
    filter_upwards [h] with θ hθ hθB x₀ z u hu hz
    exact hθ x₀ z hθB u hu hz
  have p2 := patches (m := 2) (r := 1) (fun _ => 0) (fun _ => 1) (by omega)
    (fun a b _ => Subsingleton.elim a b) (fun _ _ => by decide) (by omega)
  have p3 := patches (m := 3) (r := 2) (fun _ => 0) Fin.succ (by omega) (Fin.succ_injective 2)
    (fun _ e => (Fin.succ_ne_zero e).symm) (by omega)
  have p4 := patches (m := 4) (r := 2) ![0, 2] ![1, 3] (by omega) (by decide) (by decide)
    (by omega)
  obtain ⟨θ, h, hθ⟩ := (Measure.dense_of_ae (p2.and (p3.and p4))).exists_mem_open
    (isOpen_ball (x := (0 : CubicParameter ι k A.N)) (ε := r₀)) ⟨0, mem_ball_self hr₀⟩
  exact ⟨θ, hθ, h.1 hθ, h.2.1 hθ, h.2.2 hθ⟩

end Novikov.WallSurgery.Odd
