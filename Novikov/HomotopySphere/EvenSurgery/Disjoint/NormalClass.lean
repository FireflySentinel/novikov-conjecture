module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.DegreeSum
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Complementary

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (q + 2))) ≃L[ℝ] EV)
  {Y : Type u} [TopologicalSpace Y] {ι : C(V, Y)} {f : HandleSphere (q + 3) → V}

theorem exists_normalClass (hι : IsOpenEmbedding ι)
    (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f) (y : HandleSphere (q + 3)) :
    ∃ d : Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2), ∀ A : 𝔼 →L[ℝ] EV,
      Injective (A.coprod (sheetDerivative q (EV := EV) f y)) →
        IsDiscClass q ι f y A (frameSign q e A (sheetDerivative q (EV := EV) f y) • d) := by
  obtain ⟨A₀, hA₀⟩ := exists_complement q e hf y
  obtain ⟨a₀, ha₀⟩ := exists_isDiscClass q ι hf hι y A₀ hA₀
  refine ⟨frameSign q e A₀ (sheetDerivative q (EV := EV) f y) • a₀, fun A hA => ?_⟩
  obtain ⟨a, ha⟩ := exists_isDiscClass q ι hf hι y A hA
  have h := frameSign_smul_eq q e hι hf y A₀ A hA₀ hA a₀ a ha₀ ha
  rw [← h, smul_smul, frameSign_mul_self q e A _ (frameDet_ne_zero_of_injective q e A _ hA),
    one_smul]
  exact ha

end Novikov.HomotopySphere.EvenSurgery
