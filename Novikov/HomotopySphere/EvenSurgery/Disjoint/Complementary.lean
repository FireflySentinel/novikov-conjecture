module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection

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

omit [IsManifold 𝓘(ℝ, EV) ∞ V] in
include e in
theorem exists_complement (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f)
    (y : HandleSphere (q + 3)) :
    ∃ A₀ : 𝔼 →L[ℝ] EV, Injective (A₀.coprod (sheetDerivative q (EV := EV) f y)) := by
  have hB : Injective (sheetDerivative q (EV := EV) f y) := by
    rw [sheetDerivative_eq_mfderiv q hf y]
    exact hf.injective_mfderiv y
  set B := sheetDerivative q (EV := EV) f y
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (B : 𝔼 →ₗ[ℝ] EV))
  have h1 : finrank ℝ C = finrank ℝ 𝔼 := by
    have h2 := Submodule.finrank_add_eq_of_isCompl hC
    have h3 : finrank ℝ (LinearMap.range (B : 𝔼 →ₗ[ℝ] EV)) = finrank ℝ 𝔼 :=
      LinearMap.finrank_range_of_inj hB
    have h4 : finrank ℝ (𝔼 × 𝔼) = finrank ℝ EV := e.toLinearEquiv.finrank_eq
    rw [finrank_prod] at h4
    omega
  let i : 𝔼 ≃ₗ[ℝ] C := LinearEquiv.ofFinrankEq _ _ h1.symm
  refine ⟨LinearMap.toContinuousLinearMap (C.subtype ∘ₗ (i : 𝔼 →ₗ[ℝ] C)),
    (injective_iff_map_eq_zero _).2 fun z hz => ?_⟩
  change (i z.1 : EV) + B z.2 = 0 at hz
  have h5 : (i z.1 : EV) = B (-z.2) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hz
  have h6 : (i z.1 : EV) = 0 :=
    Submodule.disjoint_def.1 hC.disjoint _ ⟨-z.2, h5.symm⟩ (i z.1).2
  have h7 : z.1 = 0 := i.map_eq_zero_iff.1 (Subtype.ext h6)
  have h8 : z.2 = 0 := hB (by
    rw [h6, zero_add] at hz
    rw [map_zero]
    exact hz)
  exact Prod.ext h7 h8

end Novikov.HomotopySphere.EvenSurgery
