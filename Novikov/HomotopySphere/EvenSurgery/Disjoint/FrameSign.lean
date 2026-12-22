module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Reflection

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

local notation "ℙ" => Fin (q + 2) → ℝ

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (q + 2))) ≃L[ℝ] EV)
  {Y : Type u} [TopologicalSpace Y] {ι : C(V, Y)} {f : HandleSphere (q + 3) → V}

def frameSign (A B : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EV) : ℤ :=
  (SignType.sign (LinearMap.det ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ
    (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼))) : ℤ)

omit [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem injective_of_frameDet_ne_zero (A B : 𝔼 →L[ℝ] EV)
    (h : LinearMap.det ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) ≠ 0) :
    Injective (A.coprod B) := by
  have hb : Bijective ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) := by
    have hu := (LinearMap.isUnit_iff_isUnit_det _).2 h.isUnit
    exact (Module.End.isUnit_iff _).1 hu
  intro a b hab
  have h' : e a = e b := hb.injective (by
    change (A.coprod B) (e.symm (e a)) = (A.coprod B) (e.symm (e b))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hab)
  exact e.injective h'

omit [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem frameDet_ne_zero_of_injective (A B : 𝔼 →L[ℝ] EV) (h : Injective (A.coprod B)) :
    LinearMap.det ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) ≠ 0 := by
  have hi : Injective ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) :=
    h.comp e.symm.injective
  have hu := (Module.End.isUnit_iff _).2 ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

omit [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EV] in
theorem frameSign_mul_self (A B : 𝔼 →L[ℝ] EV)
    (h : LinearMap.det ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) ≠ 0) :
    frameSign q e A B * frameSign q e A B = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [frameSign, sign_neg h]
    rfl
  · rw [frameSign, sign_pos h]
    rfl

theorem det_block (M N : 𝔼 →ₗ[ℝ] 𝔼) :
    LinearMap.det ((M ∘ₗ LinearMap.fst ℝ 𝔼 𝔼).prod
      (N ∘ₗ LinearMap.fst ℝ 𝔼 𝔼 + LinearMap.snd ℝ 𝔼 𝔼)) = LinearMap.det M := by
  set b := finBasis ℝ 𝔼
  rw [← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix (b.prod b) (b.prod b)
      ((M ∘ₗ LinearMap.fst ℝ 𝔼 𝔼).prod
        (N ∘ₗ LinearMap.fst ℝ 𝔼 𝔼 + LinearMap.snd ℝ 𝔼 𝔼)) =
      Matrix.fromBlocks (LinearMap.toMatrix b b M) 0 (LinearMap.toMatrix b b N) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

end Novikov.HomotopySphere.EvenSurgery
