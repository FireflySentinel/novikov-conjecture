module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.SameSign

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

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem isDiscClass_reflect (y : HandleSphere (q + 3)) (A : 𝔼 →L[ℝ] EV)
    (a : Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2)) (ha : IsDiscClass q ι f y A a) :
    IsDiscClass q ι f y (A.comp (reflectSphere q)) (-a) := by
  obtain ⟨δ, hδ, h⟩ := ha
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  obtain ⟨hc, hm, hcl⟩ := h ε hε
  set r : C(ℙ, ℙ) := ⟨reflectCoordinate q, (reflectCoordinate q).continuous⟩ with hr
  have e : modelDisc q ι f y ε (A.comp (reflectSphere q)) 0 = modelDisc q ι f y ε A 0 ∘ r := by
    funext v
    change ι ((chartAt EV (f y)).symm (chartSheet q (EV := EV) f y 0 +
      A (reflectSphere q (shrink q ε v)))) = _
    rw [shrink_reflectCoordinate]
    rfl
  rw [e]
  refine ⟨hc.comp r.continuous, hm.comp (punctureMap_reflectCoordinate q), ?_⟩
  have h₁ := discClass_comp q (range (ι ∘ f))ᶜ ⟨modelDisc q ι f y ε A 0, hc⟩ hm r
    (punctureMap_reflectCoordinate q)
  change discClass q (range (ι ∘ f))ᶜ (modelDisc q ι f y ε A 0 ∘ r) =
    localDegree r (punctureMap_reflectCoordinate q) •
      discClass q (range (ι ∘ f))ᶜ (modelDisc q ι f y ε A 0) at h₁
  rw [h₁, localDegree_reflectCoordinate, neg_one_smul, hcl]

omit [FiniteDimensional ℝ EV] in
theorem frameSign_reflect (A B : 𝔼 →L[ℝ] EV) :
    frameSign q e (A.comp (reflectSphere q)) B = -frameSign q e A B := by
  set T : (𝔼 × 𝔼) →ₗ[ℝ] (𝔼 × 𝔼) :=
    (reflectSphere q : 𝔼 →ₗ[ℝ] 𝔼).prodMap LinearMap.id with hT
  have hcomp : ((A.comp (reflectSphere q)).coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ
        (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼) =
      ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) ∘ₗ
        ((e.toLinearEquiv : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ T ∘ₗ (e.toLinearEquiv.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) := by
    refine LinearMap.ext fun w => ?_
    change A (reflectSphere q (e.symm w).1) + B (e.symm w).2 =
      (A.coprod B) (e.symm (e (T (e.symm w))))
    rw [e.symm_apply_apply]
    rfl
  rw [frameSign, frameSign, hcomp, LinearMap.det_comp, LinearMap.det_conj, hT,
    LinearMap.det_prodMap, det_reflectSphere, LinearMap.det_id, mul_one, sign_mul,
    sign_neg (by norm_num : (-1 : ℝ) < 0), mul_neg, mul_one]
  exact SignType.coe_neg _

theorem frameSign_smul_eq (hι : IsOpenEmbedding ι)
    (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f) (y : HandleSphere (q + 3))
    (A A' : 𝔼 →L[ℝ] EV) (hA : Injective (A.coprod (sheetDerivative q (EV := EV) f y)))
    (hA' : Injective (A'.coprod (sheetDerivative q (EV := EV) f y)))
    (a a' : Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2)) (ha : IsDiscClass q ι f y A a)
    (ha' : IsDiscClass q ι f y A' a') :
    frameSign q e A' (sheetDerivative q (EV := EV) f y) • a' =
      frameSign q e A (sheetDerivative q (EV := EV) f y) • a := by
  set B := sheetDerivative q (EV := EV) f y with hB
  have h₀ := frameDet_ne_zero_of_injective q e A B hA
  have h₁ := frameDet_ne_zero_of_injective q e A' B hA'
  have key : frameSign q e A' B = frameSign q e A B ∨ frameSign q e A' B = -frameSign q e A B := by
    rcases lt_or_gt_of_ne h₀ with h | h <;> rcases lt_or_gt_of_ne h₁ with h' | h'
    · exact Or.inl (by rw [frameSign, frameSign, sign_neg h, sign_neg h'])
    · exact Or.inr (by rw [frameSign, frameSign, sign_neg h, sign_pos h']; rfl)
    · exact Or.inr (by rw [frameSign, frameSign, sign_pos h, sign_neg h']; rfl)
    · exact Or.inl (by rw [frameSign, frameSign, sign_pos h, sign_pos h'])
  rcases key with h | h
  · rw [h, eq_of_frameSign_eq q e hι hf y A A' hA hA' h.symm a a' ha ha']
  · have hR : Injective ((A.comp (reflectSphere q)).coprod B) := by
      refine injective_of_frameDet_ne_zero q e _ _ fun h0 => ?_
      have h2 := frameSign_reflect q e A B
      rw [frameSign, h0, sign_zero] at h2
      have h3 := frameSign_mul_self q e A B h₀
      have h4 : frameSign q e A B = 0 := neg_eq_zero.1 h2.symm
      rw [h4, mul_zero] at h3
      exact zero_ne_one h3
    have e' := eq_of_frameSign_eq q e hι hf y (A.comp (reflectSphere q)) A' hR hA'
      (by rw [frameSign_reflect, ← h]) (-a) a' (isDiscClass_reflect q y A a ha) ha'
    rw [h, ← e', neg_smul_neg]

end Novikov.HomotopySphere.EvenSurgery
