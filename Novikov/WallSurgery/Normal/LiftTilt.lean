module

public import Novikov.WallSurgery.Normal.Complete

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Tilt

variable {k : ℕ}

local notation "𝔼" => (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)

def tiltD (D : ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] 𝔼) (ν : 𝔼) (a : ℝ) :
    ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] 𝔼 :=
  D.comp ((ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) ℝ).prod 0) +
    (ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) ℝ).smulRight ((1 - a) • D (0, 1) + a • ν)

theorem tiltD_apply (D : ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] 𝔼) (ν : 𝔼) (a : ℝ)
    (u : Fin (k + 1) → ℝ) (σ : ℝ) :
    tiltD D ν a (u, σ) = D (u, 0) + σ • ((1 - a) • D (0, 1) + a • ν) := rfl

theorem tiltD_zero (D : ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] 𝔼) (ν : 𝔼) : tiltD D ν 0 = D := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨u, σ⟩ := x
  rw [tiltD_apply, sub_zero, one_smul, zero_smul, add_zero, ← map_smul, ← map_add]
  refine congrArg D (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, zero_add]

theorem tiltD_one_apply (D : ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] 𝔼) (ν : 𝔼)
    (u : Fin (k + 1) → ℝ) (σ : ℝ) : tiltD D ν 1 (u, σ) = D (u, 0) + σ • ν := by
  rw [tiltD_apply, sub_self, zero_smul, zero_add, one_smul]

theorem bijective_tiltD {D : ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] 𝔼} (hD : Bijective D) {ν : 𝔼}
    {u₁ : Fin (k + 1) → ℝ} {σ₁ : ℝ} (h₁ : D (u₁, σ₁) = ν) (hσ₁ : 0 < σ₁) (a : unitInterval) :
    Bijective (tiltD D ν a) := by
  set κ : ℝ := (1 - (a : ℝ)) + (a : ℝ) * σ₁ with hκ
  have hκ0 : 0 < κ := by
    have h0 := a.2.1
    have h1 := a.2.2
    rcases eq_or_lt_of_le h1 with h | h
    · rw [hκ, h]
      simpa using hσ₁
    · have : 0 ≤ (a : ℝ) * σ₁ := mul_nonneg h0 hσ₁.le
      linarith
  have he : ∀ u σ, tiltD D ν a (u, σ) = D (u + (σ * (a : ℝ)) • u₁, σ * κ) := fun u σ => by
    have e₁ : (u + (σ * (a : ℝ)) • u₁, σ * κ) =
        (u, (0 : ℝ)) + σ • ((1 - (a : ℝ)) • ((0 : Fin (k + 1) → ℝ), (1 : ℝ)) +
          (a : ℝ) • (u₁, σ₁)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, smul_smul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hκ]
        ring
    rw [tiltD_apply, e₁, map_add, map_smul, map_add, map_smul, map_smul, h₁]
  refine ⟨fun x y e => ?_, fun y => ?_⟩
  · obtain ⟨u, σ⟩ := x
    obtain ⟨u', σ'⟩ := y
    rw [he, he] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hD.injective e)
    dsimp only at e₁ e₂
    have hs : σ = σ' := mul_right_cancel₀ hκ0.ne' e₂
    subst hs
    exact Prod.ext (add_right_cancel e₁) rfl
  · obtain ⟨⟨u, σ⟩, hu⟩ := hD.surjective y
    refine ⟨(u - (σ / κ * (a : ℝ)) • u₁, σ / κ), ?_⟩
    rw [he, sub_add_cancel, div_mul_cancel₀ _ hκ0.ne']
    exact hu

end Tilt

section TiltContinuity

variable {k : ℕ} {W : CompactManifold.{u} (cobordismModel (k + 1))} {Z : Type*} [TopologicalSpace Z]

theorem continuous_tiltD_family (p : Z → W)
    (D : Z → ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (ν : Z → (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (a σ : Z → ℝ)
    (u : Z → Fin (k + 1) → ℝ) (ha : Continuous a) (hσ : Continuous σ)
    (hfix : Continuous fun w => (⟨p w, D w (u w, 0)⟩ : TangentBundle (cobordismModel (k + 1)) W))
    (h01 : Continuous fun w => (⟨p w, D w (0, 1)⟩ : TangentBundle (cobordismModel (k + 1)) W))
    (hν : Continuous fun w => (⟨p w, ν w⟩ : TangentBundle (cobordismModel (k + 1)) W)) :
    Continuous fun w => (⟨p w, tiltD (D w) (ν w) (a w) (u w, σ w)⟩ :
      TangentBundle (cobordismModel (k + 1)) W) := by
  have h₃ := continuous_add_tangent (J := cobordismModel (k + 1))
    (continuous_smul_tangent (J := cobordismModel (k + 1)) h01 (c := fun w => 1 - a w)
      (continuous_const.sub ha))
    (continuous_smul_tangent (J := cobordismModel (k + 1)) hν (c := a) ha)
  exact continuous_add_tangent (J := cobordismModel (k + 1)) hfix
    (continuous_smul_tangent (J := cobordismModel (k + 1)) h₃ (c := σ) hσ)

end TiltContinuity

end Novikov.WallSurgery.Normal
