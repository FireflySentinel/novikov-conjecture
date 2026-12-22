module

public import Novikov.WallSurgery.Normal.LiftJoin
public import Novikov.WallSurgery.Normal.LiftTilt

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Joined

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m s j t : ℕ}
  {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {ψ : C(c.total, X)}

local notation "𝔸" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))

theorem joined_tilt (Gf : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t)
    (hsj : t + 1 ≤ s + j) {S₀ : Type} [TopologicalSpace S₀] (p : S₀ → c.total) (ψ₀ : S₀ → X)
    (hψ : ∀ z, ψ (p z) = ψ₀ z) (A : S₀ → 𝔸 →L[ℝ] (Fin (k + 1) → ℝ) × ℝ)
    (hAb : ∀ z, Bijective (A z))
    (hAs : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → S₀), Continuous y → ∀ x,
      Continuous fun w => (A (y w) x).2)
    (D : S₀ → ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hDb : ∀ z, Bijective (D z)) (ν : S₀ → (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hsol : ∀ z, ∃ (u₁ : Fin (k + 1) → ℝ) (σ₁ : ℝ), D z (u₁, σ₁) = ν z ∧ 0 < σ₁)
    (hfix : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → S₀), Continuous y → ∀ (x : 𝔸)
      (σ : Z → ℝ), Continuous σ → Continuous fun w =>
        (⟨p (y w), D (y w) ((A (y w) x).1, σ w)⟩ : TangentBundle (cobordismModel (k + 1)) c.total))
    (h01 : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → S₀), Continuous y → Continuous fun w =>
      (⟨p (y w), D (y w) (0, 1)⟩ : TangentBundle (cobordismModel (k + 1)) c.total))
    (hνc : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → S₀), Continuous y → Continuous fun w =>
      (⟨p (y w), ν (y w)⟩ : TangentBundle (cobordismModel (k + 1)) c.total))
    (L₀ : GermSection ψ₀ q m (k + 1) s j ξ)
    (hL₀ : ∀ z, L₀.1 z = liftGerm Gf hsj (p z) (mixN (A z) (D z) 1 0 0 1)) :
    ∃ (L₁ : GermSection ψ₀ q m (k + 1) s j ξ)
      (N : S₀ → (𝔸 × ℝ) →L[ℝ] ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ),
      Joined L₀ L₁ ∧ (∀ z, L₁.1 z = liftGerm Gf hsj (p z) (N z)) ∧
      ∀ z a (ct : ℝ), N z (a, ct) = (D z ((A z a).1, 0) + ct • ν z, (A z a).2) := by
  obtain ⟨N, hN⟩ : ∃ N : unitInterval → S₀ →
      (𝔸 × ℝ) →L[ℝ] ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ,
      ∀ a z, N a z = mixN (A z) (tiltD (D z) (ν z) (a : ℝ)) 1 0 0 1 := ⟨_, fun _ _ => rfl⟩
  have hNb : ∀ a z, Bijective (N a z) := fun a z => by
    obtain ⟨u₁, σ₁, h₁, hσ₁⟩ := hsol z
    rw [hN]
    exact bijective_mixN (hAb z) (bijective_tiltD (hDb z) h₁ hσ₁ a) (by norm_num)
  have h₁ : ∀ {Z : Type} [TopologicalSpace Z] (a : Z → unitInterval) (y : Z → S₀),
      Continuous a → Continuous y → ∀ x : 𝔸 × ℝ, Continuous fun w =>
        (⟨p (y w), (N (a w) (y w) x).1⟩ : TangentBundle (cobordismModel (k + 1)) c.total) := by
    intro Z _ a y ha hy x
    have h := continuous_tiltD_family (fun w => p (y w)) (fun w => D (y w)) (fun w => ν (y w))
      (fun w => (a w : ℝ)) (fun w => 1 * x.2 + 0 * (A (y w) x.1).2) (fun w => (A (y w) x.1).1)
      (continuous_subtype_val.comp ha) (continuous_const.add (continuous_const.mul (hAs y hy x.1)))
      (hfix y hy x.1 (fun _ => 0) continuous_const) (h01 y hy) (hνc y hy)
    refine h.congr fun w => ?_
    rw [hN]
    rfl
  have h₂ : ∀ {Z : Type} [TopologicalSpace Z] (a : Z → unitInterval) (y : Z → S₀),
      Continuous y → ∀ x : 𝔸 × ℝ, Continuous fun w => (N (a w) (y w) x).2 := by
    intro Z _ a y hy x
    have h : Continuous fun w => 0 * x.2 + 1 * (A (y w) x.1).2 :=
      continuous_const.add (continuous_const.mul (hAs y hy x.1))
    refine h.congr fun w => ?_
    rw [hN]
    rfl
  obtain ⟨L₁, hL₁⟩ := exists_germSection_of Gf hsj p ψ₀ hψ (N 1) (hNb 1)
    (fun x => h₁ (fun _ => 1) (fun z => z) continuous_const continuous_id x)
    fun x => h₂ (fun _ => 1) (fun z => z) continuous_id x
  refine ⟨L₁, N 1, ?_, hL₁, fun z a ct => ?_⟩
  · refine joined_of_normals Gf hsj p ψ₀ hψ N hNb
      (fun x => h₁ (fun w : unitInterval × S₀ => w.1) (fun w => w.2) continuous_fst
        continuous_snd x)
      (fun x => h₂ (fun w : unitInterval × S₀ => w.1) (fun w => w.2) continuous_snd x)
      L₀ L₁ (fun z => ?_) hL₁
    rw [hL₀, hN, Set.Icc.coe_zero, tiltD_zero]
  · rw [hN, mixN_apply]
    refine Prod.ext ?_ (by ring)
    rw [Set.Icc.coe_one, tiltD_one_apply]
    have e₁ : 1 * ct + 0 * (A z a).2 = ct := by ring
    rw [e₁]

end Joined

end Novikov.WallSurgery.Normal
