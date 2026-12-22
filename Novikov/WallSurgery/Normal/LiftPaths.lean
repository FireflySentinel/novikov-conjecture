module

public import Novikov.WallSurgery.Normal.LiftJoin
public import Novikov.WallSurgery.Normal.LiftTiltJoin

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Pieces

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m s j t : ℕ}
  {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {S : Surgery T V'}
  {c : RelativeCobordism V V' B}

theorem joined_normal (τ : SurgeryTrace T S c) {ψ : C(c.total, X)}
    (Gf : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t) (hsj : t + 1 ≤ s + j)
    {e0 : V × unitInterval → c.total}
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    (de0i : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 a))
    (ψ₀ : HandleSphere q → X) (hψ : ∀ z, ψ (e0 (T.toFun (z, 0), 0)) = ψ₀ z)
    (ν : HandleSphere q → (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hνc : Continuous fun z : HandleSphere q => (⟨e0 (T.toFun (z, 0), 0), ν z⟩ :
      TangentBundle (cobordismModel (k + 1)) c.total))
    (hsol : ∀ z : HandleSphere q, ∃ (u₁ : Fin (k + 1) → ℝ) (σ₁ : ℝ),
      collarD e0 (T.toFun (z, 0)) 0 (u₁, σ₁) = ν z ∧ 0 < σ₁)
    (L₀ : GermSection ψ₀ q m (k + 1) s j ξ)
    (hL₀ : ∀ z, L₀.1 z = liftGerm Gf hsj (e0 (T.toFun (z, 0), 0))
      (mixN (tubeNormal T.toFun z) (collarD e0 (T.toFun (z, 0)) 0) 1 0 0 1)) :
    ∃ (L₁ : GermSection ψ₀ q m (k + 1) s j ξ)
      (N : HandleSphere q → ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ)
        →L[ℝ] ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ),
      Joined L₀ L₁ ∧ (∀ z, L₁.1 z = liftGerm Gf hsj (e0 (T.toFun (z, 0), 0)) (N z)) ∧
      ∀ z a (ct : ℝ), N z (a, ct) =
        (collarD e0 (T.toFun (z, 0)) 0 ((tubeNormal T.toFun z a).1, 0) + ct • ν z,
          (tubeNormal T.toFun z a).2) := by
  have h00 : ((0 : unitInterval) : ℝ) < 1 := show (0 : ℝ) < 1 by norm_num
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : HandleSphere q → ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      ∀ z, D₀ z = collarD e0 (T.toFun (z, 0)) 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : HandleSphere q →
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (Fin (k + 1) → ℝ) × ℝ,
      ∀ z, A z = tubeNormal T.toFun z := ⟨_, fun _ => rfl⟩
  have hD₀b : ∀ z, Bijective (D₀ z) := fun z => by
    rw [hD₀]
    exact bijective_collarD (de0i _ (τ.mem_complement _ _ h00))
  have hAb : ∀ z, Bijective (A z) := fun z => by
    rw [hA]
    exact bijective_tubeNormal (isTubeImmersion_surgeryTube T) z
  have hAs : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → HandleSphere q), Continuous y → ∀ x,
      Continuous fun w => (A (y w) x).2 := by
    intro Z _ y hy x
    refine (continuous_surgeryNormal T hy x).2.congr fun w => ?_
    rw [hA]
  have hfix : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → HandleSphere q), Continuous y →
      ∀ (x : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (σ : Z → ℝ),
      Continuous σ → Continuous fun w => (⟨e0 (T.toFun (y w, 0), 0),
        D₀ (y w) ((A (y w) x).1, σ w)⟩ : TangentBundle (cobordismModel (k + 1)) c.total) := by
    intro Z _ y hy x σ hσ
    have h := continuous_collarNormal τ he0s hy (t := fun _ => 0) (fun _ => h00)
      continuous_const x hσ
    refine h.congr fun w => ?_
    rw [hD₀, hA]
  have h01 : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → HandleSphere q), Continuous y →
      Continuous fun w => (⟨e0 (T.toFun (y w, 0), 0), D₀ (y w) (0, 1)⟩ :
        TangentBundle (cobordismModel (k + 1)) c.total) := by
    intro Z _ y hy
    refine (hfix y hy 0 (fun _ => 1) continuous_const).congr fun w => ?_
    have h0 : (A (y w) 0).1 = 0 := by rw [map_zero, Prod.fst_zero]
    rw [h0]
  have hν : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → HandleSphere q), Continuous y →
      Continuous fun w => (⟨e0 (T.toFun (y w, 0), 0), ν (y w)⟩ :
        TangentBundle (cobordismModel (k + 1)) c.total) := fun y hy => hνc.comp hy
  have hsol' : ∀ z, ∃ (u₁ : Fin (k + 1) → ℝ) (σ₁ : ℝ), D₀ z (u₁, σ₁) = ν z ∧ 0 < σ₁ := fun z => by
    rw [hD₀]
    exact hsol z
  obtain ⟨L₁, N, hJ, hL₁, hN⟩ := joined_tilt Gf hsj (fun z => e0 (T.toFun (z, 0), 0)) ψ₀ hψ A hAb
    hAs D₀ hD₀b ν hsol' hfix h01 hν L₀ (fun z => by rw [hL₀, hA, hD₀])
  refine ⟨L₁, N, hJ, hL₁, fun z a ct => ?_⟩
  rw [hN, hD₀, hA]

end Pieces

end Novikov.WallSurgery.Normal
