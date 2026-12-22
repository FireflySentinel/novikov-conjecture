module

public import Novikov.WallSurgery.Normal.LiftDisc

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

theorem exists_germSection_of {ψ : C(c.total, X)} (Gf : StableFraming (cobordismModel (k + 1))
      (ξ.pullback ψ) t) (hsj : t + 1 ≤ s + j)
    {S₀ : Type*} [TopologicalSpace S₀] (p : S₀ → c.total) (ψ₀ : S₀ → X) (hψ : ∀ z, ψ (p z) = ψ₀ z)
    (N : S₀ → ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ)
    (hNb : ∀ z, Bijective (N z))
    (h₁ : ∀ x, Continuous fun z =>
      (⟨p z, (N z x).1⟩ : TangentBundle (cobordismModel (k + 1)) c.total))
    (h₂ : ∀ x, Continuous fun z => (N z x).2) :
    ∃ L : GermSection ψ₀ q m (k + 1) s j ξ, ∀ z, L.1 z = liftGerm Gf hsj (p z) (N z) := by
  refine ⟨⟨⟨fun z => liftGerm (q := q) (m := m) (s := s) (j := j) Gf hsj (p z) (N z), ?_⟩,
    fun z => ?_⟩, fun _ => rfl⟩
  · exact continuous_liftGerm (p := p) (N := N) Gf hsj h₁ h₂
  · rw [← hψ]
    exact isGoodGerm_liftGerm Gf hsj _ (hNb z)

theorem joined_of_normals {ψ : C(c.total, X)} (Gf : StableFraming (cobordismModel (k + 1))
      (ξ.pullback ψ) t) (hsj : t + 1 ≤ s + j)
    {S₀ : Type*} [TopologicalSpace S₀] (p : S₀ → c.total) (ψ₀ : S₀ → X) (hψ : ∀ z, ψ (p z) = ψ₀ z)
    (N : unitInterval → S₀ → ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ)
      →L[ℝ] ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ)
    (hNb : ∀ a z, Bijective (N a z))
    (h₁ : ∀ x, Continuous fun w : unitInterval × S₀ =>
      (⟨p w.2, (N w.1 w.2 x).1⟩ : TangentBundle (cobordismModel (k + 1)) c.total))
    (h₂ : ∀ x, Continuous fun w : unitInterval × S₀ => (N w.1 w.2 x).2)
    (L₀ L₁ : GermSection ψ₀ q m (k + 1) s j ξ)
    (hL₀ : ∀ z, L₀.1 z = liftGerm Gf hsj (p z) (N 0 z))
    (hL₁ : ∀ z, L₁.1 z = liftGerm Gf hsj (p z) (N 1 z)) : Joined L₀ L₁ := by
  have hp : Continuous p := by
    have h := (FiberBundle.continuous_proj _ _).comp (h₁ 0)
    rcases isEmpty_or_nonempty S₀ with hS | hS
    · exact continuous_of_discreteTopology
    · exact h.comp (continuous_const.prodMk continuous_id :
        Continuous fun z : S₀ => ((0 : unitInterval), z))
  refine joined_germSection (fun a z => liftGerm (q := q) (m := m) (s := s) (j := j) Gf hsj (p z)
    (N a z)) ?_ (fun a z => ?_) (fun z => (hL₀ z).symm) fun z => (hL₁ z).symm
  · exact continuous_liftGerm (p := fun w : unitInterval × S₀ => p w.2)
      (N := fun w => N w.1 w.2) Gf hsj h₁ h₂
  · rw [← hψ]
    exact isGoodGerm_liftGerm Gf hsj _ (hNb a z)

theorem joined_rotate (τ : SurgeryTrace T S c) {ψ : C(c.total, X)}
    (Gf : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t) (hsj : t + 1 ≤ s + j)
    {e0 : V × unitInterval → c.total}
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    (de0i : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 a))
    (ψ₀ : HandleSphere q → X) (hψ : ∀ z, ψ (e0 (T.toFun (z, 0), 0)) = ψ₀ z)
    (L₀ L₁ : GermSection ψ₀ q m (k + 1) s j ξ)
    (hL₀ : ∀ z, L₀.1 z = liftGerm Gf hsj (e0 (T.toFun (z, 0), 0))
      (mixN (tubeNormal T.toFun z) (collarD e0 (T.toFun (z, 0)) 0) 0 (-1) 1 0))
    (hL₁ : ∀ z, L₁.1 z = liftGerm Gf hsj (e0 (T.toFun (z, 0), 0))
      (mixN (tubeNormal T.toFun z) (collarD e0 (T.toFun (z, 0)) 0) 1 0 0 1)) :
    Joined L₀ L₁ := by
  have h00 : ((0 : unitInterval) : ℝ) < 1 := show (0 : ℝ) < 1 by norm_num
  set A : HandleSphere q → (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (Fin (k + 1) → ℝ) × ℝ := fun z => tubeNormal T.toFun z with hA
  set θ : unitInterval → ℝ := fun a => (1 - (a : ℝ)) * (Real.pi / 2) with hθ'
  have hθc : Continuous θ := (continuous_const.sub continuous_subtype_val).mul continuous_const
  have hθ0 : θ 0 = Real.pi / 2 := by
    change (1 - ((0 : unitInterval) : ℝ)) * (Real.pi / 2) = _
    rw [Set.Icc.coe_zero, sub_zero, one_mul]
  have hθ1 : θ 1 = 0 := by
    change (1 - ((1 : unitInterval) : ℝ)) * (Real.pi / 2) = _
    rw [Set.Icc.coe_one, sub_self, zero_mul]
  have hsnd : ∀ x : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)),
      Continuous fun p : unitInterval × HandleSphere q => (A p.2 x).2 := fun x =>
    (continuous_surgeryNormal T (y := fun p : unitInterval × HandleSphere q => p.2)
      continuous_snd x).2
  refine joined_of_normals Gf hsj (fun z => e0 (T.toFun (z, 0), 0)) ψ₀ hψ
    (fun a z => mixN (A z) (collarD e0 (T.toFun (z, 0)) 0) (Real.cos (θ a)) (-Real.sin (θ a))
      (Real.sin (θ a)) (Real.cos (θ a))) (fun a z => ?_) (fun x => ?_) (fun x => ?_) L₀ L₁
    (fun z => ?_) fun z => ?_
  · refine bijective_mixN (bijective_tubeNormal (isTubeImmersion_surgeryTube T) z)
      (bijective_collarD (de0i _ (τ.mem_complement _ _ h00))) ?_
    have := Real.sin_sq_add_cos_sq (θ a)
    intro h
    nlinarith
  · exact continuous_collarNormal τ he0s (y := fun p : unitInterval × HandleSphere q => p.2)
      continuous_snd (t := fun _ => 0) (fun _ => h00) continuous_const x.1
      (σ := fun p => Real.cos (θ p.1) * x.2 + -Real.sin (θ p.1) * (A p.2 x.1).2)
      (((Real.continuous_cos.comp (hθc.comp continuous_fst)).mul continuous_const).add
        ((Real.continuous_sin.comp (hθc.comp continuous_fst)).neg.mul (hsnd x.1)))
  · exact ((Real.continuous_sin.comp (hθc.comp continuous_fst)).mul continuous_const).add
      ((Real.continuous_cos.comp (hθc.comp continuous_fst)).mul (hsnd x.1))
  · rw [hL₀, hθ0, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · rw [hL₁, hθ1, Real.cos_zero, Real.sin_zero, neg_zero]

end Pieces

end Novikov.WallSurgery.Normal
