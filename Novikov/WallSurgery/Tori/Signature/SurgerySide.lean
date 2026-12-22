module

public import Novikov.WallSurgery.Tori.Signature.SurgeryRetract

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

open PontryaginDef

variable {d r q : ℕ}

theorem exists_surgerySide {m : ℕ} (M Y : ClosedOrientedManifold.{0} (m + 1)) {V : TopCat.{0}}
    (a : M.space ⟶ V) (c : Y.space ⟶ V)
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M.space)) (hj : IsOpenEmbedding j)
    (f : C(boxComplement M j, Y.space)) (hf : IsOpenEmbedding f)
    (cO : ∀ u : boxComplement M j, u.1 ∉ openBox M j 2 → c (f u) = a u.1)
    (cN : ∀ (u : boxComplement M j) t w, u.1 = j (t, w) → ‖w‖ < 2 →
      c (f u) = a (j (t, (2 / ‖w‖) • w)))
    (ε : ℤ) (o : ∀ u : boxComplement M j, u.1 ∉ openBox M j 2 →
      PreservesPointClass M Y f hf.injective u ε)
    (z : Chains ℤ M.space (m + 1)) (hz : z ∈ (singularComplex ℤ M.space).cycles (m + 1))
    (hzc : (singularComplex ℤ M.space).cycleClass z hz =
      integralAbsoluteHomologyEquiv M.space (m + 1) M.fundamentalClass)
    (y : Chains ℤ Y.space (m + 1)) (hy : y ∈ (singularComplex ℤ Y.space).cycles (m + 1))
    (hyc : (singularComplex ℤ Y.space).cycleClass y hy =
      integralAbsoluteHomologyEquiv Y.space (m + 1) Y.fundamentalClass) :
    ∃ (s : Chains ℤ (boxComplement M j) (m + 1)) (τ : Chains ℤ (Torus r × neck q) m)
      (α : Chains ℤ (Torus r × EuclideanSpace ℝ (Fin q)) (m + 1)),
      boundary ℤ m s = push ℤ (neckBox j hj) m τ ∧
      (∀ u : boxComplement M j, u.1 ∉ openBox M j 2 →
        push ℤ f (m + 1) s - ε • y ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
          supportedIn ℤ ({f u}ᶜ : Set Y.space) (m + 1)) ∧
      α ∈ supportedIn ℤ (univ ×ˢ closedBall 0 2) (m + 1) ∧
      boundary ℤ m α = push ℤ neckStretch m τ ∧
      push ℤ (c.hom.comp f) (m + 1) s - push ℤ a.hom (m + 1) z - push ℤ (a.hom.comp j) (m + 1) α ∈
        LinearMap.range (boundary ℤ (m + 1)) := by
  have := M.hausdorff
  let U : Set M.space := boxComplement M j
  let val : C(U, M.space) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨s, τ, zi, y₁, hzi, hsplit, hτ, hds₂⟩ := exists_surgeryLift M j hj z hz
  obtain ⟨α, hα, hαb, hαc⟩ := exists_surgeryRetraction M Y a c j hj f cO cN z s τ zi y₁ hzi
    hsplit hτ hz
  have hU : IsOpen U :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image j.continuous).isClosed.isOpen_compl
  refine ⟨s, τ, α, hτ, fun u hu => ?_, hα, hαb, hαc⟩
  have hsb : boundary ℤ m s ∈ supportedIn ℤ ({u}ᶜ : Set U) m := by
    refine chains_supportedIn_mono ?_ hds₂
    intro x hx e
    exact hu (e ▸ hx)
  have hsz : push ℤ val (m + 1) s - z ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      supportedIn ℤ ({u.1}ᶜ : Set M.space) (m + 1) := by
    have e : push ℤ val (m + 1) s - z = boundary ℤ (m + 1) (-y₁) + -zi := by
      rw [hsplit, map_neg]
      change push ℤ val (m + 1) s - (push ℤ val (m + 1) s + zi + boundary ℤ (m + 1) y₁) =
        -boundary ℤ (m + 1) y₁ + -zi
      abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right (Submodule.neg_mem _ (chains_supportedIn_mono ?_ hzi)))
    intro x hx e
    exact hu (e ▸ hx)
  exact push_sub_mem_of_preservesPointClass M Y hU f hf.injective ε u (o u hu) z hz hzc y hy hyc
    s hsb hsz

end Novikov.WallSurgery.Tori
