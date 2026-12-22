module

public import Novikov.SmoothCobordism.HandleHomology.Main
public import Novikov.SmoothCobordism.Rearrange.Orbits

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism.HandleHomology

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

def speedFlow (ξ : f.GradientLikeField) : SpeedFlow ξ where
  Φ := Rearrange.flow ξ
  continuous := Rearrange.continuous_flow ξ
  zero := Rearrange.flow_zero ξ
  add := Rearrange.flow_flow ξ
  curve := Rearrange.isMIntegralCurve_flow ξ

theorem exists_basis_homology_sublevel (ξ : f.GradientLikeField) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hreg : ∀ q ∈ f.criticalPoints, f q ≠ a ∧ f q ≠ b) {l : ℕ}
    (hl2 : 2 ≤ l) (hl : ∀ q ∈ f.criticalPoints, f q ∈ Ioo a b → q ∈ ξ.criticalOfIndex l)
    {E : Type u} [TopologicalSpace E] {π : Type u} [Group π] [MulAction π E]
    [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π) :
    let U : Set (p ⁻¹' (f ⁻¹' Iic b)) := Subtype.val ⁻¹' (p ⁻¹' (f ⁻¹' Iic a))
    let hπ (g : π) (x : E) : p (g • x) = p x := hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
    (∀ i, i ≠ l → Subsingleton (Relative.Homology ℤ U i)) ∧
      ∃ β : {q // q ∈ f.criticalPoints ∧ f q ∈ Ioo a b} → Relative.Homology ℤ U l,
        Bijective (Finsupp.linearCombination ℤ
          fun x : π × {q // q ∈ f.criticalPoints ∧ f q ∈ Ioo a b} =>
            (Relative.inducedMap ℤ U U (coverTranslate p hπ (f ⁻¹' Iic b) x.1)
              (fun y hy => show p (x.1 • y.1) ∈ f ⁻¹' Iic a by rw [hπ]; exact hy)).homologyMap l
              (β x.2)) :=
  handleBasis_sublevel ξ.speedFlow p hp _ hl2 ha hab hb hreg hl

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
