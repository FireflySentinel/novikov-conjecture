module

public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.SerreClass.HomotopyMap
public import Novikov.SerreClass.Sphere.Finite
public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

noncomputable section

open Set Metric Topology
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

theorem finite_stableStem (n : ℕ) (hn : 1 ≤ n) : Finite (StableStem n) := by
  let e : OnePoint (Fin (n + 2) → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  have := Serre.finite_homotopyGroup_sphere (n := n) (k := n + 2) (by omega) (by omega)
    (e OnePoint.infty)
  refine Finite.of_injective (β := π_ (n + (n + 2))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) (e OnePoint.infty))
    (Serre.homotopyGroupMapFun (N := Fin (n + (n + 2))) ⟨e, e.continuous⟩ OnePoint.infty)
    fun a b => ?_
  induction a, b using Quotient.inductionOn₂ with
  | h p q =>
    intro h
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound
      ⟨(H.compContinuousMap ⟨e.symm, e.symm.continuous⟩).cast ?_ ?_⟩ <;>
    exact ContinuousMap.ext fun t => e.symm_apply_apply _

end Novikov.HomotopySphere
