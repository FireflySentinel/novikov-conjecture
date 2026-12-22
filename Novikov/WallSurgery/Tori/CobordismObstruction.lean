module

public import Novikov.WallSurgery.Tori.CobordismDegree
public import Novikov.WallSurgery.Realization.Reverse
public import Novikov.WallSurgery.Normal.Compose

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall (OddLGroup)
open _root_.Novikov.WallSurgery.Normal (NormalMap)
open _root_.Novikov.WallSurgery.Even (DegreeOneData IsFramingOrientation)

variable {k n : ℕ} {y y' : StructureRep k n}

theorem Cobordism.exists_obstruction (h : 5 ≤ k + n) (he : Even (k + n)) (c : Cobordism y y') :
    ∃ θ, c.HasObstruction θ := by
  obtain ⟨t, ht⟩ := he
  have h₁ : k + 1 + n = 2 * t + 1 := by omega
  obtain ⟨e, hf⟩ := c.exists_degreeOneData h h₁
  have hX := isPoincarePair_targetChain (j := k + 1) (n := n) (N := 2 * t) (by omega) (by omega)
  let P : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) c.data.1.bundle t
      (targetChain (k + 1) n (2 * t)) :=
    { toNormalMap := h₁ ▸ c.normalMap, degreeOne := e, isFramingOrientation := hf }
  obtain ⟨a, ha⟩ := Odd.exists_hasObstruction (k := t) (by omega) hX P
  exact ⟨_, t, h₁, by omega, a, ⟨P, rfl, ha⟩, rfl⟩

theorem Cobordism.obstruction_unique (h : 5 ≤ k + n) (c : Cobordism y y')
    {θ θ' : WallL (FreeAbelian n) (k + n + 1)} (hθ : c.HasObstruction θ)
    (hθ' : c.HasObstruction θ') : θ = θ' := by
  obtain ⟨j, h₁, h₂, a, ⟨P, hP, Q, hPQ, hQ⟩, rfl⟩ := hθ
  obtain ⟨j', h₁', h₂', a', ⟨P', hP', Q', hPQ', hQ'⟩, rfl⟩ := hθ'
  obtain rfl : j = j' := by omega
  have hX := isPoincarePair_targetChain (j := k + 1) (n := n) (N := 2 * j) (by omega) (by omega)
  have e := Odd.hasInvariant_eq_of_normalBordant (k := j) (by omega) hX Q Q'
    (Normal.NormalBordant.trans (Normal.NormalBordant.symm hPQ) ((hP.trans hP'.symm) ▸ hPQ'))
    hQ hQ'
  rw [e]

end Novikov.WallSurgery.Tori
