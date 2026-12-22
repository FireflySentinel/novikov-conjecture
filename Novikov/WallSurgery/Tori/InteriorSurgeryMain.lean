module

public import Novikov.WallSurgery.Tori.InteriorSurgeryChain
public import Novikov.WallSurgery.Tori.InteriorSurgeryStep
public import Novikov.WallSurgery.Tori.Cobordism

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov.WallSurgery.Normal

universe u v

theorem exists_interiorSteps_isConnectedMap {X : Type v} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] {ξ : ProjectionBundle X} {N : ℕ}
    (P : NormalMap.{u} ξ (N + 1)) {d : ℕ} (hd : 2 * d ≤ N + 1) :
    ∃ P' : NormalMap.{u} ξ (N + 1), Relation.ReflTransGen InteriorStep P P' ∧
      IsConnectedMap d P'.map :=
  exists_interiorSteps_of_provider
    (fun Q _ hq γ => exists_normalSurgery_of_sphereDatum Q hq γ) P hd

end Novikov.WallSurgery.Normal

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (NormalMap InteriorStep IsConnectedMap)

theorem Cobordism.exists_interiorSteps_isConnectedMap {k n : ℕ} {y y' : StructureRep k n}
    (c : Cobordism y y') {j : ℕ} (h₁ : k + 1 + n = 2 * j + 1) :
    ∃ P₁ : NormalMap.{0} c.data.1.bundle (2 * j + 1),
      Relation.ReflTransGen (InteriorStep (N := 2 * j))
        (h₁ ▸ c.normalMap : NormalMap.{0} c.data.1.bundle (2 * j + 1)) P₁ ∧
        IsConnectedMap j P₁.map :=
  _root_.Novikov.WallSurgery.Normal.exists_interiorSteps_isConnectedMap (N := 2 * j)
    (h₁ ▸ c.normalMap : NormalMap.{0} c.data.1.bundle (2 * j + 1)) (by omega)

end Novikov.WallSurgery.Tori
