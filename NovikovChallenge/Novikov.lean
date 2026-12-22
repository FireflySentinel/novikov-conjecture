module

public import NovikovDefinitions.TopologicalHirzebruchClass

@[expose] public section

open CategoryTheory

namespace Novikov

theorem novikov (G : Type) [Group G] (d : ℕ)
    (M M' : ClosedOrientedManifold d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ)
    (f : M.space ⟶ classifyingSpace G)
    (i : ℕ) (hi : 4 * i ≤ d)
    (x : rationalCohomology (classifyingSpace G) (d - 4 * i)) :
    (∃! L, PontryaginDef.IsHirzebruchLClass M i L) ∧
    (∃! L', PontryaginDef.IsHirzebruchLClass M' i L') ∧
    ∀ L L', PontryaginDef.IsHirzebruchLClass M i L →
      PontryaginDef.IsHirzebruchLClass M' i L' →
      cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) (d - 4 * i) (4 * i)
        (Nat.sub_add_cancel hi) x L' =
      cupCharacteristicNumber M f (d - 4 * i) (4 * i)
        (Nat.sub_add_cancel hi) x L := by
  sorry

end Novikov
