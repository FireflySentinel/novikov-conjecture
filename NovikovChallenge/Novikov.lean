module

public import NovikovDefinitions.SmoothHirzebruchClass

@[expose] public section

open CategoryTheory

namespace Novikov

theorem novikov (G : Type) [Group G] (d : ℕ)
    (M M' : ClosedOrientedManifold d)
    (hM : PontryaginDef.IsSmoothAtlas M) (hM' : PontryaginDef.IsSmoothAtlas M')
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ)
    (f : M.space ⟶ classifyingSpace G)
    (i : ℕ) (hi : 4 * i ≤ d)
    (x : rationalCohomology (classifyingSpace G) (d - 4 * i)) :
    (∃! L, PontryaginDef.IsSmoothHirzebruchLClass M i L) ∧
    (∃! L', PontryaginDef.IsSmoothHirzebruchLClass M' i L') ∧
    ∀ L L', PontryaginDef.IsSmoothHirzebruchLClass M i L →
      PontryaginDef.IsSmoothHirzebruchLClass M' i L' →
      cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) (d - 4 * i) (4 * i)
        (degree_split hi) x L' =
      cupCharacteristicNumber M f (d - 4 * i) (4 * i)
        (degree_split hi) x L := by
  sorry

end Novikov
