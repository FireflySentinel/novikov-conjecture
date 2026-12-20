module

public import Novikov.ClassifyingSupport
public import Novikov.HirzebruchTriangular

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace Novikov

universe u

theorem cupCharacteristicNumber_common_countable_factor {d p q : ℕ} {G : Type u} [Group G]
    (M M' : ClosedOrientedManifold.{u} d) (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (f : M.space ⟶ classifyingSpace G) (h : p+q=d)
    (x : rationalCohomology (classifyingSpace G) p)
    (c : rationalCohomology M.space q) (c' : rationalCohomology M'.space q) :
    ∃ (H : Subgroup G), Group.FG H ∧ Countable H ∧
      ∃ g : M.space ⟶ classifyingSpace H, g ≫ classifyingSpaceMap H.subtype = f ∧
        cupCharacteristicNumber M f p q h x c =
          cupCharacteristicNumber M g p q h (rationalCohomologyMap (classifyingSpaceMap H.subtype) p x) c ∧
        cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) p q h x c' =
          cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ g) p q h
            (rationalCohomologyMap (classifyingSpaceMap H.subtype) p x) c' := by
  let : CompactSpace M.space := M.compact
  obtain ⟨H,hfg,hc,g,hg⟩ := classifyingSpace_map_factors_finitely_generated M.space f
  refine ⟨H,hfg,hc,g,hg,?_⟩
  constructor
  · rw [←hg,cupCharacteristicNumber_factor]
  · rw [←hg,←Category.assoc,cupCharacteristicNumber_factor]

end Novikov
