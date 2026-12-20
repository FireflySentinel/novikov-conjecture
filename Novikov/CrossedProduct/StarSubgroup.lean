module

public import NovikovDefinitions.CrossedRestriction

public import Novikov.CrossedProduct.Involution
public import Novikov.CrossedProduct.Subgroup

@[expose] public section

noncomputable section

namespace Bost

variable {𝕜 G H A : Type*} [RCLike 𝕜] [Group G] [Group H]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    (α : IsometricAction 𝕜 G A) [α.PreservesStar]

namespace CrossedProduct

variable [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (f : H →* G) (hf : Function.Injective f)

theorem extend_star (a : CrossedProduct (α.restrict f)) :
    extend (α := α) f hf (star a) = star (extend f hf a) := by
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨h, rfl⟩ := hg
    rw [extend_apply, star_apply, star_apply, ← map_inv, extend_apply]
    rfl
  · rw [extend_apply_of_notMem f hf _ hg, star_apply, extend_apply_of_notMem f hf _]
    · simp
    · intro ⟨h, hh⟩
      exact hg ⟨h⁻¹, by rw [map_inv, hh, inv_inv]⟩

def extendStarHom : CrossedProduct (α.restrict f) →⋆ₙ+* CrossedProduct α :=
  { mapDomainNonUnital f hf with map_star' := extend_star α f hf }

end CrossedProduct

end Bost
