module

public import NovikovDefinitions.CrossedProduct

@[expose] public section

noncomputable section

namespace Bost

namespace IsometricAction

variable {𝕜 G H A : Type*} [NormedField 𝕜] [Group G] [Group H]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

def restrict (α : IsometricAction 𝕜 G A) (f : H →* G) : IsometricAction 𝕜 H A where
  toMonoidHom := α.toMonoidHom.comp f
  norm_toMonoidHom g := α.norm_toMonoidHom (f g)
  smul_toMonoidHom g := α.smul_toMonoidHom (f g)

end IsometricAction

variable {𝕜 G H A : Type*} [RCLike 𝕜] [Group G] [Group H]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    (α : IsometricAction 𝕜 G A) [α.PreservesStar]

instance (f : H →* G) : (α.restrict f).PreservesStar where
  map_star g a := IsometricAction.PreservesStar.map_star (f g) a

end Bost
