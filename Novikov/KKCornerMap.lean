module

public import Novikov.KKCrossedMatrix

@[expose] public section

noncomputable section

open Bost

namespace Novikov.KK

section Crossed

variable {G A B ι : Type*} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)
  (F : MatrixFamily ℂ A B ι)
  (he : ∀ i j g a, F.includeEntry i j (α g a)=β g (F.includeEntry i j a))
  [α.PreservesStar] [β.PreservesStar]
  (hstar : ∀ i j (a : A), star (F.includeEntry i j a)=F.includeEntry j i (star a))

def crossedCornerMap (p : ι) (hd : F.Spans) :
    {f : CrossedProduct α →⋆ₙₐ[ℂ] CrossedProduct β // Function.Bijective (reducedRationalWittMap f)} :=
  ⟨StarMatrixFamily.corner (crossedFamily α β F he) (crossedFamily_star α β F he hstar) p,
    crossedFamily_corner_bijective α β F he hstar p hd⟩

end Crossed

section Transport

variable {A B D : Type*}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

def transportCornerMap
    (c : {f : A →⋆ₙₐ[ℂ] B // Function.Bijective (reducedRationalWittMap f)})
    (e : B ≃⋆ₐ[ℂ] D) :
    {f : A →⋆ₙₐ[ℂ] D // Function.Bijective (reducedRationalWittMap f)} :=
  ⟨e.toNonUnitalStarAlgHom.comp c.val,by
    rw [reducedRationalWittMap_comp]
    exact (reducedRationalWittEquiv e).bijective.comp c.property⟩

end Transport

end Novikov.KK
