module

public import Novikov.RationalGroupRing
public import Novikov.GroupRing

@[expose] public section

noncomputable section

namespace Novikov

variable {G : Type*} [Group G] {R : Type*} [CommRing R]

theorem complexificationGroupRing_star [Star R] [TrivialStar R] (f : R →+* ℂ)
    (hf : ∀ r, star (f r)=f r) (a : MonoidAlgebra R G) :
    MonoidAlgebra.mapRingHom G f (star a) = star (MonoidAlgebra.mapRingHom G f a) := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  change (MonoidAlgebra.mapRingHom G f (realCoefficientGroupInvolution a)).coeff g =
    (groupRingInvolution G (MonoidAlgebra.mapRingHom G f a)).coeff g
  simp [groupRingInvolution_apply,hf]

end Novikov
