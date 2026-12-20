module

public import Novikov.LFormationMatrixMultiplication

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Novikov

open ProjectiveLFunctor

variable {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]
  {κ : Type} [Fintype κ]

theorem MatrixHyperbolicUnitary.map_mul (f : R →⋆ₙ+* S) (hf : f 1=1) (a b : MatrixHyperbolicUnitary R κ) :
    (a.mul b).map f hf=(a.map f hf).mul (b.map f hf) := by
  apply MatrixHyperbolicUnitary.ext_data
  · exact Matrix.map_mul
  · exact Matrix.map_mul

theorem ringLMap_starEquiv_injective (e : R ≃⋆+* S) (n : ℤ) :
    Function.Injective (ringLMap e.toNonUnitalStarRingHom n) := by
  have he : e.symm.toNonUnitalStarRingHom.comp e.toNonUnitalStarRingHom=NonUnitalStarRingHom.id R := by
    ext r
    exact e.symm_apply_apply r
  have h : (ringLMap e.symm.toNonUnitalStarRingHom n).comp (ringLMap e.toNonUnitalStarRingHom n)=AddMonoidHom.id _ := by
    rw [← ringLMap_comp,he,ringLMap_id]
  intro a b hab
  exact (DFunLike.congr_fun h a).symm.trans ((congrArg (ringLMap e.symm.toNonUnitalStarRingHom n) hab).trans (DFunLike.congr_fun h b))

set_option backward.isDefEq.respectTransparency false in
theorem freeMatrixFormation_mul_of_starEquiv (e : R ≃⋆+* S)
    (h : ∀ (a b : MatrixHyperbolicUnitary S κ), freeMatrixFormation (a.mul b)=freeMatrixFormation a+freeMatrixFormation b)
    (a b : MatrixHyperbolicUnitary R κ) :
    freeMatrixFormation (a.mul b)=freeMatrixFormation a+freeMatrixFormation b := by
  apply ringLMap_starEquiv_injective e 1
  rw [map_add,freeMatrixFormation_natural e.toNonUnitalStarRingHom (map_one e),MatrixHyperbolicUnitary.map_mul,
    h,← freeMatrixFormation_natural e.toNonUnitalStarRingHom (map_one e),← freeMatrixFormation_natural e.toNonUnitalStarRingHom (map_one e)]

end Novikov
