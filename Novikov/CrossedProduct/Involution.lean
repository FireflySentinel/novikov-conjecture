module

public import Novikov.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]

namespace CrossedProduct

variable (α : IsometricAction 𝕜 G A)

@[simp] theorem involution_apply (a : CrossedProduct α) (g : G) :
    involution α a g = α g (star (a g⁻¹)) := rfl

theorem norm_involution (a : CrossedProduct α) : ‖involution α a‖ = ‖a‖ := by
  simp only [norm_eq_tsum, involution_apply, α.norm_apply, norm_star]
  exact (invertLabels (G := G)).tsum_eq fun g => ‖a g‖

theorem continuous_involution : Continuous (involution α) :=
  (AddMonoidHomClass.isometry_of_norm (involutionAdd α) (norm_involution α)).continuous

theorem involution_single (g : G) (a : A) :
    involution α (single g a) = single g⁻¹ (α g⁻¹ (star a)) := by
  ext h
  by_cases eh : h = g⁻¹
  · subst h; simp
  · have he : h⁻¹ ≠ g := by
      intro e
      exact eh (by rw [← e, inv_inv])
    simp [single_apply_of_ne eh, single_apply_of_ne he]

variable [α.PreservesStar]

theorem involution_involution (a : CrossedProduct α) : involution α (involution α a) = a := by
  ext g
  rw [involution_apply, involution_apply, inv_inv, ← IsometricAction.PreservesStar.map_star,
    star_star, ← α.mul_apply, mul_inv_cancel, α.one_apply]

variable [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem involution_mul (a b : CrossedProduct α) :
    involution α (a * b) = involution α b * involution α a :=
  star_mul a b

@[simp] theorem star_apply (a : CrossedProduct α) (g : G) :
    (star a) g = α g (star (a g⁻¹)) := rfl

end CrossedProduct

end Bost
