module

public import NovikovDefinitions.CrossedProduct

@[expose] public section

noncomputable section

open Bost

namespace Novikov

variable (G : Type*) [Group G]

abbrev L1GroupAlgebra := CrossedProduct (IsometricAction.trivial : IsometricAction ℂ G ℂ)

instance : (IsometricAction.trivial : IsometricAction ℂ G ℂ).PreservesStar where
  map_star _ _ := rfl

def groupRingCompletionFn (a : MonoidAlgebra ℂ G) : L1GroupAlgebra G :=
  CrossedProduct.mk a.coeff (by
    classical
    apply summable_of_ne_finset_zero (s := a.coeff.support)
    intro g hg
    rw [Finsupp.notMem_support_iff.mp hg, norm_zero])

def groupRingCompletion : MonoidAlgebra ℂ G →+* L1GroupAlgebra G where
  toFun := groupRingCompletionFn G
  map_zero' := by
    apply lp.ext (E:=fun _ : G => ℂ) (p:=1)
    funext g
    rfl
  map_one' := by
    apply lp.ext (E:=fun _ : G => ℂ) (p:=1)
    funext g
    change (1 : MonoidAlgebra ℂ G).coeff g = (1 : L1GroupAlgebra G) g
    classical
    rw [MonoidAlgebra.one_def]
    change Finsupp.single 1 (1 : ℂ) g = lp.single (E:=fun _ : G => ℂ) 1 (1 : G) (1 : ℂ) g
    rw [Finsupp.single_apply]
    by_cases h : g = 1
    · subst g
      rw [ite_eq_left rfl, lp.single_apply_self]
    · rw [ite_eq_right (Ne.symm h), lp.single_apply_ne (E:=fun _ : G => ℂ) _ _ _ h]
  map_add' a b := by
    apply lp.ext (E:=fun _ : G => ℂ) (p:=1)
    funext g
    rfl
  map_mul' a b := by
    apply lp.ext (E:=fun _ : G => ℂ) (p:=1)
    funext g
    change (a*b).coeff g = (groupRingCompletionFn G a * groupRingCompletionFn G b) g
    change (a*b).coeff g = ∑' h : G, a.coeff h * b.coeff (h⁻¹ * g)
    rw [MonoidAlgebra.coeff_mul_apply_left]
    rw [tsum_eq_sum (s := a.coeff.support)]
    · rfl
    · intro h hh
      rw [Finsupp.notMem_support_iff.mp hh, zero_mul]

def groupRingInvolution (a : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (CrossedProduct.invertLabels (G := G))
    (a.coeff.mapRange star (star_zero ℂ)))

instance : StarRing (MonoidAlgebra ℂ G) := by
  have hi : Function.Injective (groupRingCompletion G) := by
    intro a b h
    apply MonoidAlgebra.coeffEquiv.injective
    apply Finsupp.ext
    intro g
    exact congrArg (fun x : L1GroupAlgebra G => x g) h
  have hs (a : MonoidAlgebra ℂ G) : groupRingCompletion G (groupRingInvolution G a) = star (groupRingCompletion G a) := by
    apply lp.ext (E:=fun _ : G => ℂ) (p:=1)
    funext g
    rfl
  exact {
  star := groupRingInvolution G
  star_involutive a := by
    apply hi
    rw [hs, hs, star_star]
  star_mul a b := by
    apply hi
    change groupRingCompletion G (groupRingInvolution G (a*b)) =
      groupRingCompletion G (groupRingInvolution G b * groupRingInvolution G a)
    rw [hs, map_mul, star_mul, map_mul,
      hs, hs]
  star_add a b := by
    apply hi
    change groupRingCompletion G (groupRingInvolution G (a+b)) =
      groupRingCompletion G (groupRingInvolution G a + groupRingInvolution G b)
    rw [hs, map_add, star_add, map_add,
      hs, hs] }

def groupRingCompletionStar : MonoidAlgebra ℂ G →⋆ₙ+* L1GroupAlgebra G :=
  { (groupRingCompletion G).toNonUnitalRingHom with
    map_star' := fun a => by
      apply lp.ext (E:=fun _ : G => ℂ) (p:=1)
      funext g
      rfl }

end Novikov
