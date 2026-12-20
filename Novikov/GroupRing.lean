module

public import NovikovDefinitions.GroupRing

public import Novikov.CrossedProduct.Involution
public import Novikov.WittEquiv
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Finsupp.Basic

@[expose] public section

noncomputable section

open Bost

namespace Novikov

variable (G : Type*) [Group G]

@[simp] theorem groupRingCompletion_apply (a : MonoidAlgebra ℂ G) (g : G) :
    groupRingCompletion G a g = a.coeff g := rfl

theorem groupRingCompletion_injective : Function.Injective (groupRingCompletion G) := by
  intro a b h
  apply MonoidAlgebra.coeffEquiv.injective
  apply Finsupp.ext
  intro g
  exact congrArg (fun x : L1GroupAlgebra G => x g) h

theorem groupRingInvolution_apply (a : MonoidAlgebra ℂ G) (g : G) :
    (groupRingInvolution G a).coeff g = star (a.coeff g⁻¹) := rfl

theorem groupRingCompletion_involution (a : MonoidAlgebra ℂ G) :
    groupRingCompletion G (groupRingInvolution G a) = star (groupRingCompletion G a) := by
  apply CrossedProduct.ext
  intro g
  rfl

theorem finiteGroupRingCompletion_surjective [Finite G] :
    Function.Surjective (groupRingCompletion G) := by
  intro a
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => a g), ?_⟩
  apply CrossedProduct.ext
  intro g
  rfl

def finiteGroupRingCompletionEquiv [Finite G] : MonoidAlgebra ℂ G ≃⋆+* L1GroupAlgebra G :=
  StarRingEquiv.ofBijective (groupRingCompletionStar G)
    ⟨groupRingCompletion_injective G, finiteGroupRingCompletion_surjective G⟩

def finiteGroupRationalWittEquiv [Finite G] :
    RationalWitt (MonoidAlgebra ℂ G) ≃+ RationalWitt (L1GroupAlgebra G) :=
  rationalWittEquiv (finiteGroupRingCompletionEquiv G)

end Novikov
