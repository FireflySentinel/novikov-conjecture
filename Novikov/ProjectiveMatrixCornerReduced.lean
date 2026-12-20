module

public import Novikov.ProjectiveMatrixMorita
public import Novikov.ProjectiveProductCompatibility
public import Novikov.ReducedMorita

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Novikov.ProjectiveLFunctor

variable {A d : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype d] [DecidableEq d]

def reducedProjectiveRationalMatrixCornerEquivOfUnital (k : d) (n : ℤ) :
    ReducedProjectiveRationalL A n ≃ₗ[ℤ] ReducedProjectiveRationalL (Matrix d d A) n :=
  ((reducedProjectiveRationalUnitalEquiv A n).trans
    (ProjectiveMatrixMorita.rationalProjectiveMatrixCornerEquiv k n)).trans
      (reducedProjectiveRationalUnitalEquiv (Matrix d d A) n).symm

@[simp] theorem reducedProjectiveRationalMatrixCornerEquivOfUnital_apply (k : d) (n : ℤ)
    (x : ReducedProjectiveRationalL A n) :
    reducedProjectiveRationalMatrixCornerEquivOfUnital k n x =
      reducedProjectiveRationalLMap (Novikov.nonUnitalCorner k) n x := by
  let e := reducedProjectiveRationalUnitalEquiv A n
  have h := reducedProjectiveRationalUnitalEquiv_symm_natural A (Novikov.nonUnitalCorner k) n (e x)
  have h₁ : e.symm (e x)=x := e.symm_apply_apply x
  change reducedProjectiveRationalLMap (Novikov.nonUnitalCorner k) n (e.symm (e x))= _ at h
  rw [h₁] at h
  exact h.symm

end Novikov.ProjectiveLFunctor
