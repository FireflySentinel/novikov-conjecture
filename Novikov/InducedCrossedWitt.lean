module

public import Novikov.FiniteInductionWitt
public import Mathlib.Algebra.Module.PUnit

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov



variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

section Point

def pointMatchingEquiv {K : Type*} [Group K] (γ : IsometricAction ℂ K A) [γ.PreservesStar] :
    matchingAlgebra γ (id : PUnit.{1} → PUnit.{1}) ≃⋆ₐ[ℂ] CrossedProduct γ where
  toFun M := M.val PUnit.unit PUnit.unit
  invFun a := ⟨fun _ _ => a, fun i j g hg => False.elim (hg (Subsingleton.elim _ _))⟩
  left_inv M := Subtype.ext (Matrix.ext fun i j => by cases i; cases j; rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' M N := by
    change (∑ i : PUnit.{1}, M.val PUnit.unit i * N.val i PUnit.unit) = _
    simp
  map_star' _ := rfl
  map_smul' _ _ := rfl

theorem pointMatching_corner :
    (pointMatchingEquiv (inducedAction H β)).toNonUnitalStarAlgHom.comp
      (baseTransportMatrixMap H β (id : PUnit.{1} → PUnit.{1})) =
      (cornerCrossedStarAlgMap H β).comp (pointMatchingEquiv β).toNonUnitalStarAlgHom := by
  apply NonUnitalStarAlgHom.ext
  intro M
  rfl

def inducedCrossedRationalWittEquiv : ReducedRationalWitt (CrossedProduct β) ≃+
    ReducedRationalWitt (CrossedProduct (inducedAction H β)) :=
  ((reducedRationalWittEquiv (pointMatchingEquiv β)).symm.trans
    (finiteInductionCornerWittEquiv (S := PUnit.{1}) H β)).trans
    (reducedRationalWittEquiv (pointMatchingEquiv (inducedAction H β)))

theorem inducedCrossedRationalWittEquiv_apply (x : ReducedRationalWitt (CrossedProduct β)) :
    inducedCrossedRationalWittEquiv H β x = reducedRationalWittMap (cornerCrossedStarAlgMap H β) x := by
  let a := reducedRationalWittEquiv (pointMatchingEquiv β)
  let y := a.symm x
  let f := baseTransportMatrixMap H β (id : PUnit.{1} → PUnit.{1})
  let g := (pointMatchingEquiv (inducedAction H β)).toNonUnitalStarAlgHom
  let f' := (pointMatchingEquiv β).toNonUnitalStarAlgHom
  let g' := cornerCrossedStarAlgMap H β
  have h : reducedRationalWittMap g (reducedRationalWittMap f y) =
      reducedRationalWittMap g' (reducedRationalWittMap f' y) :=
    reducedWittMap_square_apply f g f' g' (pointMatching_corner H β) y
  calc
    _ = reducedRationalWittMap g (reducedRationalWittMap f y) := rfl
    _ = reducedRationalWittMap g' (a y) := h
    _ = _ := congrArg (reducedRationalWittMap g') (a.apply_symm_apply x)

end Point

end Novikov
