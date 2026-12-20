module

public import Novikov.ProductMiddleSignFlip

@[expose] public section

noncomputable section

open CategoryTheory LinearMap
open scoped Classical

namespace Novikov

variable {k l : ℕ} (M : ClosedOrientedManifold.{0} (4*k)) (N : ClosedOrientedManifold.{0} (4*l))

local instance productMiddleCenterFinite : FiniteDimensional ℚ (productMiddleCenter M N) := by
  let := M.rationalCohomology_finiteDimensional (2*k)
  let := N.rationalCohomology_finiteDimensional (2*l)
  infer_instance

local instance productMiddleOffFiniteLocal : FiniteDimensional ℚ (productMiddleOff M N) :=
  FiniteDimensional.finiteDimensional_submodule (productMiddleOff M N)

set_option backward.isDefEq.respectTransparency false in
theorem ordinarySignature_productRationalForm :
    rationalBilinSignature (productMiddleForm M N) (productMiddleForm_nondegenerate M N) (productMiddleForm_symmetric M N) =
      ordinarySignature M * ordinarySignature N := by
  have he := @rationalBilinSignature_orthogonalProduct_zero
    (productMiddleCenter M N) (productMiddleOff M N) _ _ (productMiddleCenterFinite M N) _ _ (productMiddleOffFiniteLocal M N)
    (productMiddleCohomology M N) _ _ (productMiddleCohomologyFinite M N)
    (productMiddleTensorForm M N) (productMiddleOffForm M N) (productMiddleForm M N)
    (productMiddleTensorForm_nondegenerate M N) (productMiddleOffForm_nondegenerate M N) (productMiddleForm_nondegenerate M N)
    (productMiddleTensorForm_symmetric M N) (productMiddleOffForm_symmetric M N) (productMiddleForm_symmetric M N)
    (productMiddleDecomposition M N) (productMiddleDecomposition_pairing M N) (productMiddleOffSignature_zero M N)
  let := M.rationalCohomology_finiteDimensional (2*k)
  let := N.rationalCohomology_finiteDimensional (2*l)
  exact he.trans (rationalBilinSignature_tensor (rationalIntersectionForm M (2*k) (by omega)) (rationalIntersectionForm N (2*l) (by omega))
    (rationalIntersectionForm_nondegenerate M (2*k) (by omega)) (rationalIntersectionForm_nondegenerate N (2*l) (by omega))
    (rationalIntersectionForm_symmetric M) (rationalIntersectionForm_symmetric N))

lemma rationalCupPairing_changeDegree (X : TopCat.{0}) {m r r' : ℕ}
    (hr : m+m=r) (hr' : m+m=r') (he : r=r')
    (a b : rationalCohomology X m) (z : rationalHomology X r) :
    rationalCupProduct X m m r' hr' a b (he ▸ z) =
      rationalCupProduct X m m r hr a b z := by
  cases he
  rfl

theorem ordinarySignature_product (P : ClosedOrientedManifold.{0} (4*(k+l)))
    (e : P.space ≃ₜ topologicalProduct M.space N.space)
    (hfund : rationalHomologyMap (TopCat.ofHom (e : ContinuousMap P.space (topologicalProduct M.space N.space))) (4*(k+l))
      P.rationalFundamentalClass = (show 4*k+4*l=4*(k+l) by omega) ▸ productRationalFundamentalClass M N) :
    ordinarySignature P = ordinarySignature M * ordinarySignature N := by
  let E := rationalCohomologyEquivOfHomotopy e.toHomotopyEquiv (2*(k+l))
  let := P.rationalCohomology_finiteDimensional (2*(k+l))
  have h (a b : productMiddleCohomology M N) :
      rationalIntersectionForm P (2*(k+l)) (by omega) (E a) (E b) = productMiddleForm M N a b := by
    change rationalCupProduct P.space (2*(k+l)) (2*(k+l)) (4*(k+l)) (by omega)
      (rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap P.space (topologicalProduct M.space N.space))) _ a)
      (rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap P.space (topologicalProduct M.space N.space))) _ b)
      P.rationalFundamentalClass = _
    rw [←rationalCupProduct_pullback,rationalCohomologyMap_apply,hfund]
    exact rationalCupPairing_changeDegree (topologicalProduct M.space N.space) _ _ _ a b (productRationalFundamentalClass M N)
  have he := rationalBilinSignature_isometry (productMiddleForm M N)
    (rationalIntersectionForm P (2*(k+l)) (by omega)) (productMiddleForm_nondegenerate M N)
    (rationalIntersectionForm_nondegenerate P (2*(k+l)) (by omega)) (productMiddleForm_symmetric M N)
    (rationalIntersectionForm_symmetric P) E h
  exact he.symm.trans (ordinarySignature_productRationalForm M N)

end Novikov
