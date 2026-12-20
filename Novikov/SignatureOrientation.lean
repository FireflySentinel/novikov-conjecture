module

public import Novikov.BilinearSignatureSum

@[expose] public section

noncomputable section

open CategoryTheory LinearMap
open scoped Classical

namespace Novikov

def reverseClosedOrientation {d : ℕ} (M : ClosedOrientedManifold.{0} d) : ClosedOrientedManifold.{0} d :=
  { M with
    fundamentalClass := -M.fundamentalClass
    localOrientation := by
      intro x
      obtain ⟨e,he⟩ := M.localOrientation x
      refine ⟨e.trans (LinearEquiv.neg ℤ),?_⟩
      rw [map_neg, LinearEquiv.trans_apply,map_neg,he]
      rfl }

lemma reverseClosedOrientation_rationalFundamentalClass {d : ℕ}
    (M : ClosedOrientedManifold.{0} d) :
    (reverseClosedOrientation M).rationalFundamentalClass = -M.rationalFundamentalClass := by
  change integralToRationalHomology M.space d (-M.fundamentalClass) =
    -integralToRationalHomology M.space d M.fundamentalClass
  exact map_neg _ _

lemma reverseClosedOrientation_intersectionForm {d m : ℕ}
    (M : ClosedOrientedManifold.{0} d) (hm : m+m=d) :
    rationalIntersectionForm (reverseClosedOrientation M) m hm = -rationalIntersectionForm M m hm := by
  ext a b
  change rationalCupProduct M.space m m d hm a b (reverseClosedOrientation M).rationalFundamentalClass =
    -rationalCupProduct M.space m m d hm a b M.rationalFundamentalClass
  rw [reverseClosedOrientation_rationalFundamentalClass,map_neg]

theorem ordinarySignature_reverseOrientation {k : ℕ} (M : ClosedOrientedManifold.{0} (4*k)) :
    ordinarySignature (reverseClosedOrientation M) = -ordinarySignature M := by
  let := M.rationalCohomology_finiteDimensional (2*k)
  let B := rationalIntersectionForm M (2*k) (by omega)
  let B' : LinearMap.BilinForm ℚ (rationalCohomology M.space (2*k)) :=
    rationalIntersectionForm (reverseClosedOrientation M) (2*k) (by omega)
  have hB : B.Nondegenerate := rationalIntersectionForm_nondegenerate M (2*k) (by omega)
  have hB' : B'.Nondegenerate := rationalIntersectionForm_nondegenerate (reverseClosedOrientation M) (2*k) (by omega)
  have hS : B.IsSymm := rationalIntersectionForm_symmetric M
  have hS' : B'.IsSymm := rationalIntersectionForm_symmetric (reverseClosedOrientation M)
  have he : B' = -B := reverseClosedOrientation_intersectionForm M (by omega)
  change rationalBilinSignature B' hB' hS' = -rationalBilinSignature B hB hS
  exact (rationalBilinSignature_isometry B' (-B) hB' (rationalBilinForm_neg_nondegenerate B hB)
    hS' hS.neg (LinearEquiv.refl ℚ _) (by intro x y; change (-B) x y=B' x y; rw [he])).trans
    (rationalBilinSignature_neg B hB hS)

end Novikov
