module

public import Novikov.SurgeryLZero
public import Novikov.LZeroMiddleFinish

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R]

theorem realWittToSymmetricL_surjective : Function.Surjective (wittToSymmetricL (R := R)) := by
  let d := (singleObjAdjointData R).matrixAdjointData
  let H := AdditiveAdjoint.middleRealUniqueHalf (R := R)
  apply wittToSymmetricL_surjective_of_generators
  intro p
  let r := d.strictifyPoincareComplex H p
  obtain ⟨q,hq,hrq⟩ := d.projectiveSurgery_nonpositive r
    (d.strictifyPoincareComplex_transpose H p) (d.strictifyPoincareComplex_higher H p)
  obtain ⟨x,hx⟩ := wittToSymmetricL_represents_nonpositive q hq
  exact ⟨x,hx.trans ((d.strictifyPoincareComplex_class H p).trans hrq).symm⟩

end Novikov
