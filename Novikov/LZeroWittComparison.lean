module

public import Novikov.LZeroPresentation
public import Novikov.LZeroWittSurjection
public import Novikov.SurgeryRelativeLZero
public import Novikov.LZeroCancellation
public import Novikov.WittStable

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits
open scoped Matrix

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R]

open AdditiveAdjoint AdditiveAdjoint.StrictZeroComplex

def hermitianStrictZeroComplex {ι : Type} [Fintype ι] (a : HermitianFormData R ι) :
    StrictZeroComplex (singleObjAdjointData R).matrixAdjointData := by
  let d := (singleObjAdjointData R).matrixAdjointData
  refine ⟨hermitianPoincareComplex a,?_,fun _ => rfl⟩
  apply degreeZeroPairing_transpose d
  apply Karoubi.hom_ext
  change matrixAsMorphism a.inverseᴴ=matrixAsMorphism a.inverse
  rw [a.inverse_selfAdjoint]

theorem hermitianStrictZeroComplex_equivalent {ι : Type} [Fintype ι] (a : HermitianFormData R ι) :
    LeadingEquivalent (singleObjAdjointData R).matrixAdjointData
      (hermitianStrictZeroComplex a)
      (strictify (singleObjAdjointData R).matrixAdjointData (middleRealUniqueHalf (R := R)) (hermitianPoincareComplex a)) :=
  leadingEquivalent_of_equivalent _ (strictifyPoincareComplex_equivalent _ _ (hermitianPoincareComplex a))

variable [StarModule ℝ R]

theorem wittToSymmetricL_injective : Function.Injective (wittToSymmetricL (R := R)) := by
  intro x y h
  have hz : wittToSymmetricL (x-y)=0 := by rw [map_sub,h,sub_self]
  obtain ⟨a,ha⟩ := Witt.exists_form (x-y)
  rw [← ha,wittToSymmetricL_of] at hz
  let d := (singleObjAdjointData R).matrixAdjointData
  let H := middleRealUniqueHalf (R := R)
  have hL : d.symmetricLClass (hermitianStrictZeroComplex a.data).complex=0 := hz
  have hn := actual_nullCobordant_of_symmetricLClass_zero d H (hermitianStrictZeroComplex a.data) hL
  have hw := witt_zero_of_actual_nullCobordism a.data hn
  rw [Witt.ofData_fin] at hw
  exact sub_eq_zero.mp (ha.symm.trans hw)

end Novikov
