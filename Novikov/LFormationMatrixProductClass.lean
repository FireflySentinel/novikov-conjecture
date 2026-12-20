module

public import Novikov.LFormationMatrixMultiplication
public import Novikov.LFormationUnitaryProduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Classical

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
    [ContinuousStar R] [CompleteSpace R] {κ : Type} [Fintype κ]

local instance formationProductClassLinear : CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : R) (f : R)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : R) (f : R)

set_option backward.isDefEq.respectTransparency false in
theorem freeMatrixFormation_mul (a b : MatrixHyperbolicUnitary R κ) :
    freeMatrixFormation (a.mul b)=freeMatrixFormation a+freeMatrixFormation b := by
  let P := formationMatrixFreeObject (R:=R) κ
  let hP := projectiveMatrix_free P rfl
  let U := freeUnitaryOfMatrix hP b
  let V := freeUnitaryOfMatrix hP a
  let H : ProjectiveHomUniqueHalf (C:=RingFree R) := karoubiComplexUniqueHalf (C:=RingFree R)
  have h := ofUnitary_comp_class P U V (freeUnitaryOfMatrix_isometry hP b) (freeUnitaryOfMatrix_isometry hP a) H
  change (ofUnitary (U≪≫V) _).lClass=freeMatrixFormation b+freeMatrixFormation a at h
  have he : freeUnitaryOfMatrix hP (a.mul b)=U≪≫V := freeUnitaryOfMatrix_mul hP a b
  have hclass : (freeFormationOfMatrix hP (a.mul b)).lClass=(ofUnitary (U≪≫V)
      (formationIsometry_comp (ringAdjoint R) U V (freeUnitaryOfMatrix_isometry hP b) (freeUnitaryOfMatrix_isometry hP a))).lClass := by
    change (ofUnitary (freeUnitaryOfMatrix hP (a.mul b)) _).lClass=_
    exact ofUnitary_iso_congr P _ _ he
  exact hclass.trans (h.trans (add_comm _ _))

end Novikov
