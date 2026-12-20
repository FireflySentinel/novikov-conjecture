module

public import Novikov.LFormationUnitaryExtraction

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [Ring R] [StarRing R]
    {P : Karoubi (RingFree R)} (hP : projectiveMatrix P=1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "d" => ringAdjoint R
local notation "ι" => P.X.ι

theorem freeHyperbolicIso_fst : (freeHyperbolicIso hP).inv≫biprod.fst=freeHyperbolicFst hP :=
  biprod.lift_fst _ _

set_option backward.isDefEq.respectTransparency false in
theorem freeFormationOfMatrix_differential (a : MatrixHyperbolicUnitary R ι) :
    projectiveMorphismMatrix (freeFormationOfMatrix hP a).differential=
      fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι R)*a.forward*fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R) := by
  change projectiveMorphismMatrix
    (biprod.inr≫(freeHyperbolicIso hP≪≫a.iso≪≫(freeHyperbolicIso hP).symm).hom≫biprod.fst)=_
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
  rw [← Category.assoc biprod.inr (freeHyperbolicIso hP).hom,freeHyperbolicIso_right,
    freeHyperbolicIso_fst,projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem freeFormationOfMatrix_pairing (a : MatrixHyperbolicUnitary R ι) :
    projectiveMorphismMatrix (freeFormationOfMatrix hP a).pairing=
      fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι R)*a.forward*fromRows (1 : Matrix ι ι R) (0 : Matrix ι ι R) := by
  change projectiveMorphismMatrix
    (biprod.inl≫(freeHyperbolicIso hP≪≫a.iso≪≫(freeHyperbolicIso hP).symm).hom≫biprod.fst)=_
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
  rw [← Category.assoc biprod.inl (freeHyperbolicIso hP).hom,freeHyperbolicIso_left,
    freeHyperbolicIso_fst,projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp]
  rfl

end Novikov
