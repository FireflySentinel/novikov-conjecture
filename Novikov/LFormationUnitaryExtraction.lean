module

public import Novikov.LFormationUnitaryCoordinates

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
local notation "E" => formationMatrixFreeObject (R:=R) (ι⊕ι)

set_option backward.isDefEq.respectTransparency false in
def freeMatrixOfUnitary (U : formationHyperbolicObject d P≅formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) : MatrixHyperbolicUnitary R ι := by
  let e := freeHyperbolicIso hP
  let W := e.symm≪≫U≪≫e
  have hW : projectiveAdjoint d W.hom≫standardFreePairing (P:=P)≫W.hom=standardFreePairing (P:=P) := by
    change projectiveAdjoint d (e.inv≫U.hom≫e.hom)≫standardFreePairing (P:=P)≫e.inv≫U.hom≫e.hom=_
    rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
    calc
      _ = projectiveAdjoint d e.hom≫(projectiveAdjoint d U.hom≫
        (projectiveAdjoint d e.inv≫standardFreePairing (P:=P)≫e.inv)≫U.hom)≫e.hom := by
          simp only [Category.assoc]
      _ = _ := by
        rw [freeHyperbolicIso_inverse_pairing hP]
        change projectiveAdjoint d U.hom≫formationHyperbolicPairing d P≫U.hom=_ at hU
        rw [hU,freeHyperbolicIso_pairing]
  have hm := congrArg projectiveMorphismMatrix W.hom_inv_id
  have hn := congrArg projectiveMorphismMatrix W.inv_hom_id
  have hp := congrArg projectiveMorphismMatrix hW
  refine ⟨projectiveMorphismMatrix W.hom,projectiveMorphismMatrix W.inv,?_,?_,?_⟩
  · exact hm.trans ((projectiveMatrix_free E rfl).trans (matrix_one_decEq_independent (R:=R) (κ:=ι⊕ι) _ _))
  · exact hn.trans ((projectiveMatrix_free E rfl).trans (matrix_one_decEq_independent (R:=R) (κ:=ι⊕ι) _ _))
  · let A : Matrix (ι⊕ι) (ι⊕ι) R := projectiveMorphismMatrix W.hom
    change A*freeHyperbolicPairing*Aᴴ=freeHyperbolicPairing
    exact hp

def freeFormationOfMatrix (a : MatrixHyperbolicUnitary R ι) :
    SplitFormation d P (projectiveDualObj d P) :=
  ofUnitary (freeUnitaryOfMatrix hP a) (freeUnitaryOfMatrix_isometry hP a)

set_option backward.isDefEq.respectTransparency false in
theorem freeUnitaryOfMatrix_extract (U : formationHyperbolicObject d P≅formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) : freeUnitaryOfMatrix hP (freeMatrixOfUnitary hP U hU)=U := by
  let e := freeHyperbolicIso hP
  let V := e.symm≪≫U≪≫e
  have hv : (freeMatrixOfUnitary hP U hU).iso=V := by
    apply Iso.ext
    apply projectiveMorphismMatrix_injective
    rfl
  unfold freeUnitaryOfMatrix
  rw [hv]
  apply Iso.ext
  change (e≪≫(e.symm≪≫U≪≫e)≪≫e.symm).hom=U.hom
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id,Iso.hom_inv_id_assoc,Category.comp_id]

theorem freeFormationOfMatrix_extract_class (U : formationHyperbolicObject d P≅formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) :
    (freeFormationOfMatrix hP (freeMatrixOfUnitary hP U hU)).lClass=(ofUnitary U hU).lClass := by
  apply class_congr
  · change biprod.inr≫(freeUnitaryOfMatrix hP (freeMatrixOfUnitary hP U hU)).hom≫biprod.fst=
      biprod.inr≫U.hom≫biprod.fst
    rw [freeUnitaryOfMatrix_extract]
  · change biprod.inl≫(freeUnitaryOfMatrix hP (freeMatrixOfUnitary hP U hU)).hom≫biprod.fst=
      biprod.inl≫U.hom≫biprod.fst
    rw [freeUnitaryOfMatrix_extract]

end Novikov
