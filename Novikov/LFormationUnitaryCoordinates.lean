module

public import Novikov.LFormationMatrixUnitary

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

def standardFreePairing : projectiveDualObj d E⟶E :=
  projectiveMorphismOfFreeMatrix (projectiveMatrix_dual_free (projectiveMatrix_free E rfl))
    (projectiveMatrix_free E rfl) (freeHyperbolicPairing : Matrix (ι⊕ι) (ι⊕ι) R)

set_option backward.isDefEq.respectTransparency false in
theorem freeHyperbolicIso_pairing : projectiveAdjoint d (freeHyperbolicIso hP).hom≫
    formationHyperbolicPairing d P≫(freeHyperbolicIso hP).hom=standardFreePairing (P:=P) := by
  apply projectiveMorphismMatrix_injective
  exact freeHyperbolicIso_pairing_matrix hP

set_option backward.isDefEq.respectTransparency false in
theorem freeHyperbolicIso_inverse_pairing : projectiveAdjoint d (freeHyperbolicIso hP).inv≫
    standardFreePairing (P:=P)≫(freeHyperbolicIso hP).inv=formationHyperbolicPairing d P := by
  let W := freeHyperbolicIso hP
  have h := freeHyperbolicIso_pairing hP
  have hW : projectiveAdjoint d W.inv≫projectiveAdjoint d W.hom=𝟙 _ := by
    rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
  calc
    _ = projectiveAdjoint d W.inv≫(projectiveAdjoint d W.hom≫formationHyperbolicPairing d P≫W.hom)≫W.inv := by rw [h]
    _ = (projectiveAdjoint d W.inv≫projectiveAdjoint d W.hom)≫formationHyperbolicPairing d P≫(W.hom≫W.inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [hW,Iso.hom_inv_id,Category.id_comp,Category.comp_id]

def freeUnitaryOfMatrix (a : MatrixHyperbolicUnitary R ι) :
    formationHyperbolicObject d P≅formationHyperbolicObject d P :=
  freeHyperbolicIso hP≪≫a.iso≪≫(freeHyperbolicIso hP).symm

set_option backward.isDefEq.respectTransparency false in
theorem freeUnitaryOfMatrix_isometry (a : MatrixHyperbolicUnitary R ι) :
    IsFormationIsometry d (freeUnitaryOfMatrix hP a) := by
  let W := freeHyperbolicIso hP
  let V := a.iso
  have hV : projectiveAdjoint d V.hom≫standardFreePairing (P:=P)≫V.hom=standardFreePairing (P:=P) := by
    apply projectiveMorphismMatrix_injective
    rw [projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp]
    have hAdj : projectiveMorphismMatrix (projectiveAdjoint d V.hom) =
        (projectiveMorphismMatrix V.hom)ᴴ := rfl
    rw [hAdj]
    change a.forward*(freeHyperbolicPairing : Matrix (ι⊕ι) (ι⊕ι) R)*a.forwardᴴ=freeHyperbolicPairing
    exact a.pairing
  change projectiveAdjoint d (W.hom≫V.hom≫W.inv)≫formationHyperbolicPairing d P≫W.hom≫V.hom≫W.inv=_
  rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d W.inv≫(projectiveAdjoint d V.hom≫
      (projectiveAdjoint d W.hom≫formationHyperbolicPairing d P≫W.hom)≫V.hom)≫W.inv := by
        simp only [Category.assoc]
    _ = _ := by rw [freeHyperbolicIso_pairing hP,hV,freeHyperbolicIso_inverse_pairing]

end Novikov
