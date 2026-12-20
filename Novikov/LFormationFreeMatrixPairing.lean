module

public import Novikov.LFormationFreeMatrix
public import Novikov.WittPolar

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [Ring R] [StarRing R]
  {P : Karoubi (RingFree R)} (hP : projectiveMatrix P=1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "d" => ringAdjoint R
local notation "ι" => P.X.ι
local notation "E" => formationMatrixFreeObject (R:=R) (ι⊕ι)

set_option backward.isDefEq.respectTransparency false in
include hP in
theorem projectiveMatrix_doubleDualIso_free :
    projectiveMorphismMatrix (eqToHom (projectiveDualObj_dual d P))=(1 : Matrix ι ι R) := by
  have hh : (eqToHom (projectiveDualObj_dual d P)).f = P.p := by
    rw [Karoubi.eqToHom_f]
    change (ringAdjoint R).adj P.X P.X ((ringAdjoint R).adj P.X P.X P.p)≫eqToHom (rfl : P.X=P.X)=P.p
    rw [eqToHom_refl,Category.comp_id,(ringAdjoint R).adj_adj]
  exact congrArg matrixHom hh |>.trans hP

set_option backward.isDefEq.respectTransparency false in
theorem freeHyperbolicIso_pairing_matrix :
    projectiveMorphismMatrix
      (projectiveAdjoint d (freeHyperbolicIso hP).hom≫formationHyperbolicPairing d P≫(freeHyperbolicIso hP).hom)=
      (freeHyperbolicPairing : Matrix (ι⊕ι) (ι⊕ι) R) := by
  let W := (freeHyperbolicIso hP).hom
  let L := freeHyperbolicLeft hP
  let R₀ := freeHyperbolicRight hP
  let l : projectiveDualObj d P⟶formationHyperbolicObject d P := biprod.inl
  let r : P⟶formationHyperbolicObject d P := biprod.inr
  have hl : l≫W=L := freeHyperbolicIso_left hP
  have hr : r≫W=R₀ := freeHyperbolicIso_right hP
  have he : projectiveAdjoint d W≫formationHyperbolicPairing d P≫W =
      projectiveAdjoint d R₀≫L+projectiveAdjoint d L≫eqToHom (projectiveDualObj_dual d P)≫R₀ := by
    change projectiveAdjoint d W≫(projectiveAdjoint d r≫l+
      projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d P)≫r)≫W=_
    rw [add_comp,comp_add]
    simp only [Category.assoc]
    rw [hl,hr,← Category.assoc (projectiveAdjoint d W),
      ← Category.assoc (projectiveAdjoint d W),← projectiveAdjoint_comp,← projectiveAdjoint_comp,
      hl,hr]
  rw [he]
  change (fromRows (1 : Matrix ι ι R) (0 : Matrix ι ι R))*(fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R))ᴴ+
    (fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R))*(show Matrix ι ι R from projectiveMorphismMatrix (P:=projectiveDualObj d (projectiveDualObj d P)) (Q:=P) (eqToHom (projectiveDualObj_dual d P)))*
      (fromRows (1 : Matrix ι ι R) (0 : Matrix ι ι R))ᴴ=_
  rw [projectiveMatrix_doubleDualIso_free hP,Matrix.mul_one,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_zero,conjTranspose_one,
    fromRows_mul_fromCols,fromRows_mul_fromCols]
  simp only [mul_one,mul_zero,fromBlocks_add,zero_add,add_zero]
  rfl

end Novikov
