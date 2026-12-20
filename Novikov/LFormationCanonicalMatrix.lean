module

public import Novikov.LFormationUnitaryRow
public import Novikov.LFormationChangeBasis

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [Ring R] [StarRing R]
  {P : Karoubi (RingFree R)} (hP : projectiveMatrix P=1)

local notation "ι" => P.X.ι
local notation "P₀" => formationMatrixFreeObject (R:=R) ι

set_option backward.isDefEq.respectTransparency false in
def formationCanonicalIso : P≅P₀ where
  hom := projectiveMorphismOfFreeMatrix hP (projectiveMatrix_free P₀ rfl) (1 : Matrix ι ι R)
  inv := projectiveMorphismOfFreeMatrix (projectiveMatrix_free P₀ rfl) hP (1 : Matrix ι ι R)
  hom_inv_id := projectiveMorphismMatrix_injective (by change (1 : Matrix ι ι R)*1=projectiveMatrix P; rw [hP,one_mul])
  inv_hom_id := projectiveMorphismMatrix_injective (by
    change (1 : Matrix ι ι R)*1=projectiveMatrix P₀
    rw [projectiveMatrix_free P₀ rfl,one_mul])

def freeMatrixFormation {κ : Type} [Fintype κ]
    (a : MatrixHyperbolicUnitary R κ) : RingL R 1 :=
  (freeFormationOfMatrix (P:=formationMatrixFreeObject (R:=R) κ)
    (projectiveMatrix_free _ rfl) a).lClass

set_option backward.isDefEq.respectTransparency false in
theorem freeFormationOfMatrix_class_canonical (a : MatrixHyperbolicUnitary R ι) :
    (freeFormationOfMatrix hP a).lClass=freeMatrixFormation a := by
  let u := formationCanonicalIso hP
  let v := formationAdjointIso (ringAdjoint R) u.symm
  let x := freeFormationOfMatrix hP a
  let y := freeFormationOfMatrix (P:=P₀) (projectiveMatrix_free _ rfl) a
  change x.lClass=y.lClass
  have hu : projectiveMorphismMatrix u.hom=(1 : Matrix ι ι R) := rfl
  have hv : projectiveMorphismMatrix v.hom=(1 : Matrix ι ι R) := by
    change (1 : Matrix ι ι R)ᴴ=1
    rw [conjTranspose_one]
  have hda : projectiveMorphismMatrix (projectiveAdjoint (ringAdjoint R) u.hom)=(1 : Matrix ι ι R) := by
    change (1 : Matrix ι ι R)ᴴ=1
    rw [conjTranspose_one]
  apply basis_class x y u v
  · apply projectiveMorphismMatrix_injective
    rw [projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp,hu,hv,Matrix.mul_one,Matrix.one_mul]
    exact (freeFormationOfMatrix_differential (P:=P₀) (projectiveMatrix_free P₀ rfl) a).trans (freeFormationOfMatrix_differential hP a).symm
  · apply projectiveMorphismMatrix_injective
    rw [projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp,hda,hv,Matrix.mul_one,Matrix.one_mul]
    exact (freeFormationOfMatrix_pairing hP a).trans (freeFormationOfMatrix_pairing (P:=P₀) (projectiveMatrix_free P₀ rfl) a).symm

end Novikov
