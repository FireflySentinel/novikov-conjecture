module

public import Novikov.LFormationUnitaryModel
public import Novikov.BanachMilnorCategory
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [Ring R] [StarRing R]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "d" => ringAdjoint R

abbrev formationMatrixFreeObject (ι : Type) [Fintype ι] : Karoubi (RingFree R) where
  X := freeMatrixObject ι
  p := 𝟙 _
  idem := Category.id_comp _

theorem projectiveMatrix_dual (P : Karoubi (RingFree R)) :
    projectiveMatrix (projectiveDualObj d P)=(projectiveMatrix P)ᴴ := rfl

omit [StarRing R] in
theorem projectiveMatrix_free (P : Karoubi (RingFree R)) (h : P.p=𝟙 P.X) :
    projectiveMatrix P=1 := by
  unfold projectiveMatrix
  rw [h]
  exact matrixOfMorphism_id (Equiv.refl P.X.ι)

omit [StarRing R] in
theorem matrix_one_decEq_independent {κ : Type} (d₁ d₂ : DecidableEq κ) :
    (@Matrix.one κ R d₁ _ _).one = (@Matrix.one κ R d₂ _ _).one := by
  have h : d₁=d₂ := Subsingleton.elim _ _
  subst d₂
  rfl

omit [StarRing R] in
theorem formationMatrixFreeObject_matrix (ι : Type) [Fintype ι] :
    projectiveMatrix (formationMatrixFreeObject (R:=R) ι)=1 := by
  exact projectiveMatrix_free _ rfl

variable {P : Karoubi (RingFree R)} (hP : projectiveMatrix P=1)

include hP

local notation "ι" => P.X.ι
local notation "E" => formationMatrixFreeObject (R:=R) (ι⊕ι)

theorem projectiveMatrix_dual_free : projectiveMatrix (projectiveDualObj d P)=1 := by
  rw [projectiveMatrix_dual,hP,conjTranspose_one]
  rfl

omit hP in
omit [StarRing R] in
def projectiveMorphismOfFreeMatrix {U V : Karoubi (RingFree R)}
    (hU : projectiveMatrix U=1) (hV : projectiveMatrix V=1) (a : Matrix V.X.ι U.X.ι R) : U⟶V :=
  projectiveMorphismOfMatrix a (by rw [hU,hV,Matrix.one_mul,Matrix.mul_one])

set_option backward.isDefEq.respectTransparency false in
def freeHyperbolicLeft : projectiveDualObj d P ⟶ E :=
  projectiveMorphismOfFreeMatrix (projectiveMatrix_dual_free hP) (projectiveMatrix_free E rfl)
    (fromRows (1 : Matrix ι ι R) (0 : Matrix ι ι R))

set_option backward.isDefEq.respectTransparency false in
def freeHyperbolicRight : P ⟶ E :=
  projectiveMorphismOfFreeMatrix hP (projectiveMatrix_free E rfl)
    (fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R))

set_option backward.isDefEq.respectTransparency false in
def freeHyperbolicFst : E ⟶ projectiveDualObj d P :=
  projectiveMorphismOfFreeMatrix (projectiveMatrix_free E rfl) (projectiveMatrix_dual_free hP)
    (fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι R))

set_option backward.isDefEq.respectTransparency false in
def freeHyperbolicSnd : E ⟶ P :=
  projectiveMorphismOfFreeMatrix (projectiveMatrix_free E rfl) hP
    (fromCols (0 : Matrix ι ι R) (1 : Matrix ι ι R))

set_option backward.isDefEq.respectTransparency false in
theorem freeHyperbolicLeft_fst : freeHyperbolicLeft hP≫freeHyperbolicFst hP=𝟙 (projectiveDualObj d P) := by
  apply projectiveMorphismMatrix_injective
  change fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι R) * fromRows (1 : Matrix ι ι R) (0 : Matrix ι ι R) =
    projectiveMatrix (projectiveDualObj d P)
  rw [fromCols_mul_fromRows,projectiveMatrix_dual_free hP]
  simp only [one_mul,zero_mul,add_zero]

omit [StarRing R] in
theorem freeHyperbolicRight_snd : freeHyperbolicRight hP≫freeHyperbolicSnd hP=𝟙 P := by
  apply projectiveMorphismMatrix_injective
  change fromCols (0 : Matrix ι ι R) (1 : Matrix ι ι R) * fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R)=projectiveMatrix P
  rw [fromCols_mul_fromRows,hP]
  simp

theorem freeHyperbolicRight_fst : freeHyperbolicRight hP≫freeHyperbolicFst hP=0 := by
  apply projectiveMorphismMatrix_injective
  change fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι R) * fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R)=0
  rw [fromCols_mul_fromRows]
  simp

theorem freeHyperbolicLeft_snd : freeHyperbolicLeft hP≫freeHyperbolicSnd hP=0 := by
  apply projectiveMorphismMatrix_injective
  change fromCols (0 : Matrix ι ι R) (1 : Matrix ι ι R) * fromRows (1 : Matrix ι ι R) (0 : Matrix ι ι R)=0
  rw [fromCols_mul_fromRows]
  simp

theorem freeHyperbolic_total :
    freeHyperbolicFst hP≫freeHyperbolicLeft hP+freeHyperbolicSnd hP≫freeHyperbolicRight hP=𝟙 E := by
  apply projectiveMorphismMatrix_injective
  change fromRows (1 : Matrix ι ι R) (0 : Matrix ι ι R) * fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι R) +
    fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R) * fromCols (0 : Matrix ι ι R) (1 : Matrix ι ι R)=projectiveMatrix E
  rw [projectiveMatrix_free E rfl,fromRows_mul_fromCols,fromRows_mul_fromCols]
  simp only [one_mul,zero_mul,mul_zero,fromBlocks_add,add_zero,zero_add,fromBlocks_one]
  exact matrix_one_decEq_independent (R:=R) (κ:=ι⊕ι) _ _

def freeHyperbolicIso : formationHyperbolicObject d P≅E where
  hom := biprod.desc (freeHyperbolicLeft hP) (freeHyperbolicRight hP)
  inv := biprod.lift (freeHyperbolicFst hP) (freeHyperbolicSnd hP)
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inl_fst,
          freeHyperbolicLeft_fst]
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inl_snd,
          freeHyperbolicLeft_snd]
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inr_fst,
          freeHyperbolicRight_fst]
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inr_snd,
          freeHyperbolicRight_snd]
  inv_hom_id := by rw [biprod.lift_desc,freeHyperbolic_total]

theorem freeHyperbolicIso_left : biprod.inl≫(freeHyperbolicIso hP).hom=freeHyperbolicLeft hP := biprod.inl_desc _ _
theorem freeHyperbolicIso_right : biprod.inr≫(freeHyperbolicIso hP).hom=freeHyperbolicRight hP := biprod.inr_desc _ _

end Novikov
