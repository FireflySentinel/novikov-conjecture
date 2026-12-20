module

public import Novikov.LFormationKernelLift

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov

open LTheory

variable {B C : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  {κ : Type} [Fintype κ] (f : B →⋆ₐ[ℂ] C) (s : C →⋆ₐ[ℂ] B)

abbrev formationQuotient := NonUnitalStarRingHom.ofClass f
abbrev formationSection := NonUnitalStarRingHom.ofClass s

def MatrixHyperbolicUnitary.scalarCorrection (a : MatrixHyperbolicUnitary B κ) : MatrixHyperbolicUnitary B κ :=
  a.mul (((a.map (formationQuotient f) (map_one f)).map (formationSection s) (map_one s)).inv)

variable (hs : f.comp s=StarAlgHom.id ℂ C)

include hs in
omit [Fintype κ] [StarModule ℂ B] [StarModule ℂ C] in
theorem formationSection_map_matrix (M : Matrix (κ⊕κ) (κ⊕κ) C) :
    (M.map (formationSection s)).map (formationQuotient f)=M := by
  ext i j
  exact DFunLike.congr_fun hs (M i j)

include hs in
omit [StarModule ℂ B] [StarModule ℂ C] in
theorem MatrixHyperbolicUnitary.scalarCorrection_forward (a : MatrixHyperbolicUnitary B κ) :
    formationKernelScalarEq f (a.scalarCorrection f s).forward := by
  change (a.forward*((a.backward.map (formationQuotient f)).map (formationSection s))).map (formationQuotient f)=1
  rw [Matrix.map_mul,formationSection_map_matrix f s hs]
  exact (a.map (formationQuotient f) (map_one f)).mul_inv

include hs in
omit [StarModule ℂ B] [StarModule ℂ C] in
theorem MatrixHyperbolicUnitary.scalarCorrection_backward (a : MatrixHyperbolicUnitary B κ) :
    formationKernelScalarEq f (a.scalarCorrection f s).backward := by
  change (((a.forward.map (formationQuotient f)).map (formationSection s))*a.backward).map (formationQuotient f)=1
  rw [Matrix.map_mul,formationSection_map_matrix f s hs]
  exact (a.map (formationQuotient f) (map_one f)).mul_inv

variable [Nontrivial C]

def MatrixHyperbolicUnitary.relativeLift (a : MatrixHyperbolicUnitary B κ) :
    MatrixHyperbolicUnitary (Unitization ℂ (kernelAlgebra f)) κ :=
  (a.scalarCorrection f s).liftKernel f (a.scalarCorrection_forward f s hs) (a.scalarCorrection_backward f s hs)

theorem MatrixHyperbolicUnitary.relativeLift_map (a : MatrixHyperbolicUnitary B κ) :
    (a.relativeLift f s hs).map (kernelUnitizationMap f) (formationKernelMap_one f)=a.scalarCorrection f s :=
  MatrixHyperbolicUnitary.liftKernel_map _ _ _ _

theorem MatrixHyperbolicUnitary.relativeLift_aug (a : MatrixHyperbolicUnitary B κ) :
    (a.relativeLift f s hs).map (augmentation (kernelAlgebra f)) rfl=MatrixHyperbolicUnitary.one :=
  MatrixHyperbolicUnitary.liftKernel_aug _ _ _ _

end Novikov
