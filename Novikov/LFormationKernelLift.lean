module

public import Novikov.LFormationMatrixGroup
public import Novikov.LTheory

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov

open LTheory

variable {B C : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  {κ : Type} [Fintype κ] (f : B →⋆ₐ[ℂ] C)

omit [StarModule ℂ C] in
theorem formationKernelMap_one : kernelUnitizationMap f 1=1 :=
  map_one (Unitization.starLift (NonUnitalStarSubalgebraClass.subtype (kernelAlgebra f)))

abbrev formationKernelScalarEq (b : Matrix (κ⊕κ) (κ⊕κ) B) :=
  b.map (NonUnitalStarRingHom.ofClass f)=(1 : Matrix (κ⊕κ) (κ⊕κ) C)

def formationLiftKernelMatrix (b : Matrix (κ⊕κ) (κ⊕κ) B) (h : formationKernelScalarEq f b) :
    Matrix (κ⊕κ) (κ⊕κ) (Unitization ℂ (kernelAlgebra f)) :=
  liftKernelMatrix f b 1 (h.trans (formationMatrix_map_one (scalarStar C) (map_one (StarAlgHom.ofId ℂ C))).symm)

omit [Fintype κ] in
@[simp] theorem formationLiftKernelMatrix_map (b : Matrix (κ⊕κ) (κ⊕κ) B) (h : formationKernelScalarEq f b) :
    (formationLiftKernelMatrix f b h).map (kernelUnitizationMap f)=b :=
  liftKernelMatrix_map _ _ _ _

omit [StarModule ℂ B] [Fintype κ] in
@[simp] theorem formationLiftKernelMatrix_aug (b : Matrix (κ⊕κ) (κ⊕κ) B) (h : formationKernelScalarEq f b) :
    (formationLiftKernelMatrix f b h).map (augmentation (kernelAlgebra f))=1 :=
  liftKernelMatrix_aug _ _ _ _

variable [Nontrivial C]

def MatrixHyperbolicUnitary.liftKernel (a : MatrixHyperbolicUnitary B κ)
    (hF : formationKernelScalarEq f a.forward) (hB : formationKernelScalarEq f a.backward) :
    MatrixHyperbolicUnitary (Unitization ℂ (kernelAlgebra f)) κ := by
  let u := formationLiftKernelMatrix f a.forward hF
  let v := formationLiftKernelMatrix f a.backward hB
  let g := kernelUnitizationMap f
  have hg : Function.Injective g := kernelUnitization_injective f
  have hu : u.map g=a.forward := formationLiftKernelMatrix_map _ _ _
  have hv : v.map g=a.backward := formationLiftKernelMatrix_map _ _ _
  refine ⟨u,v,?_,?_,?_⟩
  · apply Matrix.map_injective hg
    change (v*u).map g=(1 : Matrix (κ⊕κ) (κ⊕κ) _).map g
    rw [Matrix.map_mul,hu,hv,formationMatrix_map_one g (formationKernelMap_one f),a.inv_mul]
  · apply Matrix.map_injective hg
    change (u*v).map g=(1 : Matrix (κ⊕κ) (κ⊕κ) _).map g
    rw [Matrix.map_mul,hu,hv,formationMatrix_map_one g (formationKernelMap_one f),a.mul_inv]
  · apply Matrix.map_injective hg
    change (u*freeHyperbolicPairing*uᴴ).map g=freeHyperbolicPairing.map g
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.conjTranspose_map g (map_star g),hu,
      formationMatrix_map_hyperbolic g (formationKernelMap_one f),a.pairing]

theorem MatrixHyperbolicUnitary.liftKernel_map (a : MatrixHyperbolicUnitary B κ)
    (hF : formationKernelScalarEq f a.forward) (hB : formationKernelScalarEq f a.backward) :
    (a.liftKernel f hF hB).map (kernelUnitizationMap f) (formationKernelMap_one f)=a := by
  apply MatrixHyperbolicUnitary.ext_data
  · exact formationLiftKernelMatrix_map f a.forward hF
  · exact formationLiftKernelMatrix_map f a.backward hB

theorem MatrixHyperbolicUnitary.liftKernel_aug (a : MatrixHyperbolicUnitary B κ)
    (hF : formationKernelScalarEq f a.forward) (hB : formationKernelScalarEq f a.backward) :
    (a.liftKernel f hF hB).map (augmentation (kernelAlgebra f)) rfl=MatrixHyperbolicUnitary.one := by
  apply MatrixHyperbolicUnitary.ext_data
  · exact formationLiftKernelMatrix_aug f a.forward hF
  · exact formationLiftKernelMatrix_aug f a.backward hB

end Novikov
