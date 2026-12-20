module

public import Novikov.LFormationLocalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix Filter
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  {P Q S : Karoubi (RingFree R)}

def formationRealScale (r : ℝ) (a : P⟶Q) : P⟶Q :=
  projectiveMorphismOfMatrix ((r:ℂ) • projectiveMorphismMatrix a) (by
    rw [Matrix.mul_smul,Matrix.smul_mul,projectiveMorphismMatrix_sandwich])

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_matrix (r : ℝ) (a : P⟶Q) :
    projectiveMorphismMatrix (formationRealScale r a)=(r:ℂ) • projectiveMorphismMatrix a := rfl

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_comp (r : ℝ) (a : P⟶Q) (b : Q⟶S) :
    formationRealScale r a≫b=formationRealScale r (a≫b) := by
  apply projectiveMorphismMatrix_injective
  rw [projectiveMorphismMatrix_comp,formationRealScale_matrix,formationRealScale_matrix,projectiveMorphismMatrix_comp,Matrix.mul_smul]

omit [StarModule ℂ R] [StarRing R] in
theorem comp_formationRealScale (r : ℝ) (a : P⟶Q) (b : Q⟶S) :
    a≫formationRealScale r b=formationRealScale r (a≫b) := by
  apply projectiveMorphismMatrix_injective
  rw [projectiveMorphismMatrix_comp,formationRealScale_matrix,formationRealScale_matrix,projectiveMorphismMatrix_comp,Matrix.smul_mul]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_add (r s : ℝ) (a : P⟶Q) :
    formationRealScale r a+formationRealScale s a=formationRealScale (r+s) a := by
  apply projectiveMorphismMatrix_injective
  change (r:ℂ)•projectiveMorphismMatrix a+(s:ℂ)•projectiveMorphismMatrix a=((r+s:ℝ):ℂ)•projectiveMorphismMatrix a
  rw [Complex.ofReal_add,add_smul]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_add_hom (r : ℝ) (a b : P⟶Q) :
    formationRealScale r (a+b)=formationRealScale r a+formationRealScale r b := by
  apply projectiveMorphismMatrix_injective
  change (r:ℂ)•(projectiveMorphismMatrix a+projectiveMorphismMatrix b)=_
  exact smul_add _ _ _

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_mul (r s : ℝ) (a : P⟶Q) :
    formationRealScale r (formationRealScale s a)=formationRealScale (r*s) a := by
  apply projectiveMorphismMatrix_injective
  simp only [formationRealScale_matrix,smul_smul,Complex.ofReal_mul]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_zero (a : P⟶Q) : formationRealScale 0 a=0 := by
  apply projectiveMorphismMatrix_injective
  simp only [formationRealScale_matrix,Complex.ofReal_zero,zero_smul]
  rfl

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_one (a : P⟶Q) : formationRealScale 1 a=a := by
  apply projectiveMorphismMatrix_injective
  simp only [formationRealScale_matrix,Complex.ofReal_one,one_smul]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_zeroHom (r : ℝ) : formationRealScale r (0 : P⟶Q)=0 := by
  apply projectiveMorphismMatrix_injective
  change (r:ℂ)•(0 : Matrix Q.X.ι P.X.ι R)=0
  exact smul_zero _

omit [StarModule ℂ R] [StarRing R] in
theorem formationRealScale_neg (r : ℝ) (a : P⟶Q) : formationRealScale (-r) a= -formationRealScale r a := by
  apply projectiveMorphismMatrix_injective
  change ((-r:ℝ):ℂ)•projectiveMorphismMatrix a= -((r:ℂ)•projectiveMorphismMatrix a)
  rw [Complex.ofReal_neg,neg_smul]

theorem projectiveAdjoint_realScale (r : ℝ) (a : P⟶Q) :
    projectiveAdjoint (ringAdjoint R) (formationRealScale r a)=
      formationRealScale r (projectiveAdjoint (ringAdjoint R) a) := by
  apply projectiveMorphismMatrix_injective
  change ((r:ℂ)•projectiveMorphismMatrix a)ᴴ=(r:ℂ)•(projectiveMorphismMatrix a)ᴴ
  rw [Matrix.conjTranspose_smul]
  simp

section Continuous

variable {T : Type} [NormedRing T] [NormedAlgebra ℂ T] [StarRing T]
  {X Y : Karoubi (RingFree T)} {Z : Type*} [TopologicalSpace Z]

omit [StarRing T] [TopologicalSpace Z] in
theorem MatrixHomTendsto_realScale {f : Z → ℝ} {r : ℝ} {l : Filter Z}
    (hf : Tendsto f l (𝓝 r)) (a : X⟶Y) :
    MatrixHomTendsto (fun z => formationRealScale (f z) a) l (formationRealScale r a) := by
  change Tendsto (fun z => ((f z : ℝ):ℂ)•projectiveMorphismMatrix a) l
    (𝓝 ((r:ℂ)•projectiveMorphismMatrix a))
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hf).smul tendsto_const_nhds

end Continuous

end Novikov
