module

public import Novikov.LFormationCanonicalMatrix
public import Novikov.LFormationFree
public import Novikov.SurgeryOddLower

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Classical

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [Ring R] [Algebra ℂ R] [StarRing R]

local instance formationRepresentationLinear : CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : R) (f : R)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : R) (f : R)

set_option backward.isDefEq.respectTransparency false in
theorem ringL_one_generator_free_double (p : SymmetricPoincareComplex (ringAdjoint R) 1) :
    ∃ (P : Karoubi (RingFree R)) (b : MatrixHyperbolicUnitary R P.X.ι),
      freeMatrixFormation b=2•symmetricLClass (ringAdjoint R) p := by
  have H : ProjectiveHomUniqueHalf (C:=RingFree R) := karoubiComplexUniqueHalf (C:=RingFree R)
  obtain ⟨q,hq,hs,hz,hpq⟩ := ringProjectiveL_one_formation p
  obtain ⟨s,k,hs₀,hk,hi,hsk,hE⟩ := degreeOnePoincare_equivalent_formation (ringAdjoint R) q hq hs hz
  let a : SplitFormation (ringAdjoint R) (q.chain.X 1) (q.chain.X 0) :=
    ⟨q.chain.d 1 0,(q.structureData.chainMap (ringAdjoint R)).f 0,s,k,hs₀,hk,hi,hsk⟩
  have ha : symmetricLClass (ringAdjoint R) p=a.lClass := hpq.trans (symmetricLClass_equivalent (ringAdjoint R) q a.complex hE)
  obtain ⟨P,U,hU,hclass⟩ := SplitFormation.exists_free_unitary_double (ringAdjoint R) a H
  let F := formationFreeObject P
  have hF : projectiveMatrix F=1 := projectiveMatrix_free F rfl
  let b := freeMatrixOfUnitary hF U hU
  refine ⟨F,b,?_⟩
  rw [← freeFormationOfMatrix_class_canonical hF,freeFormationOfMatrix_extract_class,hclass,← ha]

end Novikov
