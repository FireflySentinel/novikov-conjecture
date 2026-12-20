module

public import Novikov.LFormationData
public import Novikov.LFormationComparison
public import Novikov.LOneStrictComplex

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {d : AdditiveAdjoint C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P Q P' Q' : Karoubi C}

def strictComplex (a : SplitFormation d P Q) : StrictOddComplex d where
  complex := a.complex
  transpose := formationPairing_symmetric d a.differential a.pairing
  higher_zero _ := rfl

theorem strictComplex_sum_support (a : SplitFormation d P Q) (b : SplitFormation d P' Q')
    (i : ℤ) (hi : i≠0) (hj : i≠1) :
    IsZero ((StrictOddComplex.sum d a.strictComplex b.strictComplex).complex.chain.X i) := by
  change IsZero ((formationChain a.differential).X i ⊞ (formationChain b.differential).X i)
  exact (biprod_isZero_iff _ _).mpr
    ⟨formationChain_isZero a.differential hi hj,formationChain_isZero b.differential hi hj⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_sum (a : SplitFormation d P Q) (b : SplitFormation d P' Q') :
    ∃ c : SplitFormation d (P⊞P') (Q⊞Q'),
      c.lClass=a.lClass+b.lClass := by
  let r := StrictOddComplex.sum d a.strictComplex b.strictComplex
  obtain ⟨s,k,hs,hk,hi,hsk,h⟩ := degreeOnePoincare_equivalent_formation d r.complex
    (strictComplex_sum_support a b) r.transpose r.higher_zero
  let c : SplitFormation d (P⊞P') (Q⊞Q') :=
    ⟨r.complex.chain.d 1 0,(r.complex.structureData.chainMap d).f 0,s,k,hs,hk,hi,hsk⟩
  refine ⟨c,?_⟩
  change symmetricLClass d c.complex=symmetricLClass d a.complex+symmetricLClass d b.complex
  have h₁ := symmetricLClass_equivalent d r.complex c.complex h
  have h₂ := symmetricLClass_sum d a.complex b.complex r.complex
    (StrictOddComplex.sum_orthogonal d a.strictComplex b.strictComplex)
  exact h₁.symm.trans h₂

def sum (a : SplitFormation d P Q) (b : SplitFormation d P' Q') :
    SplitFormation d (P⊞P') (Q⊞Q') := (exists_sum a b).choose

theorem sum_class (a : SplitFormation d P Q) (b : SplitFormation d P' Q') :
    (a.sum b).lClass=a.lClass+b.lClass := (exists_sum a b).choose_spec

end Novikov.AdditiveAdjoint.SplitFormation
