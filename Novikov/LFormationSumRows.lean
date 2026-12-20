module

public import Novikov.LFormationSum
public import Novikov.LFormationDualSum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {d : AdditiveAdjoint C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P Q P' Q' : Karoubi C} (a : SplitFormation d P Q) (b : SplitFormation d P' Q')

abbrev strictSum := StrictOddComplex.sum d a.strictComplex b.strictComplex

set_option backward.isDefEq.respectTransparency false in
theorem strictSum_differential :
    (a.strictSum b).complex.chain.d 1 0=biprod.map a.differential b.differential := by
  let X := formationChain a.differential
  let Y := formationChain b.differential
  change (binaryChain X Y).d 1 0=_
  apply biprod.hom_ext
  · change extensionDifferential (splitExtensionDatum X Y) 1 0≫biprod.fst=_
    rw [extensionDifferential_fst]
    change biprod.fst≫(formationChain a.differential).d 1 0+biprod.snd≫0=
      biprod.map a.differential b.differential≫(biprod.fst : Q⊞Q' ⟶ Q)
    rw [formationChain_d,comp_zero,add_zero,biprod.map_fst]
    rfl
  · change extensionDifferential (splitExtensionDatum X Y) 1 0≫biprod.snd=_
    rw [extensionDifferential_snd]
    change biprod.snd≫(formationChain b.differential).d 1 0=
      biprod.map a.differential b.differential≫(biprod.snd : Q⊞Q' ⟶ Q')
    rw [formationChain_d,biprod.map_snd]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem strictSum_pairing :
    ((a.strictSum b).complex.structureData.chainMap d).f 0=
      (formationDualBiprodIso d P P').hom≫biprod.map a.pairing b.pairing := by
  change projectiveAdjoint d (biprod.inl : P ⟶ P⊞P')≫
      formationPairing d a.differential a.pairing ⟨(1,0),rfl⟩≫biprod.inl+
    projectiveAdjoint d (biprod.inr : P' ⟶ P⊞P')≫
      formationPairing d b.differential b.pairing ⟨(1,0),rfl⟩≫biprod.inr=_
  rw [formationPairing_one_zero,formationPairing_one_zero]
  apply biprod.hom_ext
  · simp only [add_comp,Category.assoc,biprod.inl_fst,biprod.inr_fst,comp_zero,add_zero,
      Category.comp_id]
    change projectiveAdjoint d (biprod.inl : P ⟶ P⊞P')≫a.pairing=
      (formationDualBiprodIso d P P').hom≫biprod.map a.pairing b.pairing≫(biprod.fst : Q⊞Q' ⟶ Q)
    rw [biprod.map_fst]
    exact (biprod.lift_fst_assoc _ _ _).symm
  · simp only [add_comp,Category.assoc,biprod.inl_snd,biprod.inr_snd,comp_zero,zero_add,
      Category.comp_id]
    change projectiveAdjoint d (biprod.inr : P' ⟶ P⊞P')≫b.pairing=
      (formationDualBiprodIso d P P').hom≫biprod.map a.pairing b.pairing≫(biprod.snd : Q⊞Q' ⟶ Q')
    rw [biprod.map_snd]
    exact (biprod.lift_snd_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
theorem exists_sum_rows :
    ∃ c : SplitFormation d (P⊞P') (Q⊞Q'),
      c.differential=biprod.map a.differential b.differential ∧
      c.pairing=(formationDualBiprodIso d P P').hom≫biprod.map a.pairing b.pairing ∧
      c.lClass=a.lClass+b.lClass := by
  let r := a.strictSum b
  obtain ⟨s,k,hs,hk,hi,hsk,h⟩ := degreeOnePoincare_equivalent_formation d r.complex
    (strictComplex_sum_support a b) r.transpose r.higher_zero
  let c : SplitFormation d (P⊞P') (Q⊞Q') :=
    ⟨r.complex.chain.d 1 0,(r.complex.structureData.chainMap d).f 0,s,k,hs,hk,hi,hsk⟩
  refine ⟨c,a.strictSum_differential b,a.strictSum_pairing b,?_⟩
  exact (symmetricLClass_equivalent d r.complex c.complex h).symm.trans
    (symmetricLClass_sum d a.complex b.complex r.complex
      (StrictOddComplex.sum_orthogonal d a.strictComplex b.strictComplex))

end Novikov.AdditiveAdjoint.SplitFormation
