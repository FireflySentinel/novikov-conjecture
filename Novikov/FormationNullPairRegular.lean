module

public import Novikov.FormationPairShearedSplit
public import Novikov.LOneCancellation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P Q : Karoubi C}

set_option backward.isDefEq.respectTransparency false in
theorem exists_formationBoundaryRows (a : SplitFormation d P Q)
    (x : SymmetricPoincareComplex d 1) (hx : x=a.complex) :
    ∃ (u : P≅x.chain.X 1) (v : Q≅x.chain.X 0),
      (a.changeBasis u v).differential=x.chain.d 1 0 ∧
      (a.changeBasis u v).pairing=x.structureData.leading ⟨(1,0),rfl⟩ := by
  subst x
  refine ⟨Iso.refl P,Iso.refl Q,?_,?_⟩
  · change 𝟙 P≫a.differential≫𝟙 Q=(formationChain a.differential).d 1 0
    rw [Category.id_comp,Category.comp_id,formationChain_d]
  · change projectiveAdjoint d (𝟙 P)≫a.pairing≫𝟙 Q=
      formationPairing d a.differential a.pairing ⟨(1,0),rfl⟩
    rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id,formationPairing_one_zero]

set_option backward.isDefEq.respectTransparency false in
theorem exists_formationNullPairRegular (a : SplitFormation d P Q)
    (H : ProjectiveHomUniqueHalf (C:=C)) (ha : a.lClass=0) :
    ∃ (p : SymmetricPoincarePair d 2) (u : P≅p.boundaryChain.X 1) (v : Q≅p.boundaryChain.X 0)
      (hJ : pairingTranspose d (formationPairMiddle d p)=-formationPairMiddle d p),
        ∃ r : p.boundaryChain.X 0⊞(projectiveDualObj d (p.chain.X 2)⊞p.chain.X 1) ⟶
            p.boundaryChain.X 1⊞(projectiveDualObj d (p.chain.X 1)⊞p.chain.X 2),
          let b := formationPairSheared d p (a.changeBasis u v) hJ
          b.differential≫r≫b.differential=b.differential := by
  obtain ⟨p,hp⟩ := StrictOddComplex.actual_nullCobordant_of_symmetricLClass_zero d H
    a.strictComplex ha
  let p₀ : StrictOddComplex d :=
    ⟨p.boundary d,hp.symm ▸ a.strictComplex.transpose,hp.symm ▸ a.strictComplex.higher_zero⟩
  let q := strictRelativePoincarePair d H p p₀.transpose p₀.higher_zero
  have hq : q.boundary d=a.complex := hp
  have hs : gradedTranspose d q.chain 2 q.relativeStructure.leading=q.relativeStructure.leading :=
    averagedRelativeLeading_transpose d H p.relativeStructure
  obtain ⟨u,v,hf,hb⟩ := exists_formationBoundaryRows d a (q.boundary d) hq
  let hJ := formationPairMiddle_skew d q hs
  refine ⟨q,u,v,hJ,?_⟩
  exact formationPairSheared_regular d q (a.changeBasis u v) hf hb hJ

end Novikov.AdditiveAdjoint
