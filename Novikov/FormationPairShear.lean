module

public import Novikov.FormationPairBlock
public import Novikov.FormationLowerTranspose
public import Novikov.LFormationSumRows

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 2)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "P" => p.boundaryChain.X 1
local notation "Q" => p.boundaryChain.X 0
local notation "D₁" => p.chain.X 1
local notation "D₂" => p.chain.X 2
local notation "E" => projectiveDualObj d D₁⊞D₂
local notation "F" => projectiveDualObj d D₂⊞D₁
local notation "A" => P⊞E

abbrev formationPairProjectionP : A⟶P := biprod.fst
abbrev formationPairProjectionU : A⟶projectiveDualObj d D₁ := biprod.snd≫biprod.fst
abbrev formationPairProjectionV : A⟶D₂ := biprod.snd≫biprod.snd

local notation "a₀" => formationPairProjectionP d p
local notation "a₁" => formationPairProjectionU d p
local notation "a₂" => formationPairProjectionV d p

abbrev formationPairCross : A⟶projectiveDualObj d A :=
  a₀≫p.inclusion.f 1≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁

abbrev formationPairInterior : A⟶projectiveDualObj d A :=
  a₂≫p.chain.d 2 1≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁

abbrev formationPairDiagonal : A⟶projectiveDualObj d A :=
  a₁≫formationPairMiddle d p≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁

def formationPairLowerShear : A⟶projectiveDualObj d A :=
  formationPairCross d p-lowerTranspose d (formationPairCross d p)+
  (formationPairInterior d p-lowerTranspose d (formationPairInterior d p))+formationPairDiagonal d p

set_option backward.isDefEq.respectTransparency false in
theorem formationPairCross_transpose : lowerTranspose d (formationPairCross d p)=
    a₁≫projectiveAdjoint d (p.inclusion.f 1)≫projectiveAdjoint d a₀ := by
  change lowerTranspose d (a₀≫p.inclusion.f 1≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁)=_
  rw [show a₀≫p.inclusion.f 1≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁=
    a₀≫(p.inclusion.f 1≫eqToHom (projectiveDualObj_dual d D₁).symm)≫projectiveAdjoint d a₁ by simp only [Category.assoc],
    lowerTranspose_push,lowerTranspose_toDoubleDual]

set_option backward.isDefEq.respectTransparency false in
theorem formationPairInterior_transpose : lowerTranspose d (formationPairInterior d p)=
    a₁≫projectiveAdjoint d (p.chain.d 2 1)≫projectiveAdjoint d a₂ := by
  change lowerTranspose d (a₂≫p.chain.d 2 1≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁)=_
  rw [show a₂≫p.chain.d 2 1≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁=
    a₂≫(p.chain.d 2 1≫eqToHom (projectiveDualObj_dual d D₁).symm)≫projectiveAdjoint d a₁ by simp only [Category.assoc],
    lowerTranspose_push,lowerTranspose_toDoubleDual]

set_option backward.isDefEq.respectTransparency false in
theorem formationPairLowerShear_skew (hJ : pairingTranspose d (formationPairMiddle d p)=-formationPairMiddle d p) :
    pairingTranspose d (formationSwappedPairing d (formationPairLowerShear d p))=
      -formationSwappedPairing d (formationPairLowerShear d p) := by
  apply lowerTranspose_skew
  have hh : lowerTranspose d (formationPairDiagonal d p)=-formationPairDiagonal d p := by
    change lowerTranspose d (a₁≫formationPairMiddle d p≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁)=_
    rw [show a₁≫formationPairMiddle d p≫eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d a₁=
      a₁≫(formationPairMiddle d p≫eqToHom (projectiveDualObj_dual d D₁).symm)≫projectiveAdjoint d a₁ by simp only [Category.assoc],
      lowerTranspose_push,lowerTranspose_of_skew d _ hJ]
    simp only [formationPairDiagonal,Category.assoc,comp_neg,neg_comp]
  unfold formationPairLowerShear
  simp only [lowerTranspose_add,lowerTranspose_sub,lowerTranspose_double,hh]
  abel

end Novikov.AdditiveAdjoint
