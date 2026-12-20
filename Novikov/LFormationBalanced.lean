module

public import Novikov.LFormationZero
public import Novikov.LFormationDualSum
public import Novikov.LFormationChangeBasis

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {d : AdditiveAdjoint C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P Q : Karoubi C}

abbrev balancedSource (P Q : Karoubi C) :=
  (P⊞P)⊞(projectiveDualObj d P⊞projectiveDualObj d Q)

abbrev balancedTarget (P Q : Karoubi C) :=
  (Q⊞Q)⊞(projectiveDualObj d P⊞projectiveDualObj d Q)

def balancedAux (a : SplitFormation d P Q) :
    SplitFormation d (balancedSource (d:=d) P Q) (balancedTarget (d:=d) P Q) :=
  (a.sum a).sum ((identity d (projectiveDualObj d P)).sum (identity d (projectiveDualObj d Q)))

theorem balancedAux_class (a : SplitFormation d P Q) : a.balancedAux.lClass=2•a.lClass := by
  rw [balancedAux,sum_class,sum_class,sum_class,identity_class,identity_class,add_zero,add_zero,two_nsmul]

def balancedIso (a : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C:=C)) :
    projectiveDualObj d (balancedSource (d:=d) P Q) ≅ balancedTarget (d:=d) P Q := by
  let DP := projectiveDualObj d P
  let DQ := projectiveDualObj d Q
  let E := formationCompletionIso d a.differential a.pairing a.sectionHom a.retract
    a.section_projection a.inclusion_retract a.inclusion_projection a.split_identity H
  exact formationDualBiprodIso d (P⊞P) (DP⊞DQ) ≪≫
    biprod.mapIso (formationDualBiprodIso d P P) (formationDualBiprodIso d DP DQ) ≪≫
    biprod.mapIso (Iso.refl (DP⊞DP))
      (biprod.mapIso (eqToIso (projectiveDualObj_dual d P)) (eqToIso (projectiveDualObj_dual d Q))) ≪≫
    formationFourRotate DP DP P Q ≪≫
    biprod.mapIso E.symm (Iso.refl (DP⊞Q)) ≪≫
    biprod.mapIso (biprod.braiding DQ Q) (biprod.braiding DP Q) ≪≫
    formationFourRotate Q DQ Q DP ≪≫
    biprod.mapIso (Iso.refl (Q⊞Q)) (biprod.braiding DQ DP)

def balanced (a : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C:=C)) :
    SplitFormation d (balancedSource (d:=d) P Q)
      (projectiveDualObj d (balancedSource (d:=d) P Q)) :=
  a.balancedAux.changeBasis (Iso.refl _) (a.balancedIso H).symm

theorem balanced_class (a : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C:=C)) :
    (a.balanced H).lClass=2•a.lClass := by
  exact (a.balancedAux.changeBasis_class (Iso.refl _) (a.balancedIso H).symm).symm.trans a.balancedAux_class

end Novikov.AdditiveAdjoint.SplitFormation
