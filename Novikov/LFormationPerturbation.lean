module

public import Novikov.LFormationMatrixCompletion

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Filter
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov.AdditiveAdjoint.SplitFormation

open Banach ProjectiveLFunctor

variable {R : Type} [NormedRing R] [CompleteSpace R] [StarRing R]
  {P Q : Karoubi (RingFree R)}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "d" => ringAdjoint R

def perturbationSection (x y : SplitFormation d P Q) : Q ⟶ formationHyperbolicObject d P :=
  matrixCornerInverse (x.sectionHom≫y.projection)≫x.sectionHom

def perturbationRawRetract (x y : SplitFormation d P Q) :
    formationHyperbolicObject d P ⟶ projectiveDualObj d Q :=
  x.retract≫matrixCornerInverse (y.inclusion≫x.retract)

def perturbationRetract (x y : SplitFormation d P Q) :
    formationHyperbolicObject d P ⟶ projectiveDualObj d Q :=
  (𝟙 _-y.projection≫x.perturbationSection y)≫x.perturbationRawRetract y

set_option backward.isDefEq.respectTransparency false in
def perturbation (x y : SplitFormation d P Q)
    (hs : ‖projectiveMorphismMatrix (x.sectionHom≫y.projection)-projectiveMatrix Q‖<1)
    (hk : ‖projectiveMorphismMatrix (y.inclusion≫x.retract)-projectiveMatrix (projectiveDualObj d Q)‖<1) :
    SplitFormation d P Q := by
  let s := x.perturbationSection y
  let k₀ := x.perturbationRawRetract y
  let p := 𝟙 (formationHyperbolicObject d P)-y.projection≫s
  have hS : s≫y.projection=𝟙 Q := by
    unfold s perturbationSection
    rw [Category.assoc,(matrixCornerInverse_spec _ hs).2]
  have hK : y.inclusion≫k₀=𝟙 _ := by
    unfold k₀ perturbationRawRetract
    rw [← Category.assoc,(matrixCornerInverse_spec _ hk).1]
  have hI : y.inclusion≫y.projection=0 := y.inclusion_projection
  have hpF : p≫y.projection=0 := by unfold p; rw [sub_comp,Category.id_comp,Category.assoc,hS,Category.comp_id,sub_self]
  have hIp : y.inclusion≫p=y.inclusion := by unfold p; rw [comp_sub,Category.comp_id,← Category.assoc,hI,zero_comp,sub_zero]
  have hpI : p≫y.retract≫y.inclusion=p := by
    calc
      _ = p≫(y.projection≫y.sectionHom+y.retract≫y.inclusion) := by
        rw [comp_add,← Category.assoc p y.projection,hpF,zero_comp,zero_add]
      _ = _ := by rw [y.split_identity,Category.comp_id]
  have hpK : p≫k₀≫y.inclusion=p := by
    calc
      _ = (p≫y.retract≫y.inclusion)≫k₀≫y.inclusion := by rw [hpI]
      _ = p≫y.retract≫(y.inclusion≫k₀)≫y.inclusion := by simp only [Category.assoc]
      _ = _ := by rw [hK,Category.id_comp,hpI]
  refine {
    differential := y.differential
    pairing := y.pairing
    sectionHom := s
    retract := p≫k₀
    section_projection := hS
    inclusion_retract := ?_
    inclusion_projection := y.inclusion_projection
    split_identity := ?_ }
  · rw [← Category.assoc,hIp,hK]
  · rw [Category.assoc,hpK]
    unfold p
    abel

end Novikov.AdditiveAdjoint.SplitFormation
