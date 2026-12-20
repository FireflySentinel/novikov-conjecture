module

public import Novikov.LFormationEvaluationData

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Matrix Filter
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {S R : Type} [Ring S] [StarRing S] [NormedRing R] [StarRing R] [CompleteSpace R]
  {Z : Type*} (f : Z → S →⋆ₙ+* R)
  {P Q : Karoubi (RingFree S)} (x : SplitFormation (ringAdjoint S) P Q) (z₀ z : Z)

local notation "P₀" => formationEvalObject f P z₀
local notation "Q₀" => formationEvalObject f Q z₀
local notation "Pz" => formationEvalObject f P z
local notation "Qz" => formationEvalObject f Q z

def formationEvalFixed : SplitFormation (ringAdjoint R) P₀ Q₀ :=
  if hP : ‖formationEvalMatrix f P z₀-formationEvalMatrix f P z‖<1 then
    if hQ : ‖formationEvalMatrix f Q z₀-formationEvalMatrix f Q z‖<1 then
      (formationEvalData f x z).changeBasis (formationEvalNearIso f P z₀ z hP).symm
        (formationEvalNearIso f Q z₀ z hQ).symm
    else formationEvalData f x z₀
  else formationEvalData f x z₀

theorem formationEvalFixed_class_of_close
    (hP : ‖formationEvalMatrix f P z₀-formationEvalMatrix f P z‖<1)
    (hQ : ‖formationEvalMatrix f Q z₀-formationEvalMatrix f Q z‖<1) :
    (formationEvalFixed f x z₀ z).lClass=(formationEvalData f x z).lClass := by
  unfold formationEvalFixed
  rw [dite_eq_left hP,dite_eq_left hQ]
  exact ((formationEvalData f x z).changeBasis_class _ _).symm

theorem formationEvalFixed_differential_of_close
    (hP : ‖formationEvalMatrix f P z₀-formationEvalMatrix f P z‖<1)
    (hQ : ‖formationEvalMatrix f Q z₀-formationEvalMatrix f Q z‖<1) :
    projectiveMorphismMatrix (formationEvalFixed f x z₀ z).differential =
      idempotentTransportInv (formationEvalMatrix f Q z₀) (formationEvalMatrix f Q z) *
        (projectiveMorphismMatrix x.differential).map (f z) *
        idempotentTransport (formationEvalMatrix f P z₀) (formationEvalMatrix f P z) := by
  unfold formationEvalFixed
  rw [dite_eq_left hP,dite_eq_left hQ]
  change projectiveMorphismMatrix ((formationEvalNearIso f P z₀ z hP).hom≫
    (formationEvalData f x z).differential≫(formationEvalNearIso f Q z₀ z hQ).inv)=_
  rw [projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp,
    formationEvalNearIso_hom,formationEvalNearIso_inv,formationEvalData_differential]
  rfl

theorem formationEvalFixed_pairing_of_close
    (hP : ‖formationEvalMatrix f P z₀-formationEvalMatrix f P z‖<1)
    (hQ : ‖formationEvalMatrix f Q z₀-formationEvalMatrix f Q z‖<1) :
    projectiveMorphismMatrix (formationEvalFixed f x z₀ z).pairing =
      idempotentTransportInv (formationEvalMatrix f Q z₀) (formationEvalMatrix f Q z) *
        (formationPairingMatrix x).map (f z) *
        (idempotentTransportInv (formationEvalMatrix f P z₀) (formationEvalMatrix f P z))ᴴ := by
  unfold formationEvalFixed
  rw [dite_eq_left hP,dite_eq_left hQ]
  change projectiveMorphismMatrix (projectiveAdjoint (ringAdjoint R) (formationEvalNearIso f P z₀ z hP).inv≫
    (formationEvalData f x z).pairing≫(formationEvalNearIso f Q z₀ z hQ).inv)=_
  rw [projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp,
    formationEvalNearIso_inv,formationEvalData_pairing]
  have h : projectiveMorphismMatrix (projectiveAdjoint (ringAdjoint R) (formationEvalNearIso f P z₀ z hP).inv)=
      (projectiveMorphismMatrix (formationEvalNearIso f P z₀ z hP).inv)ᴴ := rfl
  rw [h,formationEvalNearIso_inv]
  rfl

end Novikov
