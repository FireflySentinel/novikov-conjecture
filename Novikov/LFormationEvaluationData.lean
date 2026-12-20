module

public import Novikov.LFormationChangeBasis
public import Novikov.LFormationFunctorClass
public import Novikov.LFormationLocalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Filter Matrix
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {S R : Type} [Ring S] [StarRing S] [NormedRing R] [StarRing R] [CompleteSpace R]
  {Z : Type*} (f : Z → S →⋆ₙ+* R)

abbrev formationEvalFunctor (z : Z) :=
  (entrywiseAdjointMap (f z)).projectiveFunctor

abbrev formationEvalObject (P : Karoubi (RingFree S)) (z : Z) :=
  (formationEvalFunctor f z).obj P

def formationEvalData {P Q : Karoubi (RingFree S)} (x : SplitFormation (ringAdjoint S) P Q) (z : Z) :
    SplitFormation (ringAdjoint R) (formationEvalObject f P z) (formationEvalObject f Q z) :=
  x.map (entrywiseAdjointMap (f z)).duality

omit [CompleteSpace R] in
theorem formationEvalObject_matrix (P : Karoubi (RingFree S)) (z : Z) :
    projectiveMatrix (formationEvalObject f P z)=(projectiveMatrix P).map (f z) := rfl

omit [CompleteSpace R] in
theorem formationEvalData_differential {P Q : Karoubi (RingFree S)} (x : SplitFormation (ringAdjoint S) P Q) (z : Z) :
    projectiveMorphismMatrix (formationEvalData f x z).differential=(projectiveMorphismMatrix x.differential).map (f z) := rfl

omit [CompleteSpace R] in
theorem formationEvalData_pairing {P Q : Karoubi (RingFree S)} (x : SplitFormation (ringAdjoint S) P Q) (z : Z) :
    projectiveMorphismMatrix (formationEvalData f x z).pairing=(projectiveMorphismMatrix x.pairing).map (f z) := by
  let M := entrywiseAdjointMap (f z)
  change matrixHom ((M.projectiveDualIso P).inv≫M.projectiveFunctor.map x.pairing).f=_
  rw [M.projectiveDualIso_pairing_f]
  rfl

omit [CompleteSpace R] in
theorem formationEvalData_class {P Q : Karoubi (RingFree S)} (x : SplitFormation (ringAdjoint S) P Q) (z : Z) :
    (formationEvalData f x z).lClass=ringLMap (f z) 1 x.lClass := (x.map_class (entrywiseAdjointMap (f z)).duality).symm

def formationPairingMatrix {P Q : Karoubi (RingFree S)} (x : SplitFormation (ringAdjoint S) P Q) :
    Matrix Q.X.ι P.X.ι S := fun i j => x.pairing.f j i

abbrev formationEvalMatrix (P : Karoubi (RingFree S)) (z : Z) : Matrix P.X.ι P.X.ι R :=
  (projectiveMatrix P).map (f z)

def formationEvalNearIso (P : Karoubi (RingFree S)) (z₀ z : Z)
    (h : ‖formationEvalMatrix f P z₀-formationEvalMatrix f P z‖<1) :
    formationEvalObject f P z₀≅formationEvalObject f P z :=
  closeMatrixProjectiveIso (formationEvalObject f P z₀).X
    (formationEvalMatrix f P z₀) (formationEvalMatrix f P z)
    (projectiveMatrix_sq (formationEvalObject f P z₀)) (projectiveMatrix_sq (formationEvalObject f P z)) h

theorem formationEvalNearIso_hom (P : Karoubi (RingFree S)) (z₀ z : Z)
    (h : ‖formationEvalMatrix f P z₀-formationEvalMatrix f P z‖<1) :
    projectiveMorphismMatrix (formationEvalNearIso f P z₀ z h).hom =
      idempotentTransport (formationEvalMatrix f P z₀) (formationEvalMatrix f P z) := rfl

theorem formationEvalNearIso_inv (P : Karoubi (RingFree S)) (z₀ z : Z)
    (h : ‖formationEvalMatrix f P z₀-formationEvalMatrix f P z‖<1) :
    projectiveMorphismMatrix (formationEvalNearIso f P z₀ z h).inv =
      idempotentTransportInv (formationEvalMatrix f P z₀) (formationEvalMatrix f P z) := rfl

end Novikov
