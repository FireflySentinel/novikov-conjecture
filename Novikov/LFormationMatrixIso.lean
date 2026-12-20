module

public import Novikov.BanachMilnorCategory
public import Novikov.IdempotentTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Matrix
open scoped Classical Matrix Matrix.Norms.Operator

namespace Novikov

open Banach ProjectiveLFunctor

variable {R : Type} [NormedRing R] [CompleteSpace R]

def matrixCornerIsoNear {P : Karoubi (RingFree R)} (a : P ⟶ P)
    (hn : ‖projectiveMorphismMatrix a-projectiveMatrix P‖<1) : P≅P := by
  let p := projectiveMatrix P
  let r := projectiveMorphismMatrix a
  let H := cornerInvertibleNear (projectiveMatrix_sq P) (projectiveMorphismMatrix_sandwich a) hn
  let b := H.choose
  have hb := H.choose_spec
  let v := projectiveMorphismOfMatrix b hb.1
  exact {
    hom := a
    inv := v
    hom_inv_id := projectiveMorphismMatrix_injective hb.2.2
    inv_hom_id := projectiveMorphismMatrix_injective hb.2.1 }

theorem matrixCornerIsoNear_hom {P : Karoubi (RingFree R)} (a : P ⟶ P)
    (hn : ‖projectiveMorphismMatrix a-projectiveMatrix P‖<1) :
    (matrixCornerIsoNear a hn).hom=a := rfl

variable (X : RingFree R)

def projectiveMatrixObject (p : Matrix X.ι X.ι R) (hp : p*p=p) :
    Karoubi (RingFree R) where
  X := X
  p := homMatrix p
  idem := matrixHom_injective hp

def closeMatrixProjectiveIso (p q : Matrix X.ι X.ι R) (hp : p*p=p) (hq : q*q=q)
    (hn : ‖p-q‖<1) : projectiveMatrixObject X p hp≅projectiveMatrixObject X q hq := by
  let u := idempotentTransport p q
  let v := idempotentTransportInv p q
  have h := idempotentTransport_spec hp hq hn
  have hu : q*u*p=u := h.1
  have hv : p*v*q=v := h.2.1
  exact {
    hom := projectiveMorphismOfMatrix u hu
    inv := projectiveMorphismOfMatrix v hv
    hom_inv_id := projectiveMorphismMatrix_injective h.2.2.1
    inv_hom_id := projectiveMorphismMatrix_injective h.2.2.2 }

theorem closeMatrixProjectiveIso_hom (p q : Matrix X.ι X.ι R) (hp : p*p=p) (hq : q*q=q)
    (hn : ‖p-q‖<1) :
    projectiveMorphismMatrix (closeMatrixProjectiveIso X p q hp hq hn).hom =
      idempotentTransport p q := rfl

theorem closeMatrixProjectiveIso_inv (p q : Matrix X.ι X.ι R) (hp : p*p=p) (hq : q*q=q)
    (hn : ‖p-q‖<1) :
    projectiveMorphismMatrix (closeMatrixProjectiveIso X p q hp hq hn).inv =
      idempotentTransportInv p q := rfl

end Novikov
