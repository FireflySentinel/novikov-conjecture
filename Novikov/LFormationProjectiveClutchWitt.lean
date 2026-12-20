module

public import Novikov.LFormationProjectiveClutch
public import Novikov.LFormationClutchRotation
public import Novikov.LFormationHyperbolicPairingIso
public import Novikov.BanachMilnorCategory

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open Banach BottIndex ProjectiveLFunctor AdditiveAdjoint HermitianFormData

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section MatrixForms

variable {R : Type} [Ring R] [StarRing R]

local notation "d" => ringAdjoint R

theorem projectiveMorphismMatrix_adjoint {P Q : Karoubi (RingFree R)} (f : P⟶Q) :
    projectiveMorphismMatrix (projectiveAdjoint d f)=(projectiveMorphismMatrix f)ᴴ := rfl

theorem projectiveMorphismMatrix_transpose {P Q : Karoubi (RingFree R)}
    (f : projectiveDualObj d P⟶Q) :
    projectiveMorphismMatrix (pairingTranspose d f)=(projectiveMorphismMatrix f)ᴴ := rfl

abbrev projectivePairingMatrix {P : Karoubi (RingFree R)}
    (f : projectiveDualObj d P⟶P) : Matrix P.X.ι P.X.ι R :=
  projectiveMorphismMatrix (P:=projectiveDualObj d P) (Q:=P) f

abbrev projectiveInversePairingMatrix {P : Karoubi (RingFree R)}
    (f : P⟶projectiveDualObj d P) : Matrix P.X.ι P.X.ι R :=
  projectiveMorphismMatrix (P:=P) (Q:=projectiveDualObj d P) f

variable {P Q : Karoubi (RingFree R)} (J : projectiveDualObj (ringAdjoint R) P≅P)
  (hJ : pairingTranspose (ringAdjoint R) J.hom=J.hom)

include hJ in
theorem projectivePairing_inverse_symmetric :
    (projectiveInversePairingMatrix J.inv)ᴴ=projectiveInversePairingMatrix J.inv := by
  let p := projectiveMatrix P
  let A := projectivePairingMatrix J.hom
  let B := projectiveInversePairingMatrix J.inv
  have hA : Aᴴ=A := (projectiveMorphismMatrix_transpose J.hom).symm.trans
    (congrArg projectiveMorphismMatrix hJ)
  have hB2 : pᴴ*B=B := projectiveMorphismMatrix_left J.inv
  have hAB : A*B=p := congrArg projectiveMorphismMatrix J.inv_hom_id
  have h' : Bᴴ*A=pᴴ := by
    have h := congrArg Matrix.conjTranspose hAB
    simpa only [conjTranspose_mul,hA] using h
  have h'' : Bᴴ*p=Bᴴ := by
    have h := congrArg Matrix.conjTranspose hB2
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using h
  calc
    _ = Bᴴ*(A*B) := by rw [hAB,h'']
    _ = _ := by rw [← Matrix.mul_assoc,h',hB2]

def projectivePairingForm : HermitianFormData R P.X.ι where
  projection := projectiveMatrix P
  gram := projectiveInversePairingMatrix J.inv
  inverse := projectivePairingMatrix J.hom
  projection_sq := projectiveMatrix_sq P
  gram_corner := projectiveMorphismMatrix_sandwich J.inv
  gram_selfAdjoint := projectivePairing_inverse_symmetric J hJ
  inverse_corner := projectiveMorphismMatrix_sandwich J.hom
  inverse_gram := congrArg projectiveMorphismMatrix J.inv_hom_id
  gram_inverse := congrArg projectiveMorphismMatrix J.hom_inv_id

variable (K : projectiveDualObj (ringAdjoint R) Q≅Q) (hK : pairingTranspose (ringAdjoint R) K.hom=K.hom)
  (e : P≅Q) (he : projectiveAdjoint (ringAdjoint R) e.hom≫J.hom≫e.hom=K.hom)

include he in
theorem projectivePairingIso_preserves :
    (projectiveMorphismMatrix e.hom)ᴴ*projectiveInversePairingMatrix K.inv*projectiveMorphismMatrix e.hom=
      projectiveInversePairingMatrix J.inv := by
  let p := projectiveMatrix P
  let q := projectiveMatrix Q
  let F := projectiveMorphismMatrix e.hom
  let G := projectiveMorphismMatrix e.inv
  let A := projectivePairingMatrix J.hom
  let B := projectiveInversePairingMatrix J.inv
  let C := projectivePairingMatrix K.hom
  let D := projectiveInversePairingMatrix K.inv
  have hC : F*A*Fᴴ=C := by
    have h := congrArg (projectivePairingMatrix (P:=Q)) he
    change F*A*Fᴴ=C at h
    exact h
  have hGF : G*F=p := congrArg projectiveMorphismMatrix e.hom_inv_id
  have hF : F*p=F := projectiveMorphismMatrix_right e.hom
  have hG' : G*q=G := projectiveMorphismMatrix_right e.inv
  have hA : A*pᴴ=A := projectiveMorphismMatrix_right J.hom
  have hB : pᴴ*B=B := projectiveMorphismMatrix_left J.inv
  have hAB : A*B=p := congrArg projectiveMorphismMatrix J.inv_hom_id
  have hDC : D*C=qᴴ := congrArg projectiveMorphismMatrix K.hom_inv_id
  have hFG' : Fᴴ*Gᴴ=pᴴ := by rw [← conjTranspose_mul,hGF]
  have hG'' : qᴴ*Gᴴ=Gᴴ := by rw [← conjTranspose_mul,hG']
  have hFJ : F*A=C*Gᴴ := by
    calc
      _ = F*(A*pᴴ) := by rw [hA]
      _ = (F*A*Fᴴ)*Gᴴ := by rw [Matrix.mul_assoc _ Fᴴ Gᴴ,hFG',Matrix.mul_assoc F A]
      _ = _ := by rw [hC]
  calc
    _ = Fᴴ*D*F*(A*B) := by rw [hAB,Matrix.mul_assoc _ F p,hF]
    _ = Fᴴ*D*(F*A)*B := by simp only [Matrix.mul_assoc]
    _ = Fᴴ*(D*C)*Gᴴ*B := by rw [hFJ]; simp only [Matrix.mul_assoc]
    _ = Fᴴ*Gᴴ*B := by rw [hDC,Matrix.mul_assoc _ qᴴ Gᴴ,hG'']
    _ = _ := by rw [hFG',hB]

def projectivePairingFormIso : (projectivePairingForm J hJ).Isometry (projectivePairingForm K hK) where
  forward := projectiveMorphismMatrix e.hom
  backward := projectiveMorphismMatrix e.inv
  forward_corner := projectiveMorphismMatrix_sandwich e.hom
  backward_corner := projectiveMorphismMatrix_sandwich e.inv
  backward_forward := congrArg projectiveMorphismMatrix e.hom_inv_id
  forward_backward := congrArg projectiveMorphismMatrix e.inv_hom_id
  preserves_gram := projectivePairingIso_preserves J K e he

end MatrixForms

section ProjectiveClutch

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]

local notation "d" => ringAdjoint R

variable {P Q : Karoubi (RingFree R)} (J : projectiveDualObj (ringAdjoint R) P≅P)
  (hJ : pairingTranspose (ringAdjoint R) J.hom=J.hom)

def projectiveAutomorphismClutch (U : P≅P)
    (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom) : Witt C(LoopCircle,R) :=
  automorphismClutchWitt (projectivePairingForm J hJ) (projectivePairingFormIso J hJ J hJ U hU)

theorem projectiveAutomorphismClutch_refl :
    projectiveAutomorphismClutch J hJ (Iso.refl P) (torus_identity_isometry d J)=0 := by
  unfold projectiveAutomorphismClutch
  have h : projectivePairingFormIso J hJ J hJ (Iso.refl P) (torus_identity_isometry d J)=
      Isometry.refl (projectivePairingForm J hJ) :=
    Isometry.eq_of_matrices _ _ rfl rfl
  rw [h,automorphismClutchWitt_identity]

theorem projectiveAutomorphismClutch_conj (K : projectiveDualObj d Q≅Q)
    (hK : pairingTranspose d K.hom=K.hom) (e : P≅Q)
    (he : projectiveAdjoint d e.hom≫J.hom≫e.hom=K.hom)
    (U : P≅P) (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom)
    (V : Q≅Q) (hV : projectiveAdjoint d V.hom≫K.hom≫V.hom=K.hom)
    (hUV : U.hom≫e.hom=e.hom≫V.hom) :
    projectiveAutomorphismClutch J hJ U hU=projectiveAutomorphismClutch K hK V hV := by
  apply automorphismClutchWitt_conj (projectivePairingFormIso J hJ K hK e he)
  exact congrArg projectiveMorphismMatrix hUV

def formationHyperbolicClutch (P : Karoubi (RingFree R))
    (U : formationHyperbolicObject d P≅formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) : Witt C(LoopCircle,R) :=
  projectiveAutomorphismClutch (formationHyperbolicPairingIso d P)
    (by rw [formationHyperbolicPairingIso_hom,formationHyperbolicPairing_symmetric])
    U (by rw [formationHyperbolicPairingIso_hom]; exact hU)

variable [StarModule ℝ R]

theorem projectiveAutomorphismClutch_comp (U V : P≅P)
    (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom)
    (hV : projectiveAdjoint d V.hom≫J.hom≫V.hom=J.hom)
    (hUV : projectiveAdjoint d (U≪≫V).hom≫J.hom≫(U≪≫V).hom=J.hom) :
    projectiveAutomorphismClutch J hJ (U≪≫V) hUV=
      projectiveAutomorphismClutch J hJ U hU+projectiveAutomorphismClutch J hJ V hV := by
  unfold projectiveAutomorphismClutch
  have h : projectivePairingFormIso J hJ J hJ (U≪≫V) hUV=
      (projectivePairingFormIso J hJ J hJ U hU).trans (projectivePairingFormIso J hJ J hJ V hV) :=
    Isometry.eq_of_matrices _ _ rfl rfl
  rw [h,automorphismClutchWitt_mul,add_comm]

end ProjectiveClutch

end Novikov
