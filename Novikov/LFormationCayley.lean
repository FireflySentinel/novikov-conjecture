module

public import Novikov.LFormationRotation
public import Novikov.LFormationUnitarySum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  (E : Karoubi (RingFree R))

local notation "d" => ringAdjoint R

abbrev cayleyScalar : ℝ := Real.sqrt 2 / 2

theorem cayleyScalar_sq : cayleyScalar*cayleyScalar=1/2 := by
  unfold cayleyScalar
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]

theorem cayleyScalar_two_sq : cayleyScalar*cayleyScalar+cayleyScalar*cayleyScalar=1 := by
  linarith [cayleyScalar_sq]

abbrev formSumPairing {X Y : Karoubi (RingFree R)} (J : projectiveDualObj d X⟶X)
    (K : projectiveDualObj d Y⟶Y) : projectiveDualObj d (X⊞Y)⟶X⊞Y :=
  projectiveAdjoint d (biprod.inl : X⟶X⊞Y)≫J≫biprod.inl+
    projectiveAdjoint d (biprod.inr : Y⟶X⊞Y)≫K≫biprod.inr

abbrev formCrossPairing (J : projectiveDualObj d E⟶E) :
    projectiveDualObj d (E⊞E)⟶E⊞E :=
  projectiveAdjoint d (biprod.inl : E⟶E⊞E)≫J≫biprod.inr+
    projectiveAdjoint d (biprod.inr : E⟶E⊞E)≫J≫biprod.inl

theorem cayleyRotation_pairing (J : projectiveDualObj d E⟶E) :
    projectiveAdjoint d (formationRotationIso E (Real.pi/4)).hom≫formCrossPairing E J≫
      (formationRotationIso E (Real.pi/4)).hom=formSumPairing (-J) J := by
  let l : E⟶E⊞E := biprod.inl
  let r : E⟶E⊞E := biprod.inr
  let A := projectiveAdjoint d l≫J≫l
  let B := projectiveAdjoint d r≫J≫r
  let X := projectiveAdjoint d l≫J≫r
  let Y := projectiveAdjoint d r≫J≫l
  let c := cayleyScalar
  let u := formationRotationHom E c c
  have h₀ : (formationRotationIso E (Real.pi/4)).hom=u := by
    change formationRotationHom E (Real.cos (Real.pi/4)) (Real.sin (Real.pi/4))=_
    rw [Real.cos_pi_div_four,Real.sin_pi_div_four]
  rw [h₀]
  have hL : projectiveAdjoint d u≫X≫u=projectiveAdjoint d (l≫u)≫J≫(r≫u) := by
    change projectiveAdjoint d u≫(projectiveAdjoint d l≫J≫r)≫u=_
    rw [projectiveAdjoint_comp]
    simp only [Category.assoc]
  have hR : projectiveAdjoint d u≫Y≫u=projectiveAdjoint d (r≫u)≫J≫(l≫u) := by
    change projectiveAdjoint d u≫(projectiveAdjoint d r≫J≫l)≫u=_
    rw [projectiveAdjoint_comp]
    simp only [Category.assoc]
  have h₁ : projectiveAdjoint d (l≫u)≫J≫(r≫u)=
      formationRealScale (c*(-c)) A+formationRealScale (c*(-c)) Y+
        (formationRealScale (c*c) X+formationRealScale (c*c) B) := by
    change projectiveAdjoint d (biprod.inl≫formationRotationHom E c c)≫J≫
      (biprod.inr≫formationRotationHom E c c)=_
    rw [formationRotationHom_inl,formationRotationHom_inr]
    simp only [projectiveAdjoint_add,add_comp,comp_add,formationScaledPairing,A,B,X,Y,l,r]
  have h₂ : projectiveAdjoint d (r≫u)≫J≫(l≫u)=
      formationRealScale ((-c)*c) A+formationRealScale (c*c) Y+
        (formationRealScale ((-c)*c) X+formationRealScale (c*c) B) := by
    change projectiveAdjoint d (biprod.inr≫formationRotationHom E c c)≫J≫
      (biprod.inl≫formationRotationHom E c c)=_
    rw [formationRotationHom_inl,formationRotationHom_inr]
    simp only [projectiveAdjoint_add,add_comp,comp_add,formationScaledPairing,A,B,X,Y,l,r]
  change projectiveAdjoint d u≫(X+Y)≫u=projectiveAdjoint d l≫(-J)≫l+B
  rw [add_comp,comp_add,hL,hR,h₁,h₂]
  calc
    _ = (formationRealScale (c*(-c)) A+formationRealScale ((-c)*c) A)+
      (formationRealScale (c*c) B+formationRealScale (c*c) B)+
      ((formationRealScale (c*c) X+formationRealScale ((-c)*c) X)+
        (formationRealScale (c*(-c)) Y+formationRealScale (c*c) Y)) := by abel
    _ = _ := by
      simp only [formationRealScale_add]
      have hb : c*c+c*c=1 := cayleyScalar_two_sq
      have ha : c*(-c)+(-c)*c= -1 := by linarith only [hb,show c*(-c)+(-c)*c=-(c*c+c*c) by ring]
      have hx : c*c+(-c)*c=0 := by ring
      have hy : c*(-c)+c*c=0 := by ring
      rw [ha,hb,hx,hy,formationRealScale_neg,formationRealScale_one,formationRealScale_one,
        formationRealScale_zero,formationRealScale_zero,zero_add,add_zero,neg_comp,comp_neg]

set_option backward.isDefEq.respectTransparency false in
def cayleyIso (J₀ : projectiveDualObj d E≅E) : formationHyperbolicObject d E≅E⊞E := by
  let a : formationHyperbolicObject d E≅E⊞E := biprod.mapIso J₀ (Iso.refl E)
  let b : E⊞E≅E⊞E := formationRotationIso E (Real.pi/4)
  exact a≪≫b

omit [StarModule ℂ R] [Algebra ℂ R] in
set_option backward.isDefEq.respectTransparency false in
theorem cayleyMap_pairing (J₀ : projectiveDualObj d E≅E) (hJ : pairingTranspose d J₀.hom=J₀.hom) :
    projectiveAdjoint d (biprod.mapIso J₀ (Iso.refl E)).hom≫formationHyperbolicPairing d E≫
      (biprod.mapIso J₀ (Iso.refl E)).hom=formCrossPairing E J₀.hom := by
  have hSym : pairingTranspose d J₀.hom=J₀.hom := hJ
  let u := (biprod.mapIso J₀ (Iso.refl E)).hom
  let l : projectiveDualObj d E⟶formationHyperbolicObject d E := biprod.inl
  let r : E⟶formationHyperbolicObject d E := biprod.inr
  have hl : l≫u=J₀.hom≫biprod.inl := biprod.inl_map _ _
  have hr : r≫u=(biprod.inr : E⟶E⊞E) := by
    change r≫biprod.map J₀.hom (𝟙 E)=_
    rw [biprod.inr_map,Category.id_comp]
  have h₁ : projectiveAdjoint d u≫hyperbolicPairingLeft d E≫u=
      projectiveAdjoint d (biprod.inr : E⟶E⊞E)≫J₀.hom≫biprod.inl := by
    change projectiveAdjoint d u≫(projectiveAdjoint d r≫l)≫u=_
    calc
      _ = projectiveAdjoint d (r≫u)≫(l≫u) := by rw [projectiveAdjoint_comp]; simp only [Category.assoc]
      _ = _ := by rw [hr,hl]
  have hpush {X Y : Karoubi (RingFree R)} (a : projectiveDualObj d X⟶X) (e : X⟶Y) :
      pairingTranspose d (projectiveAdjoint d e≫a≫e)=projectiveAdjoint d e≫pairingTranspose d a≫e := by
    rw [pairingTranspose_adjoint_comp,pairingTranspose_comp]
    simp only [Category.assoc]
  have h₂ : projectiveAdjoint d u≫pairingTranspose d (hyperbolicPairingLeft d E)≫u=
      projectiveAdjoint d (biprod.inl : E⟶E⊞E)≫J₀.hom≫biprod.inr := by
    calc
      _ = pairingTranspose d (projectiveAdjoint d u≫hyperbolicPairingLeft d E≫u) :=
        (hpush (hyperbolicPairingLeft d E) u).symm
      _ = pairingTranspose d (projectiveAdjoint d (biprod.inr : E⟶E⊞E)≫J₀.hom≫biprod.inl) :=
        congrArg (pairingTranspose d) h₁
      _ = _ := by
        rw [pairingTranspose_adjoint_comp,pairingTranspose_comp,hSym]
        simp only [Category.assoc]
  change projectiveAdjoint d u≫formationHyperbolicPairing d E≫u=_
  rw [hyperbolicPairing_decomp,add_comp,comp_add,h₁,h₂]
  exact add_comm _ _

set_option backward.isDefEq.respectTransparency false in
theorem cayleyIso_pairing (J₀ : projectiveDualObj d E≅E) (hJ : pairingTranspose d J₀.hom=J₀.hom) :
    projectiveAdjoint d (cayleyIso E J₀).hom≫formationHyperbolicPairing d E≫(cayleyIso E J₀).hom=
      formSumPairing (-J₀.hom) J₀.hom := by
  have hSym : pairingTranspose d J₀.hom=J₀.hom := hJ
  let u := (biprod.mapIso J₀ (Iso.refl E)).hom
  let v := (formationRotationIso E (Real.pi/4)).hom
  change projectiveAdjoint d (u≫v)≫formationHyperbolicPairing d E≫(u≫v)=_
  rw [projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d v≫(projectiveAdjoint d u≫formationHyperbolicPairing d E≫u)≫v := by simp only [Category.assoc]
    _ = _ := by rw [cayleyMap_pairing E J₀ hSym]; exact cayleyRotation_pairing E J₀.hom

end Novikov
