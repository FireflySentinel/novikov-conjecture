module

public import Novikov.LFormationUnitary
public import Novikov.SymmetricStrictification

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasFiniteBiproducts C] in
theorem projectiveAdjoint_eqToHom_dual {X Y : Karoubi C} (h : X=Y) :
    projectiveAdjoint d (eqToHom h)=eqToHom (congrArg (projectiveDualObj d) h.symm) := by
  subst Y
  rw [eqToHom_refl,eqToHom_refl,projectiveAdjoint_id]

variable {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
  (s : Q ⟶ formationHyperbolicObject d P) (k : formationHyperbolicObject d P ⟶ projectiveDualObj d Q)
  (hs : s≫formationProjection d f b=𝟙 Q)
  (hk : formationInclusion d f b≫k=𝟙 _)
  (hi : formationInclusion d f b≫formationProjection d f b=0)
  (hsk : formationProjection d f b≫s+k≫formationInclusion d f b=𝟙 _)

abbrev formationCompletionSelf : projectiveDualObj d (projectiveDualObj d Q) ⟶ projectiveDualObj d Q :=
  projectiveAdjoint d k≫formationHyperbolicPairing d P≫k

theorem formationCompletionSelf_symmetric :
    pairingTranspose d (formationCompletionSelf d k)=formationCompletionSelf d k := by
  unfold formationCompletionSelf
  rw [pairingTranspose_adjoint_comp,pairingTranspose_comp,formationHyperbolicPairing_symmetric,Category.assoc]

variable (H : ProjectiveHomUniqueHalf (C := C))

abbrev formationCompletionHalf :=
  halfAddEquiv (H _ _) (formationCompletionSelf d k)

theorem formationCompletionHalf_symmetric :
    pairingTranspose d (formationCompletionHalf d k H)=formationCompletionHalf d k H := by
  apply (H _ _).injective
  change pairingTranspose d (formationCompletionHalf d k H)+pairingTranspose d (formationCompletionHalf d k H)=
    formationCompletionHalf d k H+formationCompletionHalf d k H
  rw [← pairingTranspose_add,halfAddEquiv_double,formationCompletionSelf_symmetric]

def formationCompletionCorrection : Q ⟶ projectiveDualObj d Q :=
  eqToHom (projectiveDualObj_dual d Q).symm≫formationCompletionHalf d k H

theorem formationCompletionCorrection_adjoint :
    projectiveAdjoint d (formationCompletionCorrection d k H)=formationCompletionHalf d k H := by
  unfold formationCompletionCorrection
  rw [projectiveAdjoint_comp,projectiveAdjoint_eqToHom_dual]
  have he : congrArg (projectiveDualObj d) (projectiveDualObj_dual d Q) =
      projectiveDualObj_dual d (projectiveDualObj d Q) := Subsingleton.elim _ _
  rw [he,projectiveAdjoint_doubleDual_eq_transpose,formationCompletionHalf_symmetric]

theorem formationCompletionCorrection_doubleDual :
    eqToHom (projectiveDualObj_dual d Q)≫formationCompletionCorrection d k H=
      formationCompletionHalf d k H := by
  unfold formationCompletionCorrection
  rw [← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp]

def formationCompletionSection : Q ⟶ formationHyperbolicObject d P :=
  s+formationCompletionCorrection d k H≫formationInclusion d f b

def formationCompletionRetract : formationHyperbolicObject d P ⟶ projectiveDualObj d Q :=
  k-formationProjection d f b≫formationCompletionCorrection d k H

include hs hi in
theorem formationCompletionSection_spec :
    formationCompletionSection d f b s k H≫formationProjection d f b=𝟙 _ := by
  unfold formationCompletionSection
  rw [add_comp,Category.assoc,hi,comp_zero,hs,add_zero]

include hk hi in
theorem formationCompletionRetract_spec :
    formationInclusion d f b≫formationCompletionRetract d f b k H=𝟙 _ := by
  unfold formationCompletionRetract
  rw [comp_sub,← Category.assoc,hi,zero_comp,hk,sub_zero]

include hsk in
theorem formationCompletionSplit :
    formationProjection d f b≫formationCompletionSection d f b s k H+
      formationCompletionRetract d f b k H≫formationInclusion d f b=𝟙 _ := by
  unfold formationCompletionSection formationCompletionRetract
  rw [comp_add,sub_comp,Category.assoc,← hsk]
  abel

include hs hk hi hsk in
theorem formationCompletionSection_retract :
    formationCompletionSection d f b s k H≫formationCompletionRetract d f b k H=0 := by
  let S := formationCompletionSection d f b s k H
  let K := formationCompletionRetract d f b k H
  let F := formationProjection d f b
  let I := formationInclusion d f b
  have hS : S≫F=𝟙 Q := formationCompletionSection_spec d f b s k hs hi H
  have hK : I≫K=𝟙 _ := formationCompletionRetract_spec d f b k hk hi H
  have hT : F≫S+K≫I=𝟙 _ := formationCompletionSplit d f b s k hsk H
  have h := congrArg (fun x => S≫x≫K) hT
  rw [add_comp,comp_add] at h
  simp only [Category.assoc,Category.id_comp] at h
  rw [← Category.assoc S F,hS,Category.id_comp,hK,Category.comp_id] at h
  exact add_left_cancel (show S≫K+S≫K=S≫K+0 by simpa only [add_zero] using h)

include hs hk hi hsk in
def formationCompletionIso : formationHyperbolicObject d Q ≅ formationHyperbolicObject d P where
  hom := biprod.desc (formationInclusion d f b) (formationCompletionSection d f b s k H)
  inv := biprod.lift (formationCompletionRetract d f b k H) (formationProjection d f b)
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inl_fst]
        exact formationCompletionRetract_spec d f b k hk hi H
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inl_snd,hi]
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inr_fst]
        exact formationCompletionSection_retract d f b s k hs hk hi hsk H
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inr_snd]
        exact formationCompletionSection_spec d f b s k hs hi H
  inv_hom_id := by
    rw [biprod.lift_desc,add_comm]
    exact formationCompletionSplit d f b s k hsk H

include hk hsk in
theorem formationCompletionPairing_retract :
    formationHyperbolicPairing d P≫k=projectiveAdjoint d s+
      projectiveAdjoint d (formationInclusion d f b)≫formationCompletionSelf d k := by
  let J := formationHyperbolicPairing d P
  let F := formationProjection d f b
  let I := formationInclusion d f b
  let T := formationCompletionSelf d k
  have hI : projectiveAdjoint d F≫J=I := formationRow_adjoint_hyperbolic d f b
  calc
    _ = projectiveAdjoint d (F≫s+k≫I)≫J≫k := by rw [hsk,projectiveAdjoint_id,Category.id_comp]
    _ = projectiveAdjoint d s≫(projectiveAdjoint d F≫J)≫k+projectiveAdjoint d I≫T := by
      rw [projectiveAdjoint_add,projectiveAdjoint_comp,projectiveAdjoint_comp,add_comp]
      simp only [T,formationCompletionSelf,Category.assoc]
      rfl
    _ = _ := by
      change I≫k=𝟙 _ at hk
      rw [hI,hk,Category.comp_id]

theorem formationCompletionPairing_row :
    formationHyperbolicPairing d P≫formationProjection d f b=
      projectiveAdjoint d (formationInclusion d f b)≫eqToHom (projectiveDualObj_dual d Q) := by
  have h := congrArg (pairingTranspose d) (formationRow_adjoint_hyperbolic d f b)
  rw [pairingTranspose_adjoint_comp,formationHyperbolicPairing_symmetric] at h
  rw [h,projectiveAdjoint_doubleDual_eq_transpose]

include hk hsk in
theorem formationCompletionPairing_decomposition :
    formationHyperbolicPairing d P =
      projectiveAdjoint d (formationInclusion d f b)≫eqToHom (projectiveDualObj_dual d Q)≫s+
        (projectiveAdjoint d s+projectiveAdjoint d (formationInclusion d f b)≫formationCompletionSelf d k)≫
          formationInclusion d f b := by
  let J := formationHyperbolicPairing d P
  let F := formationProjection d f b
  let I := formationInclusion d f b
  calc
    _ = J≫(F≫s+k≫I) := by rw [hsk,Category.comp_id]
    _ = (J≫F)≫s+(J≫k)≫I := by simp only [comp_add,Category.assoc]
    _ = _ := by rw [formationCompletionPairing_row d f b,formationCompletionPairing_retract d f b s k hk hsk,Category.assoc]

include hs hk hi hsk in
theorem formationCompletionIso_pairing :
    projectiveAdjoint d (formationCompletionIso d f b s k hs hk hi hsk H).hom≫
      formationHyperbolicPairing d Q≫(formationCompletionIso d f b s k hs hk hi hsk H).hom=
        formationHyperbolicPairing d P := by
  let S := formationCompletionSection d f b s k H
  let I := formationInclusion d f b
  let W := (formationCompletionIso d f b s k hs hk hi hsk H).hom
  let l : projectiveDualObj d Q ⟶ formationHyperbolicObject d Q := biprod.inl
  let r : Q ⟶ formationHyperbolicObject d Q := biprod.inr
  let e := eqToHom (projectiveDualObj_dual d Q)
  let a := formationCompletionHalf d k H
  let T := formationCompletionSelf d k
  let c := formationCompletionCorrection d k H
  have hl : l≫W=I := biprod.inl_desc _ _
  have hr : r≫W=S := biprod.inr_desc _ _
  change projectiveAdjoint d W≫((projectiveAdjoint d r≫l+projectiveAdjoint d l≫e≫r)≫W)=_
  simp only [add_comp,comp_add,Category.assoc,hl,hr]
  have hA : projectiveAdjoint d W≫projectiveAdjoint d r=projectiveAdjoint d S := by
    rw [← projectiveAdjoint_comp,hr]
  have hB : projectiveAdjoint d W≫projectiveAdjoint d l=projectiveAdjoint d I := by
    rw [← projectiveAdjoint_comp,hl]
  rw [← Category.assoc (projectiveAdjoint d W) (projectiveAdjoint d r),hA,
    ← Category.assoc (projectiveAdjoint d W) (projectiveAdjoint d l),hB]
  change projectiveAdjoint d S≫I+projectiveAdjoint d I≫e≫S=_
  rw [formationCompletionPairing_decomposition d f b s k hk hsk]
  change projectiveAdjoint d (s+c≫I)≫I+projectiveAdjoint d I≫e≫(s+c≫I)=_
  rw [projectiveAdjoint_add,projectiveAdjoint_comp,formationCompletionCorrection_adjoint d k H,
    add_comp,comp_add,comp_add,Category.assoc,← Category.assoc e c,
    formationCompletionCorrection_doubleDual d k H]
  have ha : a+a=T := halfAddEquiv_double (H _ _) _
  change projectiveAdjoint d s≫I+projectiveAdjoint d I≫a≫I+
      (projectiveAdjoint d I≫e≫s+projectiveAdjoint d I≫a≫I)=
      projectiveAdjoint d I≫e≫s+(projectiveAdjoint d s+projectiveAdjoint d I≫T)≫I
  rw [← ha]
  simp only [comp_add,add_comp,Category.assoc]
  abel

end Novikov.AdditiveAdjoint
