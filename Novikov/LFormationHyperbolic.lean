module

public import Novikov.LFormationSwap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def formationDualSwapPairing (P : Karoubi C) :
    projectiveDualObj d (P ⊞ projectiveDualObj d P) ⟶ (P ⊞ projectiveDualObj d P) :=
  projectiveAdjoint d (biprod.inr : projectiveDualObj d P ⟶ (P ⊞ projectiveDualObj d P)) ≫
    eqToHom (projectiveDualObj_dual d P) ≫ biprod.inl -
  projectiveAdjoint d (biprod.inl : P ⟶ (P ⊞ projectiveDualObj d P)) ≫ biprod.inr

theorem formationDualSwapPairing_transpose (P : Karoubi C) :
    pairingTranspose d (formationDualSwapPairing d P) = -formationDualSwapPairing d P := by
  let E := P ⊞ projectiveDualObj d P
  let a : P ⟶ E := biprod.inl
  let b : projectiveDualObj d P ⟶ E := biprod.inr
  let c : projectiveDualObj d E ⟶ E := projectiveAdjoint d b ≫
    eqToHom (projectiveDualObj_dual d P) ≫ a
  let f : projectiveDualObj d E ⟶ E := projectiveAdjoint d a ≫ b
  have h₁ : pairingTranspose d f = c := by
    change pairingTranspose d (projectiveAdjoint d a ≫ b)=_
    rw [pairingTranspose_comp, pairingTranspose_projectiveAdjoint]
  have h₂ : pairingTranspose d c = f := by rw [← h₁,pairingTranspose_transpose]
  have hsub : pairingTranspose d (c-f)=pairingTranspose d c-pairingTranspose d f := by
    let T : (projectiveDualObj d E ⟶ E) →+ (projectiveDualObj d E ⟶ E) :=
      {toFun := pairingTranspose d
       map_zero' := pairingTranspose_zero d _ _
       map_add' := pairingTranspose_add d}
    exact T.map_sub c f
  change pairingTranspose d (c-f)=-(c-f)
  rw [hsub,h₁,h₂,neg_sub]

def formationSwapRow {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (P ⊞ projectiveDualObj d P) ⟶ Q :=
  biprod.desc f b

def formationSwapColumn {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    projectiveDualObj d Q ⟶ (P ⊞ projectiveDualObj d P) :=
  biprod.lift (pairingTranspose d b) (projectiveAdjoint d f)

theorem formationDualSwapPairing_row {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    formationDualSwapPairing d P ≫ formationSwapRow d f b =
      projectiveAdjoint d (biprod.inr : projectiveDualObj d P ⟶ (P ⊞ projectiveDualObj d P)) ≫
        formationSwappedPairing d f -
      projectiveAdjoint d (biprod.inl : P ⟶ (P ⊞ projectiveDualObj d P)) ≫ b := by
  unfold formationDualSwapPairing formationSwapRow formationSwappedPairing
  rw [sub_comp]
  simp only [Category.assoc,biprod.inl_desc,biprod.inr_desc]

theorem formationSwapColumn_braiding {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    formationInclusion d f b≫(biprod.braiding _ _).hom=formationSwapColumn d f b := by
  change biprod.lift (projectiveAdjoint d f) (pairingTranspose d b)≫biprod.lift biprod.snd biprod.fst=_
  apply biprod.hom_ext
  · rw [Category.assoc,biprod.lift_fst,biprod.lift_snd]
    exact (biprod.lift_fst _ _).symm
  · rw [Category.assoc,biprod.lift_snd,biprod.lift_fst]
    exact (biprod.lift_snd _ _).symm

theorem formationSwapRow_braiding {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (biprod.braiding (projectiveDualObj d P) P).inv≫formationProjection d f b=formationSwapRow d f b := by
  change biprod.lift biprod.snd biprod.fst≫biprod.desc b f=biprod.desc f b
  rw [biprod.lift_desc,biprod.desc_eq]
  exact add_comm _ _

theorem formationSwapRowSplit {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (s : Q ⟶ (projectiveDualObj d P ⊞ P)) (k : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q)
    (hs : s≫formationProjection d f b=𝟙 _) (hk : formationInclusion d f b≫k=𝟙 _)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hsk : formationProjection d f b≫s+k≫formationInclusion d f b=𝟙 _) :
    let F := formationSwapRow d f b
    let I := formationSwapColumn d f b
    ∃ (s' : Q ⟶ (P⊞projectiveDualObj d P)) (k' : (P⊞projectiveDualObj d P) ⟶ projectiveDualObj d Q),
      s'≫F=𝟙 _ ∧ I≫k'=𝟙 _ ∧ I≫F=0 ∧ F≫s'+k'≫I=𝟙 _ := by
  dsimp only
  let E := biprod.braiding (projectiveDualObj d P) P
  let F := formationSwapRow d f b
  let I := formationSwapColumn d f b
  let F₀ := formationProjection d f b
  let I₀ := formationInclusion d f b
  have hF : E.inv≫F₀=F := formationSwapRow_braiding d f b
  have hI : I₀≫E.hom=I := formationSwapColumn_braiding d f b
  refine ⟨s≫E.hom,E.inv≫k,?_,?_,?_,?_⟩
  · change (s≫E.hom)≫F=𝟙 _
    rw [← hF,Category.assoc,Iso.hom_inv_id_assoc,hs]
  · change I≫E.inv≫k=𝟙 _
    rw [← hI,Category.assoc,Iso.hom_inv_id_assoc,hk]
  · change I≫F=0
    rw [← hI,← hF,Category.assoc,Iso.hom_inv_id_assoc,hi]
  · change F≫(s≫E.hom)+(E.inv≫k)≫I=𝟙 _
    rw [← hF,← hI]
    have h := congrArg (fun u => E.inv≫u≫E.hom) hsk
    simpa only [Category.assoc,Category.id_comp,Iso.inv_hom_id,comp_add,add_comp] using h

end Novikov.AdditiveAdjoint
