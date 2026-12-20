module

public import Novikov.LZeroMiddle
public import Novikov.SurgeryRelative
public import Novikov.SurgeryRetract

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  (d : AdditiveAdjoint D) {P : Karoubi D} {Y : ProjectiveChain (C:=D)}
  (f : zeroDegreeChain P ⟶ Y)
  (U : projectiveDualChain d 1 Y ⟶ homotopyCofiber f)

abbrev middleCone := homotopyCofiber U

def middleConeInDual : projectiveDualObj d (Y.X 1) ⟶ (middleCone d f U).X 1 :=
  inlX U 0 1 (by decide)

def middleConeInBoundary : P ⟶ (middleCone d f U).X 1 :=
  inlX f 0 1 (by decide) ≫ inrX U 1

def middleConeInInterior : Y.X 1 ⟶ (middleCone d f U).X 1 :=
  inrX f 1 ≫ inrX U 1

def middleConeOut : (middleCone d f U).X 1 ⟶ Y.X 0 :=
  homotopyCofiber.d U 1 0 ≫ sndX U 0 ≫ sndX f 0

def middleConeIn : projectiveDualObj d (Y.X 0) ⟶ (middleCone d f U).X 1 :=
  inlX U 1 2 (by decide) ≫ homotopyCofiber.d U 2 1

set_option backward.isDefEq.respectTransparency false in
theorem middleConeInDual_out (B : RelativeSymmetricStructure d f 1)
    (hU : U.f 0=B.relativeComponent d 0) :
    middleConeInDual d f U ≫ middleConeOut d f U = B.leading ⟨(1,0),rfl⟩ := by
  change inlX U 0 1 (by decide)≫homotopyCofiber.d U 1 0≫sndX U 0≫sndX f 0=_
  rw [d_sndX_assoc U 1 0 (by decide)]
  simp only [comp_add,add_comp,Category.assoc,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
  rw [hU]
  exact relativeComponent_snd d B 0

set_option backward.isDefEq.respectTransparency false in
theorem middleConeInBoundary_out :
    middleConeInBoundary d f U ≫ middleConeOut d f U=f.f 0 := by
  change (inlX f 0 1 (by decide)≫inrX U 1)≫homotopyCofiber.d U 1 0≫sndX U 0≫sndX f 0=_
  simp only [Category.assoc,inrX_d_assoc,inrX_sndX_assoc]
  change inlX f 0 1 (by decide)≫homotopyCofiber.d f 1 0≫sndX f 0=_
  rw [d_sndX f 1 0 (by decide)]
  simp only [comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem middleConeInInterior_out :
    middleConeInInterior d f U ≫ middleConeOut d f U=Y.d 1 0 := by
  change (inrX f 1≫inrX U 1)≫homotopyCofiber.d U 1 0≫sndX U 0≫sndX f 0=_
  simp only [Category.assoc,inrX_d_assoc,inrX_sndX_assoc]
  change inrX f 1≫homotopyCofiber.d f 1 0≫sndX f 0=_
  simp only [inrX_d_assoc,inrX_sndX,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem middleConeIn_components (B : RelativeSymmetricStructure d f 1)
    (hU : U.f 1=B.relativeComponent d 1)
    (b : projectiveDualObj d P ⟶ P)
    (hb : B.boundaryStructure.leading ⟨(0,0),rfl⟩=b) :
    middleConeIn d f U =
      projectiveAdjoint d (Y.d 1 0)≫middleConeInDual d f U+
      (-(projectiveAdjoint d (f.f 0)≫b))≫middleConeInBoundary d f U+
      B.leading ⟨(0,1),rfl⟩≫middleConeInInterior d f U := by
  change inlX U 1 2 (by decide)≫homotopyCofiber.d U 2 1=_
  rw [inlX_d U 2 1 0 (by decide) (by decide)]
  let dyAdj : (projectiveDualChain d 1 Y).X 1 ⟶ (projectiveDualChain d 1 Y).X 0 :=
    projectiveAdjoint d (Y.d 1 0)
  have hA : -(projectiveDualChain d 1 Y).d 1 0=dyAdj := by
    change -(orientationSign 1 • dyAdj)=_
    have hs : orientationSign 1=-1 := by norm_num [orientationSign]
    rw [hs,neg_one_zsmul,neg_neg]
  have hUb :
      U.f 1=(-(projectiveAdjoint d (f.f 0)≫b))≫inlX f 0 1 (by decide)+
        B.leading ⟨(0,1),rfl⟩≫inrX f 1 := by
    rw [hU]
    change (orientationSign 1 • (projectiveAdjoint d (f.f 0)≫
      B.boundaryStructure.leading ⟨(0,0),rfl⟩))≫inlX f 0 1 (by decide)+
      B.leading ⟨(0,1),rfl⟩≫inrX f 1=_
    have hs : orientationSign 1=-1 := by norm_num [orientationSign]
    rw [hb,hs,neg_one_zsmul]
  let c : (projectiveDualChain d 1 Y).X 1 ⟶ P := -(projectiveAdjoint d (f.f 0)≫b)
  let θ : (projectiveDualChain d 1 Y).X 1 ⟶ Y.X 1 := B.leading ⟨(0,1),rfl⟩
  change _ = dyAdj≫inlX U 0 1 (by decide) + c≫(inlX f 0 1 (by decide)≫inrX U 1) +
    θ≫(inrX f 1≫inrX U 1)
  have hU' : U.f 1=c≫inlX f 0 1 (by decide)+θ≫inrX f 1 := hUb
  rw [← neg_comp]
  calc
    _ = dyAdj≫inlX U 0 1 (by decide) + U.f 1≫inrX U 1 :=
      congrArg (fun z : (projectiveDualChain d 1 Y).X 1 ⟶ (projectiveDualChain d 1 Y).X 0 =>
        z≫inlX U 0 1 (by decide)+U.f 1≫inrX U 1) hA
    _ = _ := by rw [hU',add_comp,← add_assoc]; simp only [Category.assoc]

def middleConeProjDual : (middleCone d f U).X 1 ⟶ projectiveDualObj d (Y.X 1) :=
  fstX U 1 0 (by decide)

def middleConeProjBoundary : (middleCone d f U).X 1 ⟶ P :=
  sndX U 1≫fstX f 1 0 (by decide)

def middleConeProjInterior : (middleCone d f U).X 1 ⟶ Y.X 1 :=
  sndX U 1≫sndX f 1

set_option backward.isDefEq.respectTransparency false in
theorem middleConeProjections_identities :
    middleConeInBoundary d f U≫middleConeProjBoundary d f U=𝟙 P ∧
    middleConeInBoundary d f U≫middleConeProjInterior d f U=0 ∧
    middleConeInBoundary d f U≫middleConeProjDual d f U=0 ∧
    middleConeInInterior d f U≫middleConeProjBoundary d f U=0 ∧
    middleConeInInterior d f U≫middleConeProjInterior d f U=𝟙 (Y.X 1) ∧
    middleConeInInterior d f U≫middleConeProjDual d f U=0 ∧
    middleConeInDual d f U≫middleConeProjBoundary d f U=0 ∧
    middleConeInDual d f U≫middleConeProjInterior d f U=0 ∧
    middleConeInDual d f U≫middleConeProjDual d f U=𝟙 (projectiveDualObj d (Y.X 1)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [middleConeInBoundary,middleConeInInterior,middleConeInDual,
      middleConeProjBoundary,middleConeProjInterior,middleConeProjDual,Category.assoc,
      inrX_sndX_assoc,inlX_fstX,inlX_sndX,inrX_fstX,inrX_sndX,
      inlX_sndX_assoc,comp_zero,zero_comp]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
theorem middleConeIn_projections :
    middleConeProjBoundary d f U≫middleConeInBoundary d f U+
      middleConeProjInterior d f U≫middleConeInInterior d f U+
      middleConeProjDual d f U≫middleConeInDual d f U = 𝟙 ((middleCone d f U).X 1) := by
  have h₁ := cofiber_splitIdentity f 1 0 (by decide)
  have h₂ := cofiber_splitIdentity U 1 0 (by decide)
  change (sndX U 1≫fstX f 1 0 (by decide))≫(inlX f 0 1 (by decide)≫inrX U 1)+
    (sndX U 1≫sndX f 1)≫(inrX f 1≫inrX U 1)+
    fstX U 1 0 (by decide)≫inlX U 0 1 (by decide)=_
  calc
    _ = sndX U 1≫(fstX f 1 0 (by decide)≫inlX f 0 1 (by decide)+
        sndX f 1≫inrX f 1)≫inrX U 1 + fstX U 1 0 (by decide)≫inlX U 0 1 (by decide) := by
      simp only [add_comp,comp_add,Category.assoc]
    _ = sndX U 1≫inrX U 1+fstX U 1 0 (by decide)≫inlX U 0 1 (by decide) := by
      rw [h₁]
      let t : (homotopyCofiber f).X 1 ⟶ (homotopyCofiber U).X 1 := inrX U 1
      change sndX U 1≫𝟙 _≫t+_ = sndX U 1≫t+_
      rw [Category.id_comp]
    _ = 𝟙 _ := by rw [add_comm]; exact h₂

end Novikov.AdditiveAdjoint
