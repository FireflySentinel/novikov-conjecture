module

public import Novikov.FormationParityFold
public import Novikov.SurgeryRelative

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def formationFrontSwapHom (A B E : Karoubi C) : A⊞(B⊞E)⟶B⊞(A⊞E) :=
  biprod.desc (biprod.inl≫biprod.inr) (biprod.desc biprod.inl (biprod.inr≫biprod.inr))

@[reassoc] theorem formationFrontSwapHom_left (A B E : Karoubi C) :
    biprod.inl≫formationFrontSwapHom A B E=(biprod.inl≫biprod.inr : A⟶B⊞(A⊞E)) :=
  biprod.inl_desc _ _

@[reassoc] theorem formationFrontSwapHom_middle (A B E : Karoubi C) :
    (biprod.inl : B⟶ B⊞E)≫biprod.inr≫formationFrontSwapHom A B E=biprod.inl := by
  unfold formationFrontSwapHom
  rw [biprod.inr_desc,biprod.inl_desc]

@[reassoc] theorem formationFrontSwapHom_right (A B E : Karoubi C) :
    (biprod.inr : E⟶B⊞E)≫biprod.inr≫formationFrontSwapHom A B E=biprod.inr≫biprod.inr := by
  unfold formationFrontSwapHom
  rw [biprod.inr_desc,biprod.inr_desc]

theorem formationFrontSwapHom_inv (A B E : Karoubi C) :
    formationFrontSwapHom A B E≫formationFrontSwapHom B A E=𝟙 _ := by
  apply biprod.hom_ext'
  · rw [formationFrontSwapHom_left_assoc,formationFrontSwapHom_middle,Category.comp_id]
  · apply biprod.hom_ext'
    · rw [formationFrontSwapHom_middle_assoc,formationFrontSwapHom_left,Category.comp_id]
    · rw [formationFrontSwapHom_right_assoc,formationFrontSwapHom_right,Category.comp_id]

def formationFrontSwap (A B E : Karoubi C) : A⊞(B⊞E)≅B⊞(A⊞E) where
  hom := formationFrontSwapHom A B E
  inv := formationFrontSwapHom B A E
  hom_inv_id := formationFrontSwapHom_inv A B E
  inv_hom_id := formationFrontSwapHom_inv B A E

@[reassoc] theorem formationFrontSwap_left (A B E : Karoubi C) :
    biprod.inl≫(formationFrontSwap A B E).hom=(biprod.inl≫biprod.inr : A⟶B⊞(A⊞E)) :=
  formationFrontSwapHom_left A B E

@[reassoc] theorem formationFrontSwap_middle (A B E : Karoubi C) :
    (biprod.inl : B⟶B⊞E)≫biprod.inr≫(formationFrontSwap A B E).hom=biprod.inl :=
  formationFrontSwapHom_middle A B E

@[reassoc] theorem formationFrontSwap_right (A B E : Karoubi C) :
    (biprod.inr : E⟶B⊞E)≫biprod.inr≫(formationFrontSwap A B E).hom=biprod.inr≫biprod.inr :=
  formationFrontSwapHom_right A B E

variable {X Y Z : ProjectiveChain (C:=C)} (f : X⟶Y) (g : Z⟶homotopyCofiber f)
  {i j : ℤ} (h : (ComplexShape.down ℤ).Rel i j)

def nestedConeIso : X.X j⊞(Z.X j⊞Y.X i)≅(homotopyCofiber g).X i :=
  formationFrontSwap (X.X j) (Z.X j) (Y.X i)≪≫
    biprod.mapIso (Iso.refl _) (XIsoBiprod f i j h).symm≪≫(XIsoBiprod g i j h).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem nestedConeIso_left :
    biprod.inl≫(nestedConeIso f g h).hom=inlX f j i h≫inrX g i := by
  unfold nestedConeIso
  simp only [Iso.trans_hom,Iso.symm_hom,formationFrontSwap_left_assoc]
  change biprod.inl≫biprod.inr≫biprod.map (𝟙 _) (XIsoBiprod f i j h).inv≫(XIsoBiprod g i j h).inv=_
  rw [biprod.inr_map_assoc,inl_XIsoBiprod_inv_assoc]
  exact congrArg (fun z => inlX f j i h≫z) (inr_XIsoBiprod_inv g j i h)

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem nestedConeIso_middle :
    biprod.inl≫biprod.inr≫(nestedConeIso f g h).hom=inlX g j i h := by
  unfold nestedConeIso
  simp only [Iso.trans_hom,Iso.symm_hom,formationFrontSwap_middle_assoc]
  change biprod.inl≫biprod.map (𝟙 _) (XIsoBiprod f i j h).inv≫(XIsoBiprod g i j h).inv=_
  rw [biprod.inl_map_assoc,Category.id_comp]
  exact inl_XIsoBiprod_inv g j i h

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem nestedConeIso_right :
    biprod.inr≫biprod.inr≫(nestedConeIso f g h).hom=inrX f i≫inrX g i := by
  unfold nestedConeIso
  simp only [Iso.trans_hom,Iso.symm_hom,formationFrontSwap_right_assoc]
  change biprod.inr≫biprod.inr≫biprod.map (𝟙 _) (XIsoBiprod f i j h).inv≫(XIsoBiprod g i j h).inv=_
  rw [biprod.inr_map_assoc,inr_XIsoBiprod_inv_assoc]
  exact congrArg (fun z => inrX f i≫z) (inr_XIsoBiprod_inv g j i h)

end Novikov.AdditiveAdjoint
