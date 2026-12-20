module

public import Novikov.SurgeryCylinder
public import Novikov.SurgeryConeChange

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov

open AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev gluingBoundary (W Y : ProjectiveChain (C:=C)) := binaryChain W (binaryChain Y Y)

def gluingBoundaryShared (W Y : ProjectiveChain (C:=C)) : Y ⟶ gluingBoundary W Y :=
  cylinderAntiDiagonal Y≫binaryChainInr W (binaryChain Y Y)

def gluingBoundaryExternal (W Y : ProjectiveChain (C:=C)) : W ⟶ gluingBoundary W Y :=
  binaryChainInl W (binaryChain Y Y)

def gluingBoundaryProjection (W Y : ProjectiveChain (C:=C)) : gluingBoundary W Y ⟶ Y :=
  binaryChainSnd W (binaryChain Y Y)≫cylinderBoundaryInclusion Y

theorem gluingBoundaryShared_projection (W Y : ProjectiveChain (C:=C)) :
    gluingBoundaryShared W Y≫gluingBoundaryProjection W Y=0 := by
  unfold gluingBoundaryShared gluingBoundaryProjection
  rw [Category.assoc,binaryChainInr_snd_assoc,(cylinderSplit Y).chain_comp_zero]

theorem gluingBoundaryExternal_projection (W Y : ProjectiveChain (C:=C)) :
    gluingBoundaryExternal W Y≫gluingBoundaryProjection W Y=0 := by
  unfold gluingBoundaryExternal gluingBoundaryProjection
  rw [binaryChainInl_snd_assoc,zero_comp]

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)

abbrev gluingArrow : Y ⟶ A := gluingBoundaryShared W Y≫f

abbrev gluedInterior := homotopyCofiber (gluingArrow f)

def gluedBoundaryInclusion : W ⟶ gluedInterior f :=
  gluingBoundaryExternal W Y≫f≫inr (gluingArrow f)

abbrev gluedToOldInterior : gluedInterior f ⟶ homotopyCofiber f :=
  chainConeMap (gluingBoundaryShared W Y) (𝟙 A) (Category.comp_id _)

theorem gluedBoundaryInclusion_oldToInterior :
    gluedBoundaryInclusion f≫gluedToOldInterior f =
      gluingBoundaryExternal W Y≫f≫inr f := by
  have h : inr (gluingArrow f)≫gluedToOldInterior f = inr f := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (chainConeMap_inr (gluingBoundaryShared W Y) (𝟙 A) (Category.comp_id _) i).trans
      (Category.id_comp _)
  change _ = _
  simp only [gluedBoundaryInclusion,Category.assoc,h]

def gluedToOldNull : Homotopy (gluedBoundaryInclusion f≫gluedToOldInterior f) 0 :=
  (Homotopy.ofEq (gluedBoundaryInclusion_oldToInterior f)).trans
    (((inrCompHomotopy f (fun i => ⟨i+1,rfl⟩)).compLeft (gluingBoundaryExternal W Y)).trans
      (Homotopy.ofEq comp_zero))

def gluedToOldCofiber : homotopyCofiber (gluedBoundaryInclusion f) ⟶ homotopyCofiber f :=
  desc (gluedBoundaryInclusion f) (gluedToOldInterior f) (gluedToOldNull f)

@[reassoc]
theorem gluedToOldCofiber_outerInl {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (gluedBoundaryInclusion f) j i hij≫(gluedToOldCofiber f).f i =
      (gluingBoundaryExternal W Y).f j≫inlX f j i hij := by
  unfold gluedToOldCofiber
  rw [inlX_desc_f]
  simp only [gluedToOldNull,Homotopy.trans,Homotopy.ofEq,Homotopy.compLeft,
    zero_add,add_zero,inrCompHomotopy_hom _ _ _ _ hij]

@[reassoc]
theorem gluedToOldCofiber_innerInl {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (gluingArrow f) j i hij≫inrX (gluedBoundaryInclusion f) i≫(gluedToOldCofiber f).f i =
      (gluingBoundaryShared W Y).f j≫inlX f j i hij := by
  unfold gluedToOldCofiber
  rw [inrX_desc_f,chainConeMap_inl]

@[reassoc]
theorem gluedToOldCofiber_innerInr (i : ℤ) :
    inrX (gluingArrow f) i≫inrX (gluedBoundaryInclusion f) i≫(gluedToOldCofiber f).f i = inrX f i := by
  unfold gluedToOldCofiber
  rw [inrX_desc_f,chainConeMap_inr,HomologicalComplex.id_f,Category.id_comp]

def gluedCofiberProjection : homotopyCofiber f ⟶ degreeShiftUp Y :=
  coneShiftProjection f≫degreeShiftUpMap (gluingBoundaryProjection W Y)

@[reassoc]
theorem gluedCofiberProjection_inl {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX f j i hij≫(gluedCofiberProjection f).f i =
      (gluingBoundaryProjection W Y).f j≫eqToHom
        (congrArg Y.X (show j=i-1 by have h : j+1=i := hij; omega)) := by
  have hj : j=i-1 := by have h : j+1=i := hij; omega
  subst j
  change inlX f (i-1) i hij≫(fstX f i (i-1) hij≫(gluingBoundaryProjection W Y).f (i-1)) = _
  rw [inlX_fstX_assoc,eqToHom_refl]
  exact (Category.comp_id _).symm

@[reassoc]
theorem gluedCofiberProjection_inr (i : ℤ) :
    inrX f i≫(gluedCofiberProjection f).f i=0 := by
  change inrX f i≫(fstX f i (i-1) _≫(gluingBoundaryProjection W Y).f (i-1))=0
  rw [inrX_fstX_assoc,zero_comp]

end Novikov
