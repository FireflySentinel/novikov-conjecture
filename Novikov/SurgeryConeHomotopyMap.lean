module

public import Novikov.SurgeryCone

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Pretriangulated
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def chainConeNullHomotopy {X Y X' Y' : ChainComplex V ℤ} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (h : Homotopy (f ≫ b) (a ≫ f')) :
    Homotopy (f ≫ (b ≫ inr f')) 0 :=
  (Homotopy.ofEq (Category.assoc _ _ _).symm).trans <| (h.compRight (inr f')).trans <|
    (Homotopy.ofEq (Category.assoc _ _ _)).trans <|
      ((inrCompHomotopy f' (fun i => ⟨i+1,rfl⟩)).compLeft a).trans (Homotopy.ofEq comp_zero)

def chainConeMapOfHomotopy {X Y X' Y' : ChainComplex V ℤ} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (h : Homotopy (f ≫ b) (a ≫ f')) :
    HomologicalComplex.homotopyCofiber f ⟶ HomologicalComplex.homotopyCofiber f' :=
  desc f (b ≫ inr f') (chainConeNullHomotopy h)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem chainConeMapOfHomotopy_inl {X Y X' Y' : ChainComplex V ℤ} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (h : Homotopy (f ≫ b) (a ≫ f'))
    {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX f j i hij ≫ (chainConeMapOfHomotopy h).f i =
      a.f j ≫ inlX f' j i hij + h.hom j i ≫ inrX f' i := by
  rw [chainConeMapOfHomotopy,inlX_desc_f]
  simp only [chainConeNullHomotopy,Homotopy.trans,Homotopy.ofEq,Homotopy.compRight,Homotopy.compLeft,
    zero_add,add_zero,inr_f]
  change (show X.X j ⟶ (HomologicalComplex.homotopyCofiber f').X i from h.hom j i ≫ inrX f' i) +
    a.f j ≫ (inrCompHomotopy f' _).hom j i =
    a.f j ≫ inlX f' j i hij + h.hom j i ≫ inrX f' i
  rw [inrCompHomotopy_hom _ _ _ _ hij]
  exact add_comm _ _

@[reassoc]
theorem chainConeMapOfHomotopy_inr {X Y X' Y' : ChainComplex V ℤ} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (h : Homotopy (f ≫ b) (a ≫ f')) (i : ℤ) :
    inrX f i ≫ (chainConeMapOfHomotopy h).f i = b.f i ≫ inrX f' i :=
  inrX_desc_f _ _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem cochainConeMapOfHomotopy_inl {X Y X' Y' : CochainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Homotopy (f ≫ b) (a ≫ f')) (i : ℤ) :
    inlX f (i+1) i rfl ≫ (CochainComplex.mappingCone.mapOfHomotopy h).f i =
      a.f (i+1) ≫ inlX f' (i+1) i rfl + h.hom (i+1) i ≫ inrX f' i := by
  unfold CochainComplex.mappingCone.mapOfHomotopy
  have hh : (i+1)+(-1)=i := by omega
  rw [show inlX f (i+1) i rfl = (CochainComplex.mappingCone.inl f).v (i+1) i hh from rfl,
    CochainComplex.mappingCone.inl_v_desc_f]
  simp only [CochainComplex.HomComplex.Cochain.add_v,
    CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,CochainComplex.HomComplex.Cochain.ofHom_v,
    CochainComplex.HomComplex.Cochain.comp_zero_cochain_v]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem cochainConeMapOfHomotopy_inr {X Y X' Y' : CochainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Homotopy (f ≫ b) (a ≫ f')) (i : ℤ) :
    inrX f i ≫ (CochainComplex.mappingCone.mapOfHomotopy h).f i = b.f i ≫ inrX f' i := by
  unfold CochainComplex.mappingCone.mapOfHomotopy
  exact CochainComplex.mappingCone.inr_f_desc_f _ _ _ _ _

abbrev chainReverseSquareHomotopy {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Homotopy (f ≫ b) (a ≫ f')) :
    Homotopy (chainReverse.map f ≫ chainReverse.map b) (chainReverse.map a ≫ chainReverse.map f') :=
  chainReverseHomotopy h

set_option backward.isDefEq.respectTransparency false in
theorem reverseConeIso_natural_homotopy {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Homotopy (f ≫ b) (a ≫ f')) :
    chainReverse.map (chainConeMapOfHomotopy h) ≫ (reverseConeIso f').hom =
      (reverseConeIso f).hom ≫ CochainComplex.mappingCone.mapOfHomotopy (chainReverseSquareHomotopy h) := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (chainConeMapOfHomotopy h).f (-i) ≫ (reverseConeComponentIso f' i).hom =
    (reverseConeComponentIso f i).hom ≫ (CochainComplex.mappingCone.mapOfHomotopy (chainReverseSquareHomotopy h)).f i
  apply ext_from_X f (-(i+1)) (-i) (by change -(i+1)+1= -i; omega)
  · rw [← Category.assoc,chainConeMapOfHomotopy_inl,add_comp,Category.assoc,Category.assoc,
      reverseConeComponent_inl,reverseConeComponent_inr,
      ← Category.assoc,reverseConeComponent_inl,cochainConeMapOfHomotopy_inl]
    rfl
  · rw [← Category.assoc,chainConeMapOfHomotopy_inr,Category.assoc,reverseConeComponent_inr,
      ← Category.assoc,reverseConeComponent_inr,cochainConeMapOfHomotopy_inr]

set_option backward.isDefEq.respectTransparency false in
def chainConeMapOfHomotopyEquiv {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : HomotopyEquiv X X') (b : HomotopyEquiv Y Y')
    (h : Homotopy (f ≫ b.hom) (a.hom ≫ f')) :
    HomotopyEquiv (HomologicalComplex.homotopyCofiber f) (HomologicalComplex.homotopyCofiber f') := by
  let m := CochainComplex.mappingCone.trianglehMapOfHomotopy (chainReverseSquareHomotopy h)
  have ha : IsIso m.hom₁ := by
    exact (HomotopyCategory.quotient_inverts_homotopyEquivalences V (ComplexShape.up ℤ)) _
      ⟨chainReverseHomotopyEquiv a,rfl⟩
  have hb : IsIso m.hom₂ := by
    exact (HomotopyCategory.quotient_inverts_homotopyEquivalences V (ComplexShape.up ℤ)) _
      ⟨chainReverseHomotopyEquiv b,rfl⟩
  have hm := isIso₃_of_isIso₁₂ m
    (HomotopyCategory.mappingCone_triangleh_distinguished (chainReverse.map f))
    (HomotopyCategory.mappingCone_triangleh_distinguished (chainReverse.map f')) ha hb
  have hx : HomologicalComplex.homotopyEquivalences _ _
      (CochainComplex.mappingCone.mapOfHomotopy (chainReverseSquareHomotopy h)) :=
    (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).mp hm
  let e := Classical.choose hx
  have he : e.hom = CochainComplex.mappingCone.mapOfHomotopy (chainReverseSquareHomotopy h) := Classical.choose_spec hx
  let e' := (HomotopyEquiv.ofIso (reverseConeIso f)).trans
    (e.trans (HomotopyEquiv.ofIso (reverseConeIso f').symm))
  have hh : e'.hom = chainReverse.map (chainConeMapOfHomotopy h) := by
    change (reverseConeIso f).hom ≫ e.hom ≫ (reverseConeIso f').inv = _
    rw [he,← Category.assoc,← reverseConeIso_natural_homotopy h,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  exact chainReverse_reflectHomotopyEquiv (chainConeMapOfHomotopy h) e' hh

end Novikov
