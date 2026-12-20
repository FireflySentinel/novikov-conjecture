module

public import Novikov.SurgeryConeHomotopyMap
public import Novikov.SurgerySplitConeMaps
public import Novikov.SurgerySplitCancellation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def chainConeHomotopyIso {X Y : ChainComplex V ℤ} {f g : X ⟶ Y} (h : Homotopy f g) :
    HomologicalComplex.homotopyCofiber f ≅ HomologicalComplex.homotopyCofiber g := by
  let m₁ : Homotopy (f≫𝟙 Y) (𝟙 X≫g) :=
    (Homotopy.ofEq (Category.comp_id f)).trans (h.trans (Homotopy.ofEq (Category.id_comp g).symm))
  let m₂ : Homotopy (g≫𝟙 Y) (𝟙 X≫f) :=
    (Homotopy.ofEq (Category.comp_id g)).trans (h.symm.trans (Homotopy.ofEq (Category.id_comp f).symm))
  have hm₁ (i j : ℤ) : m₁.hom i j = h.hom i j := by
    simp only [m₁,Homotopy.trans,Homotopy.ofEq,zero_add,add_zero]
  have hm₂ (i j : ℤ) : m₂.hom i j = -h.hom i j := by
    simp only [m₂,Homotopy.trans,Homotopy.ofEq,Homotopy.symm,Pi.neg_apply,zero_add,add_zero]
  refine ⟨chainConeMapOfHomotopy m₁,chainConeMapOfHomotopy m₂,?_,?_⟩
  · apply HomologicalComplex.Hom.ext
    funext i
    let j := i-1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    apply ext_from_X f j i hij
    · change _ ≫ ((chainConeMapOfHomotopy m₁).f i ≫ (chainConeMapOfHomotopy m₂).f i) = _ ≫ 𝟙 _
      simp only [chainConeMapOfHomotopy_inl_assoc, add_comp, chainConeMapOfHomotopy_inl,
        chainConeMapOfHomotopy_inr,HomologicalComplex.id_f,Category.id_comp,Category.comp_id,
        hm₁, hm₂, Category.assoc, neg_comp, neg_add_cancel_right]
    · change _ ≫ ((chainConeMapOfHomotopy m₁).f i ≫ (chainConeMapOfHomotopy m₂).f i) = _ ≫ 𝟙 _
      simp only [chainConeMapOfHomotopy_inr_assoc,chainConeMapOfHomotopy_inr,
        HomologicalComplex.id_f,Category.id_comp,Category.comp_id]
  · apply HomologicalComplex.Hom.ext
    funext i
    let j := i-1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    apply ext_from_X g j i hij
    · change _ ≫ ((chainConeMapOfHomotopy m₂).f i ≫ (chainConeMapOfHomotopy m₁).f i) = _ ≫ 𝟙 _
      simp only [chainConeMapOfHomotopy_inl_assoc, add_comp, chainConeMapOfHomotopy_inl,
        chainConeMapOfHomotopy_inr,HomologicalComplex.id_f,Category.id_comp,Category.comp_id,
        hm₁, hm₂, Category.assoc, neg_comp, add_neg_cancel_right]
    · change _ ≫ ((chainConeMapOfHomotopy m₂).f i ≫ (chainConeMapOfHomotopy m₁).f i) = _ ≫ 𝟙 _
      simp only [chainConeMapOfHomotopy_inr_assoc,chainConeMapOfHomotopy_inr,
        HomologicalComplex.id_f,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem chainConeHomotopyIso_hom_inl {X Y : ChainComplex V ℤ} {f g : X ⟶ Y}
    (h : Homotopy f g) {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX f j i hij ≫ (chainConeHomotopyIso h).hom.f i =
      inlX g j i hij + h.hom j i ≫ inrX g i := by
  unfold chainConeHomotopyIso
  rw [chainConeMapOfHomotopy_inl]
  simp only [HomologicalComplex.id_f,Category.id_comp,Homotopy.trans,Homotopy.ofEq,zero_add,add_zero]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem chainConeHomotopyIso_hom_inr {X Y : ChainComplex V ℤ} {f g : X ⟶ Y} (h : Homotopy f g) (i : ℤ) :
    inrX f i ≫ (chainConeHomotopyIso h).hom.f i = inrX g i := by
  unfold chainConeHomotopyIso
  rw [chainConeMapOfHomotopy_inr,HomologicalComplex.id_f,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem chainConeHomotopyIso_inv_inl {X Y : ChainComplex V ℤ} {f g : X ⟶ Y}
    (h : Homotopy f g) {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX g j i hij ≫ (chainConeHomotopyIso h).inv.f i =
      inlX f j i hij + (-h.hom j i) ≫ inrX f i := by
  unfold chainConeHomotopyIso
  rw [chainConeMapOfHomotopy_inl]
  simp only [HomologicalComplex.id_f,Category.id_comp,Homotopy.trans,Homotopy.ofEq,
    Homotopy.symm,Pi.neg_apply,zero_add,add_zero]

def DegreewiseSplit.changeMiddle {X E E' Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) (e : E ≅ E') :
    DegreewiseSplit (f≫e.hom) (e.inv≫g) where
  retract i := e.inv.f i≫s.retract i
  sectionHom i := s.sectionHom i≫e.hom.f i
  inclusion_retract i := by
    change (f.f i≫e.hom.f i)≫e.inv.f i≫s.retract i=𝟙 _
    have h := congrArg (fun m => HomologicalComplex.Hom.f m i) e.hom_inv_id
    change e.hom.f i≫e.inv.f i=𝟙 _ at h
    rw [Category.assoc,← Category.assoc (e.hom.f i),h,Category.id_comp,s.inclusion_retract]
  section_projection i := by
    change (s.sectionHom i≫e.hom.f i)≫e.inv.f i≫g.f i=𝟙 _
    have h := congrArg (fun m => HomologicalComplex.Hom.f m i) e.hom_inv_id
    change e.hom.f i≫e.inv.f i=𝟙 _ at h
    rw [Category.assoc,← Category.assoc (e.hom.f i),h,Category.id_comp,s.section_projection]
  inclusion_projection i := by
    change (f.f i≫e.hom.f i)≫e.inv.f i≫g.f i=0
    have h := congrArg (fun m => HomologicalComplex.Hom.f m i) e.hom_inv_id
    change e.hom.f i≫e.inv.f i=𝟙 _ at h
    rw [Category.assoc,← Category.assoc (e.hom.f i),h,Category.id_comp,s.inclusion_projection]
  section_retract i := by
    have h := congrArg (fun m => HomologicalComplex.Hom.f m i) e.hom_inv_id
    change e.hom.f i≫e.inv.f i=𝟙 _ at h
    rw [Category.assoc,← Category.assoc (e.hom.f i),h,Category.id_comp,s.section_retract]
  split_identity i := by
    change (e.inv.f i≫s.retract i)≫f.f i≫e.hom.f i+
      (e.inv.f i≫g.f i)≫s.sectionHom i≫e.hom.f i = 𝟙 _
    have h := congrArg (fun m => HomologicalComplex.Hom.f m i) e.inv_hom_id
    change e.inv.f i≫e.hom.f i=𝟙 _ at h
    calc
      _ = e.inv.f i≫(s.retract i≫f.f i+g.f i≫s.sectionHom i)≫e.hom.f i := by
        simp only [Category.assoc,add_comp,comp_add]
      _ = _ := by rw [s.split_identity,Category.id_comp,h]

abbrev DegreewiseSplit.left {X Y Z : ChainComplex V ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} (_ : DegreewiseSplit f g) := f

abbrev DegreewiseSplit.right {X Y Z : ChainComplex V ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} (_ : DegreewiseSplit f g) := g

omit [HasFiniteBiproducts V] in
theorem DegreewiseSplit.chain_comp_zero {X Y Z : ChainComplex V ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} (s : DegreewiseSplit f g) : f≫g=0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact s.inclusion_projection i

def coneRightProjection {X Y Z : ChainComplex V ℤ} (f : X ⟶ Y) (q : Y ⟶ Z) (h : f≫q=0) :
    HomologicalComplex.homotopyCofiber f ⟶ Z := desc f q (Homotopy.ofEq h)

@[reassoc]
theorem coneRightProjection_inr {X Y Z : ChainComplex V ℤ} (f : X ⟶ Y) (q : Y ⟶ Z) (h : f≫q=0)
    (i : ℤ) :
    inrX f i≫(coneRightProjection f q h).f i=q.f i := inrX_desc_f _ _ _ _

@[reassoc]
theorem coneRightProjection_inl {X Y Z : ChainComplex V ℤ} (f : X ⟶ Y) (q : Y ⟶ Z) (h : f≫q=0)
    {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX f j i hij≫(coneRightProjection f q h).f i=0 := inlX_desc_f _ _ _ _ _ hij

set_option backward.isDefEq.respectTransparency false in
def coneRightSplitting {X Y Y' Z : ChainComplex V ℤ} {b : Y ⟶ Y'} {q : Y' ⟶ Z}
    (s : DegreewiseSplit b q) {f : X ⟶ Y} {f' : X ⟶ Y'} (h : f≫b=f') :
    DegreewiseSplit (chainConeMap (𝟙 X) b (h.trans (Category.id_comp _).symm))
      (coneRightProjection f' q (by rw [← h,Category.assoc,s.chain_comp_zero,comp_zero])) where
  retract i := coneDiagonalComponent f' f i (i-1) (by change i-1+1=i; omega) (𝟙 _) (s.retract i)
  sectionHom i := s.sectionHom i≫inrX f' i
  inclusion_retract i := by
    let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    rw [chainConeMap_diagonal (𝟙 X) b _ i (i-1) hij,coneDiagonalComponent_comp,
      HomologicalComplex.id_f,Category.id_comp,s.inclusion_retract]
    exact coneDiagonalComponent_identity f i (i-1) hij
  section_projection i := by
    rw [Category.assoc,coneRightProjection_inr,s.section_projection]
  inclusion_projection i := by
    let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X f (i-1) i hij
    · simp only [chainConeMap_inl_assoc,coneRightProjection_inl,comp_zero]
    · simp only [chainConeMap_inr_assoc,coneRightProjection_inr,s.inclusion_projection,comp_zero]
  section_retract i := by
    rw [Category.assoc,coneDiagonalComponent_inr,← Category.assoc,s.section_retract,zero_comp]
  split_identity i := by
    let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X f' (i-1) i hij
    · rw [comp_add,coneDiagonalComponent_inl_assoc,coneRightProjection_inl_assoc,zero_comp,add_zero,
        chainConeMap_inl,HomologicalComplex.id_f,Category.id_comp,Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [comp_add,coneDiagonalComponent_inr_assoc,coneRightProjection_inr_assoc,chainConeMap_inr,
        ← Category.assoc (s.retract i),← Category.assoc (q.f i),← add_comp,
        s.split_identity,Category.id_comp]
      exact (Category.comp_id _).symm

end Novikov
