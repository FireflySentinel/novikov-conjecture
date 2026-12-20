module

public import Novikov.ProjectiveLSpectrum
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Pretriangulated
open HomologicalComplex

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V]

abbrev chainReverse : ChainComplex V ℤ ⥤ CochainComplex V ℤ where
  obj X := {
    X i := X.X (-i)
    d i j := X.d (-i) (-j)
    shape i j h := X.shape _ _ (by
      intro h'
      apply h
      change i + 1 = j
      change -j + 1 = -i at h'
      omega)
    d_comp_d' i j k _ _ := X.d_comp_d _ _ _ }
  map f := {
    f i := f.f (-i)
    comm' i j _ := f.comm _ _ }

abbrev cochainReverse : CochainComplex V ℤ ⥤ ChainComplex V ℤ where
  obj X := {
    X i := X.X (-i)
    d i j := X.d (-i) (-j)
    shape i j h := X.shape _ _ (by
      intro h'
      apply h
      change j + 1 = i
      change -i + 1 = -j at h'
      omega)
    d_comp_d' i j k _ _ := X.d_comp_d _ _ _ }
  map f := {
    f i := f.f (-i)
    comm' i j _ := f.comm _ _ }

instance chainReverse_additive : (chainReverse (V := V)).Additive where
  map_add := by intro X Y f g; rfl

instance cochainReverse_additive : (cochainReverse (V := V)).Additive where
  map_add := by intro X Y f g; rfl

set_option backward.isDefEq.respectTransparency false in
def chainReverseHomotopy {X Y : ChainComplex V ℤ} {f g : X ⟶ Y} (h : Homotopy f g) :
    Homotopy (chainReverse.map f) (chainReverse.map g) where
  hom i j := h.hom (-i) (-j)
  zero i j hij := h.zero _ _ (by
    intro h'
    apply hij
    change j+1=i
    change -i+1= -j at h'
    omega)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) by rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i by change i-1+1=i; omega)]
    change f.f (-i) = X.d (-i) (-(i+1)) ≫ h.hom (-(i+1)) (-i) +
      h.hom (-i) (-(i-1)) ≫ Y.d (-(i-1)) (-i) + g.f (-i)
    have hh := h.comm (-i)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (-i) (-(i+1)) by change -(i+1)+1= -i; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (-(i-1)) (-i) by change -i+1= -(i-1); omega)] at hh
    exact hh

set_option backward.isDefEq.respectTransparency false in
def cochainReverseHomotopy {X Y : CochainComplex V ℤ} {f g : X ⟶ Y} (h : Homotopy f g) :
    Homotopy (cochainReverse.map f) (cochainReverse.map g) where
  hom i j := h.hom (-i) (-j)
  zero i j hij := h.zero _ _ (by
    intro h'
    apply hij
    change i+1=j
    change -j+1= -i at h'
    omega)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by rfl)]
    change f.f (-i) = X.d (-i) (-(i-1)) ≫ h.hom (-(i-1)) (-i) +
      h.hom (-i) (-(i+1)) ≫ Y.d (-(i+1)) (-i) + g.f (-i)
    have hh := h.comm (-i)
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-i) (-(i-1)) by change -i+1= -(i-1); omega),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-(i+1)) (-i) by change -(i+1)+1= -i; omega)] at hh
    exact hh

def chainReverseHomotopyEquiv {X Y : ChainComplex V ℤ} (h : HomotopyEquiv X Y) :
    HomotopyEquiv (chainReverse.obj X) (chainReverse.obj Y) where
  hom := chainReverse.map h.hom
  inv := chainReverse.map h.inv
  homotopyHomInvId := chainReverseHomotopy h.homotopyHomInvId
  homotopyInvHomId := chainReverseHomotopy h.homotopyInvHomId

def cochainReverseHomotopyEquiv {X Y : CochainComplex V ℤ} (h : HomotopyEquiv X Y) :
    HomotopyEquiv (cochainReverse.obj X) (cochainReverse.obj Y) where
  hom := cochainReverse.map h.hom
  inv := cochainReverse.map h.inv
  homotopyHomInvId := cochainReverseHomotopy h.homotopyHomInvId
  homotopyInvHomId := cochainReverseHomotopy h.homotopyInvHomId

theorem complex_d_transport (X : ChainComplex V ℤ) {i i' j j' : ℤ}
    (hi : i=i') (hj : j=j') :
    eqToHom (congrArg X.X hi) ≫ X.d i' j' = X.d i j ≫ eqToHom (congrArg X.X hj) := by
  subst i'
  subst j'
  simp

set_option backward.isDefEq.respectTransparency false in
def reverseChainTwiceIso (X : ChainComplex V ℤ) : cochainReverse.obj (chainReverse.obj X) ≅ X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => eqToIso (congrArg X.X (neg_neg i))) (by
      intro i j _
      exact complex_d_transport X (neg_neg i) (neg_neg j))

theorem complex_map_transport {X Y : ChainComplex V ℤ} (f : X ⟶ Y) {i j : ℤ}
    (h : i=j) : eqToHom (congrArg X.X h) ≫ f.f j = f.f i ≫ eqToHom (congrArg Y.X h) := by
  subst j
  simp

set_option backward.isDefEq.respectTransparency false in
theorem reverseChainTwiceIso_natural {X Y : ChainComplex V ℤ} (f : X ⟶ Y) :
    (reverseChainTwiceIso X).hom ≫ f =
      cochainReverse.map (chainReverse.map f) ≫ (reverseChainTwiceIso Y).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact complex_map_transport f (neg_neg i)

def chainReverse_reflectHomotopyEquiv {X Y : ChainComplex V ℤ} (f : X ⟶ Y)
    (e : HomotopyEquiv (chainReverse.obj X) (chainReverse.obj Y))
    (he : e.hom = chainReverse.map f) : HomotopyEquiv X Y := by
  let e' := (HomotopyEquiv.ofIso (reverseChainTwiceIso X).symm).trans
    ((cochainReverseHomotopyEquiv e).trans (HomotopyEquiv.ofIso (reverseChainTwiceIso Y)))
  have hh : e'.hom = f := by
    change (reverseChainTwiceIso X).inv ≫ cochainReverse.map e.hom ≫ (reverseChainTwiceIso Y).hom = f
    rw [he,← reverseChainTwiceIso_natural, Iso.inv_hom_id_assoc]
  exact { hom := f
          inv := e'.inv
          homotopyHomInvId := by rw [← hh]; exact e'.homotopyHomInvId
          homotopyInvHomId := by rw [← hh]; exact e'.homotopyInvHomId }

theorem chainReverse_reflectHomotopyEquiv_hom {X Y : ChainComplex V ℤ} (f : X ⟶ Y)
    (e : HomotopyEquiv (chainReverse.obj X) (chainReverse.obj Y)) (he : e.hom = chainReverse.map f) :
    (chainReverse_reflectHomotopyEquiv f e he).hom = f := rfl

variable [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem cochainMappingCone_homotopyEquiv
    {X Y X' Y' : CochainComplex V ℤ} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : HomotopyEquiv X X') (b : HomotopyEquiv Y Y')
    (h : f ≫ b.hom = a.hom ≫ f') :
    ∃ (e : HomotopyEquiv (CochainComplex.mappingCone f) (CochainComplex.mappingCone f')),
      e.hom = CochainComplex.mappingCone.map f f' a.hom b.hom h := by
  let q := HomotopyCategory.quotient V (ComplexShape.up ℤ)
  let m := CochainComplex.mappingCone.trianglehMapOfHomotopy (Homotopy.ofEq h)
  have ha : IsIso m.hom₁ := by
    change IsIso (q.map a.hom)
    exact (HomotopyCategory.quotient_inverts_homotopyEquivalences V (ComplexShape.up ℤ)) _ ⟨a,rfl⟩
  have hb : IsIso m.hom₂ := by
    change IsIso (q.map b.hom)
    exact (HomotopyCategory.quotient_inverts_homotopyEquivalences V (ComplexShape.up ℤ)) _ ⟨b,rfl⟩
  have hm := isIso₃_of_isIso₁₂ m
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f') ha hb
  have hm' : IsIso (q.map (CochainComplex.mappingCone.map f f' a.hom b.hom h)) := by
    rw [CochainComplex.mappingCone.map_eq_mapOfHomotopy]
    exact hm
  have he := (HomotopyCategory.inverseImage_quotient_isomorphisms V (ComplexShape.up ℤ))
  exact (congrArg (fun P => P (CochainComplex.mappingCone.map f f' a.hom b.hom h)) he).mp hm'

open HomologicalComplex.homotopyCofiber

set_option backward.isDefEq.respectTransparency false in
def reverseConeComponentIso {X Y : ChainComplex V ℤ} (f : X ⟶ Y) (i : ℤ) :
    (chainReverse.obj (homotopyCofiber f)).X i ≅ (CochainComplex.mappingCone (chainReverse.map f)).X i :=
  XIsoBiprod f (-i) (-(i+1)) (by change -(i+1)+1= -i; omega) ≪≫
    (XIsoBiprod (chainReverse.map f) i (i+1) rfl).symm

@[reassoc]
theorem reverseConeComponent_fst {X Y : ChainComplex V ℤ} (f : X ⟶ Y) (i : ℤ) :
    (reverseConeComponentIso f i).hom ≫ fstX (chainReverse.map f) i (i+1) rfl =
      fstX f (-i) (-(i+1)) (by change -(i+1)+1= -i; omega) := by
  change ((XIsoBiprod f (-i) (-(i+1)) _).hom ≫
    (XIsoBiprod (chainReverse.map f) i (i+1) rfl).inv) ≫
      ((XIsoBiprod (chainReverse.map f) i (i+1) rfl).hom ≫ biprod.fst) =
    (XIsoBiprod f (-i) (-(i+1)) _).hom ≫ biprod.fst
  simp

theorem cone_sndX_eq {ι : Type*} {c : ComplexShape ι} [DecidableRel c.Rel] {X Y : HomologicalComplex V c}
    (f : X ⟶ Y) [HasHomotopyCofiber f] (i j : ι) (h : c.Rel i j) :
    sndX f i = (XIsoBiprod f i j h).hom ≫ biprod.snd := by
  obtain rfl := c.next_eq' h
  exact dite_eq_left h

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem reverseConeComponent_snd {X Y : ChainComplex V ℤ} (f : X ⟶ Y) (i : ℤ) :
    (reverseConeComponentIso f i).hom ≫ sndX (chainReverse.map f) i = sndX f (-i) := by
  rw [cone_sndX_eq (chainReverse.map f) i (i+1) rfl,
    cone_sndX_eq f (-i) (-(i+1)) (by change -(i+1)+1= -i; omega)]
  change ((XIsoBiprod f (-i) (-(i+1)) _).hom ≫
    (XIsoBiprod (chainReverse.map f) i (i+1) rfl).inv) ≫
      ((XIsoBiprod (chainReverse.map f) i (i+1) rfl).hom ≫ biprod.snd) =
    (XIsoBiprod f (-i) (-(i+1)) _).hom ≫ biprod.snd
  simp

set_option backward.isDefEq.respectTransparency false in
def reverseConeIso {X Y : ChainComplex V ℤ} (f : X ⟶ Y) :
    chainReverse.obj (homotopyCofiber f) ≅ CochainComplex.mappingCone (chainReverse.map f) :=
  HomologicalComplex.Hom.isoOfComponents (reverseConeComponentIso f) (by
    intro i j h
    change i+1=j at h
    subst j
    apply ext_to_X (chainReverse.map f) (i+1) ((i+1)+1) rfl
    · change ((reverseConeComponentIso f i).hom ≫ HomologicalComplex.homotopyCofiber.d
        (chainReverse.map f) i (i+1)) ≫ fstX (chainReverse.map f) (i+1) (i+1+1) rfl =
        (HomologicalComplex.homotopyCofiber.d f (-i) (-(i+1)) ≫ (reverseConeComponentIso f (i+1)).hom) ≫
          fstX (chainReverse.map f) (i+1) (i+1+1) rfl
      rw [Category.assoc,d_fstX _ _ _ _ rfl rfl,Category.assoc,reverseConeComponent_fst,
        d_fstX _ _ _ _ (by change -(i+1)+1= -i; omega)
          (by change -(i+1+1)+1= -(i+1); omega)]
      rw [comp_neg]
      have hh := congrArg (fun t => t ≫ X.d (-(i+1)) (-(i+1+1))) (reverseConeComponent_fst f i)
      exact congrArg Neg.neg (by simpa only [Category.assoc] using hh)
    · change ((reverseConeComponentIso f i).hom ≫ HomologicalComplex.homotopyCofiber.d
        (chainReverse.map f) i (i+1)) ≫ sndX (chainReverse.map f) (i+1) =
        (HomologicalComplex.homotopyCofiber.d f (-i) (-(i+1)) ≫ (reverseConeComponentIso f (i+1)).hom) ≫
          sndX (chainReverse.map f) (i+1)
      rw [Category.assoc,d_sndX _ _ _ rfl,Category.assoc,reverseConeComponent_snd,
        d_sndX _ _ _ (by change -(i+1)+1= -i; omega),comp_add]
      have hh₁ := congrArg (fun t => t ≫ f.f (-(i+1))) (reverseConeComponent_fst f i)
      have hh₂ := congrArg (fun t => t ≫ Y.d (-i) (-(i+1))) (reverseConeComponent_snd f i)
      exact congrArg₂ (·+·) (by simpa only [Category.assoc] using hh₁)
        (by simpa only [Category.assoc] using hh₂))

def chainConeMapHomotopy {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') : Homotopy (f ≫ (b ≫ inr f')) 0 :=
  (Homotopy.ofEq (by rw [← Category.assoc,h,Category.assoc])).trans
    (((inrCompHomotopy f' (fun i => ⟨i+1,rfl⟩)).compLeft a).trans
      (Homotopy.ofEq comp_zero))

def chainConeMap {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') : homotopyCofiber f ⟶ homotopyCofiber f' :=
  desc f (b ≫ inr f') (chainConeMapHomotopy a b h)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem chainConeMap_inl {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX f j i hij ≫ (chainConeMap a b h).f i = a.f j ≫ inlX f' j i hij := by
  rw [chainConeMap,inlX_desc_f]
  simp [chainConeMapHomotopy,Homotopy.trans,Homotopy.ofEq,Homotopy.compLeft,
    inrCompHomotopy_hom _ _ _ _ hij]

@[reassoc]
theorem chainConeMap_inr {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') (i : ℤ) :
    inrX f i ≫ (chainConeMap a b h).f i = b.f i ≫ inrX f' i := by
  rw [chainConeMap,inrX_desc_f]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem reverseConeComponent_inl {X Y : ChainComplex V ℤ} (f : X ⟶ Y) (i : ℤ) :
    inlX f (-(i+1)) (-i) (by change -(i+1)+1= -i; omega) ≫
      (reverseConeComponentIso f i).hom = inlX (chainReverse.map f) (i+1) i rfl := by
  apply ext_to_X (chainReverse.map f) i (i+1) rfl
  · rw [Category.assoc,reverseConeComponent_fst,inlX_fstX,inlX_fstX]
  · rw [Category.assoc,reverseConeComponent_snd,inlX_sndX,inlX_sndX]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem reverseConeComponent_inr {X Y : ChainComplex V ℤ} (f : X ⟶ Y) (i : ℤ) :
    inrX f (-i) ≫ (reverseConeComponentIso f i).hom = inrX (chainReverse.map f) i := by
  apply ext_to_X (chainReverse.map f) i (i+1) rfl
  · rw [Category.assoc,reverseConeComponent_fst,inrX_fstX,inrX_fstX]
  · rw [Category.assoc,reverseConeComponent_snd,inrX_sndX,inrX_sndX]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem cochainConeMap_inl {X Y X' Y' : CochainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') (i : ℤ) :
    inlX f (i+1) i rfl ≫ (CochainComplex.mappingCone.map f f' a b h).f i =
      a.f (i+1) ≫ inlX f' (i+1) i rfl := by
  unfold CochainComplex.mappingCone.map
  have hh : (i+1)+(-1)=i := by omega
  rw [show inlX f (i+1) i rfl = (CochainComplex.mappingCone.inl f).v (i+1) i hh from rfl,
    CochainComplex.mappingCone.inl_v_desc_f,
    CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,CochainComplex.HomComplex.Cochain.ofHom_v]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem cochainConeMap_inr {X Y X' Y' : CochainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') (i : ℤ) :
    inrX f i ≫ (CochainComplex.mappingCone.map f f' a b h).f i =
      b.f i ≫ inrX f' i := by
  unfold CochainComplex.mappingCone.map
  exact CochainComplex.mappingCone.inr_f_desc_f _ _ _ _ _

omit [HasFiniteBiproducts V] in
theorem chainReverse_comm {X Y X' Y' : ChainComplex V ℤ} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') :
    chainReverse.map f ≫ chainReverse.map b = chainReverse.map a ≫ chainReverse.map f' :=
  congrArg chainReverse.map h

set_option backward.isDefEq.respectTransparency false in
theorem reverseConeIso_natural {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') :
    chainReverse.map (chainConeMap a b h) ≫ (reverseConeIso f').hom =
      (reverseConeIso f).hom ≫ CochainComplex.mappingCone.map (chainReverse.map f)
        (chainReverse.map f') (chainReverse.map a) (chainReverse.map b) (chainReverse_comm a b h) := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (chainConeMap a b h).f (-i) ≫ (reverseConeComponentIso f' i).hom =
    (reverseConeComponentIso f i).hom ≫ (CochainComplex.mappingCone.map (chainReverse.map f)
      (chainReverse.map f') (chainReverse.map a) (chainReverse.map b) (chainReverse_comm a b h)).f i
  apply ext_from_X f (-(i+1)) (-i) (by change -(i+1)+1= -i; omega)
  · rw [← Category.assoc,chainConeMap_inl,Category.assoc,reverseConeComponent_inl,
      ← Category.assoc,reverseConeComponent_inl,cochainConeMap_inl]
  · rw [← Category.assoc,chainConeMap_inr,Category.assoc,reverseConeComponent_inr,
      ← Category.assoc,reverseConeComponent_inr,cochainConeMap_inr]

def chainConeMapHomotopyEquiv
    {X Y X' Y' : ChainComplex V ℤ} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : HomotopyEquiv X X') (b : HomotopyEquiv Y Y') (h : f ≫ b.hom = a.hom ≫ f') :
    HomotopyEquiv (homotopyCofiber f) (homotopyCofiber f') := by
  let hex := cochainMappingCone_homotopyEquiv
    (chainReverseHomotopyEquiv a) (chainReverseHomotopyEquiv b) (chainReverse_comm a.hom b.hom h)
  let e := Classical.choose hex
  have he : e.hom = CochainComplex.mappingCone.map (chainReverse.map f) (chainReverse.map f')
    (chainReverse.map a.hom) (chainReverse.map b.hom) (chainReverse_comm a.hom b.hom h) := Classical.choose_spec hex
  let e'  := (HomotopyEquiv.ofIso (reverseConeIso f)).trans
    (e.trans (HomotopyEquiv.ofIso (reverseConeIso f').symm))
  have hh : e'.hom = chainReverse.map (chainConeMap a.hom b.hom h) := by
    change (reverseConeIso f).hom ≫ e.hom ≫ (reverseConeIso f').inv = _
    rw [he,← Category.assoc,← reverseConeIso_natural,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  exact chainReverse_reflectHomotopyEquiv (chainConeMap a.hom b.hom h) e' hh

def homotopyContractibleOfEquiv {X Y : ChainComplex V ℤ}
    (e : HomotopyEquiv X Y) (h : Homotopy (𝟙 Y) 0) : Homotopy (𝟙 X) 0 :=
  e.homotopyHomInvId.symm.trans
    (((Homotopy.ofEq (Category.comp_id e.hom).symm).trans (h.compLeft e.hom)).compRight e.inv |>.trans
      (Homotopy.ofEq (by rw [comp_zero,zero_comp])))

section ChainContractibleCone

variable [HasZeroObject V]

set_option backward.isDefEq.respectTransparency false in
theorem chainCone_contractible_iff {X Y : ChainComplex V ℤ} (f : X ⟶ Y) :
    Nonempty (Homotopy (𝟙 (homotopyCofiber f)) 0) ↔
      HomologicalComplex.homotopyEquivalences _ _ f := by
  let fr := chainReverse.map f
  let E := CochainComplex.mappingCone fr
  let Q := HomotopyCategory.quotient V (ComplexShape.up ℤ)
  let hT := HomotopyCategory.mappingCone_triangleh_distinguished fr
  have hcochain : IsZero (Q.obj E) ↔ IsIso (Q.map fr) :=
    Triangle.isZero₃_iff_isIso₁ _ hT
  have hc : Nonempty (Homotopy (𝟙 E) 0) ↔
      HomologicalComplex.homotopyEquivalences _ _ fr :=
    (HomotopyCategory.isZero_quotient_obj_iff E).symm.trans
      (hcochain.trans (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences fr))
  constructor
  · rintro ⟨h⟩
    let e := HomotopyEquiv.ofIso (reverseConeIso f).symm
    have hr : Homotopy (𝟙 (chainReverse.obj (homotopyCofiber f))) 0 := chainReverseHomotopy h
    have hh := e.homotopyHomInvId.symm.trans
      (((Homotopy.ofEq (Category.comp_id e.hom).symm).trans (hr.compLeft e.hom)).compRight e.inv |>.trans
        (Homotopy.ofEq (by rw [comp_zero,zero_comp])))
    obtain ⟨ef,hef⟩ := hc.mp ⟨hh⟩
    exact ⟨chainReverse_reflectHomotopyEquiv f ef hef,
      chainReverse_reflectHomotopyEquiv_hom f ef hef⟩
  · rintro ⟨e,he⟩
    have hr : HomologicalComplex.homotopyEquivalences _ _ fr :=
      ⟨chainReverseHomotopyEquiv e,congrArg chainReverse.map he⟩
    obtain ⟨hh⟩ := hc.mpr hr
    let eC := HomotopyEquiv.ofIso (reverseConeIso f)
    have hC := eC.homotopyHomInvId.symm.trans
      (((Homotopy.ofEq (Category.comp_id eC.hom).symm).trans (hh.compLeft eC.hom)).compRight eC.inv |>.trans
        (Homotopy.ofEq (by rw [comp_zero,zero_comp])))
    have hrev : Homotopy (𝟙 (cochainReverse.obj (chainReverse.obj (homotopyCofiber f)))) 0 :=
      cochainReverseHomotopy hC
    exact ⟨homotopyContractibleOfEquiv (HomotopyEquiv.ofIso (reverseChainTwiceIso _).symm) hrev⟩

end ChainContractibleCone

end Novikov
