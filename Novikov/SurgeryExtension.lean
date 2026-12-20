module

public import Novikov.SurgeryCone

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

structure ExtensionDatum (X Y : ChainComplex V ℤ) where
  off : ∀ i j, Y.X i ⟶ X.X j
  shape : ∀ i j, ¬(ComplexShape.down ℤ).Rel i j → off i j = 0
  cycle : ∀ i j k, off i j ≫ X.d j k + Y.d i j ≫ off j k = 0

def extensionDifferential {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i j : ℤ) :
    (X.X i ⊞ Y.X i) ⟶ (X.X j ⊞ Y.X j) :=
  biprod.lift (biprod.fst ≫ X.d i j + biprod.snd ≫ t.off i j) (biprod.snd ≫ Y.d i j)

@[simp, reassoc]
theorem extensionDifferential_fst {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i j : ℤ) :
    extensionDifferential t i j ≫ biprod.fst = biprod.fst ≫ X.d i j + biprod.snd ≫ t.off i j := by
  simp [extensionDifferential]

@[simp, reassoc]
theorem extensionDifferential_snd {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i j : ℤ) :
    extensionDifferential t i j ≫ biprod.snd = biprod.snd ≫ Y.d i j := by
  simp [extensionDifferential]

@[simp, reassoc]
theorem extensionInl_d {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i j : ℤ) :
    biprod.inl ≫ extensionDifferential t i j = X.d i j ≫ biprod.inl := by
  apply biprod.hom_ext <;> simp

@[simp, reassoc]
theorem extensionInr_d {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i j : ℤ) :
    biprod.inr ≫ extensionDifferential t i j =
      t.off i j ≫ biprod.inl + Y.d i j ≫ biprod.inr := by
  apply biprod.hom_ext <;> simp

abbrev extensionChain {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) : ChainComplex V ℤ where
  X i := X.X i ⊞ Y.X i
  d := extensionDifferential t
  shape i j hij := by
    apply biprod.hom_ext <;> simp [X.shape _ _ hij,Y.shape _ _ hij,t.shape i j hij]
  d_comp_d' i j k _ _ := by
    apply biprod.hom_ext
    · simp only [Category.assoc,extensionDifferential_fst, comp_add,
        extensionDifferential_fst_assoc,extensionDifferential_snd_assoc,add_comp,
        HomologicalComplex.d_comp_d,comp_zero,zero_add,zero_comp]
      rw [← comp_add,t.cycle,comp_zero]
    · simp only [Category.assoc, extensionDifferential_snd, extensionDifferential_snd_assoc,
        HomologicalComplex.d_comp_d, comp_zero, zero_comp]

set_option backward.isDefEq.respectTransparency false in
def extensionInclusion {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) : X ⟶ extensionChain t where
  f _ := biprod.inl
  comm' i j _ := extensionInl_d t i j

set_option backward.isDefEq.respectTransparency false in
def extensionProjection {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) : extensionChain t ⟶ Y where
  f _ := biprod.snd
  comm' i j _ := (extensionDifferential_snd t i j).symm

theorem extension_inclusion_projection {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) :
    extensionInclusion t ≫ extensionProjection t = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact biprod.inl_snd

set_option backward.isDefEq.respectTransparency false in
def extensionMap {X Y X' Y' : ChainComplex V ℤ} (t : ExtensionDatum X Y) (t' : ExtensionDatum X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : ∀ i j, t.off i j ≫ f.f j = g.f i ≫ t'.off i j) :
    extensionChain t ⟶ extensionChain t' where
  f i := biprod.map (f.f i) (g.f i)
  comm' i j _ := by
    change biprod.map (f.f i) (g.f i) ≫ extensionDifferential t' i j =
      extensionDifferential t i j ≫ biprod.map (f.f j) (g.f j)
    apply biprod.hom_ext
    · simp only [Category.assoc,extensionDifferential_fst,comp_add,biprod.map_fst_assoc,
        biprod.map_snd_assoc,biprod.map_fst,extensionDifferential_fst_assoc,add_comp]
      rw [f.comm,h]
    · simp only [Category.assoc,extensionDifferential_snd,biprod.map_snd_assoc,
        biprod.map_snd,extensionDifferential_snd_assoc]
      rw [g.comm]

abbrev degreeShiftOne (Y : ChainComplex V ℤ) : ChainComplex V ℤ where
  X i := Y.X (i+1)
  d i j := -Y.d (i+1) (j+1)
  shape i j hij := by
    rw [Y.shape,neg_zero]
    intro h
    apply hij
    change j+1=i
    change (j+1)+1=i+1 at h
    omega
  d_comp_d' i j k _ _ := by rw [CategoryTheory.Preadditive.neg_comp_neg,HomologicalComplex.d_comp_d]

abbrev degreeShiftOneMap {Y Y' : ChainComplex V ℤ} (g : Y ⟶ Y') :
    degreeShiftOne Y ⟶ degreeShiftOne Y' where
  f i := g.f (i+1)
  comm' i j _ := by
    change g.f (i+1) ≫ (-Y'.d (i+1) (j+1)) = (-Y.d (i+1) (j+1)) ≫ g.f (j+1)
    rw [comp_neg,neg_comp,g.comm]

set_option backward.isDefEq.respectTransparency false in
def degreeShiftOneHomotopy {Y Y' : ChainComplex V ℤ} {g g' : Y ⟶ Y'} (h : Homotopy g g') :
    Homotopy (degreeShiftOneMap g) (degreeShiftOneMap g') where
  hom i j := -h.hom (i+1) (j+1)
  zero i j hij := by
    rw [h.zero,neg_zero]
    intro hh
    apply hij
    change i+1=j
    change (i+1)+1=j+1 at hh
    omega
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by rfl)]
    change g.f (i+1) = (-Y.d (i+1) (i-1+1)) ≫ (-h.hom (i-1+1) (i+1)) +
      (-h.hom (i+1) (i+1+1)) ≫ (-Y'.d (i+1+1) (i+1)) + g'.f (i+1)
    rw [CategoryTheory.Preadditive.neg_comp_neg,CategoryTheory.Preadditive.neg_comp_neg]
    have hh := h.comm (i+1)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (i+1) (i-1+1) by change i-1+1+1=i+1; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1+1) (i+1) by rfl)] at hh
    exact hh

def degreeShiftOneHomotopyEquiv {Y Y' : ChainComplex V ℤ} (e : HomotopyEquiv Y Y') :
    HomotopyEquiv (degreeShiftOne Y) (degreeShiftOne Y') where
  hom := degreeShiftOneMap e.hom
  inv := degreeShiftOneMap e.inv
  homotopyHomInvId := degreeShiftOneHomotopy e.homotopyHomInvId
  homotopyInvHomId := degreeShiftOneHomotopy e.homotopyInvHomId

def extensionArrow {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) : degreeShiftOne Y ⟶ X where
  f i := t.off (i+1) i
  comm' i j h := by
    change t.off (i+1) i ≫ X.d i j = (-Y.d (i+1) (j+1)) ≫ t.off (j+1) j
    have hij : j+1=i := h
    have hh := t.cycle (i+1) i j
    rw [hij,neg_comp]
    exact eq_neg_of_add_eq_zero_left hh

set_option backward.isDefEq.respectTransparency false in
omit [HasFiniteBiproducts V] in
theorem extensionArrow_natural {X Y X' Y' : ChainComplex V ℤ} (t : ExtensionDatum X Y)
    (t' : ExtensionDatum X' Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ i j, t.off i j ≫ f.f j = g.f i ≫ t'.off i j) :
    extensionArrow t ≫ f = degreeShiftOneMap g ≫ extensionArrow t' := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact h (i+1) i

open HomologicalComplex.homotopyCofiber

set_option backward.isDefEq.respectTransparency false in
def extensionConeComponent {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (homotopyCofiber (extensionArrow t)).X i ≅ (extensionChain t).X i := by
  have h : j+1=i := hij
  exact XIsoBiprod (extensionArrow t) i j hij ≪≫
    biprod.mapIso (eqToIso (congrArg Y.X h)) (Iso.refl (X.X i)) ≪≫ biprod.braiding _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem extensionConeComponent_inl {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (extensionArrow t) j i hij ≫ (extensionConeComponent t i j hij).hom =
      eqToHom (congrArg Y.X (show j+1=i from hij)) ≫ biprod.inr := by
  have hb : biprod.inl ≫ (biprod.braiding (Y.X i) (X.X i)).hom =
      (biprod.inr : Y.X i ⟶ _) := by
    rw [← biprod.braiding'_eq_braiding]
    simp
  simp only [extensionConeComponent,Iso.trans_hom,inlX_XIsoBiprod_hom_assoc,
    biprod.mapIso,biprod.inl_map_assoc,eqToIso.hom,hb]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem extensionConeComponent_inr {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    inrX (extensionArrow t) i ≫ (extensionConeComponent t i j hij).hom = biprod.inl := by
  have hb : biprod.inr ≫ (biprod.braiding (Y.X i) (X.X i)).hom =
      (biprod.inl : X.X i ⟶ _) := by
    rw [← biprod.braiding'_eq_braiding]
    simp
  simp only [extensionConeComponent,Iso.trans_hom,inrX_XIsoBiprod_hom_assoc,
    biprod.mapIso,biprod.inr_map_assoc,Iso.refl_hom,Category.id_comp,hb]

theorem extensionConeComponent_independent
    {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i j k : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) (hik : (ComplexShape.down ℤ).Rel i k) :
    extensionConeComponent t i j hij = extensionConeComponent t i k hik := by
  have e : j=k := (ComplexShape.down ℤ).next_eq hij hik
  subst k
  rfl

def extensionConeChainComponent {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y)
    (i : ℤ) : (homotopyCofiber (extensionArrow t)).X i ≅ (extensionChain t).X i :=
  extensionConeComponent t i (i-1) (by change i-1+1=i; omega)

set_option backward.isDefEq.respectTransparency false in
def extensionConeIso {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) :
    homotopyCofiber (extensionArrow t) ≅ extensionChain t :=
  HomologicalComplex.Hom.isoOfComponents (extensionConeChainComponent t) (by
    intro i j hij
    let k := j-1
    have hjk : (ComplexShape.down ℤ).Rel j k := by change j-1+1=j; omega
    unfold extensionConeChainComponent
    rw [extensionConeComponent_independent t i (i-1) j _ hij,
      extensionConeComponent_independent t j (j-1) k _ hjk]
    apply ext_from_X (extensionArrow t) j i hij
    · change inlX (extensionArrow t) j i hij ≫
        ((extensionConeComponent t i j hij).hom ≫ extensionDifferential t i j) =
        inlX (extensionArrow t) j i hij ≫
          ((HomologicalComplex.homotopyCofiber.d (extensionArrow t) i j) ≫
            (extensionConeComponent t j k hjk).hom)
      rw [extensionConeComponent_inl_assoc,extensionInr_d,← Category.assoc (inlX _ _ _ _),
        inlX_d _ _ _ _ hij hjk,add_comp]
      have hleft := congrArg (fun e => -((degreeShiftOne Y).d j k ≫ e))
        (extensionConeComponent_inl t j k hjk)
      have hright := congrArg (fun e => (extensionArrow t).f j ≫ e)
        (extensionConeComponent_inr t j k hjk)
      have hh := congrArg₂ (· + ·) hleft hright
      have he : ((-((degreeShiftOne Y).d j k ≫ inlX (extensionArrow t) k j hjk)) ≫
          (extensionConeComponent t j k hjk).hom +
          ((extensionArrow t).f j ≫ inrX (extensionArrow t) j) ≫
            (extensionConeComponent t j k hjk).hom) =
        -((degreeShiftOne Y).d j k ≫
          (eqToHom (congrArg Y.X (show k+1=j from hjk)) ≫ biprod.inr)) +
          (extensionArrow t).f j ≫ biprod.inl := by
        simpa only [neg_comp,Category.assoc] using hh
      refine Eq.trans ?_ he.symm
      have h₁ : j+1=i := hij
      have h₂ : k+1=j := hjk
      change eqToHom (congrArg Y.X h₁) ≫
        (t.off i j ≫ biprod.inl + Y.d i j ≫ biprod.inr) =
        -((-Y.d (j+1) (k+1)) ≫ eqToHom (congrArg Y.X h₂) ≫ biprod.inr) +
          t.off (j+1) j ≫ biprod.inl
      rw [neg_comp,neg_neg,comp_add]
      have hd := complex_d_transport Y h₁ h₂
      have hoff : eqToHom (congrArg Y.X h₁) ≫ t.off i j = t.off (j+1) j := by
        subst i
        simp
      rw [← Category.assoc _ (t.off i j), hoff,← Category.assoc _ (Y.d i j),hd,Category.assoc]
      exact add_comm _ _
    · change inrX (extensionArrow t) i ≫
        ((extensionConeComponent t i j hij).hom ≫ extensionDifferential t i j) =
        inrX (extensionArrow t) i ≫
          ((HomologicalComplex.homotopyCofiber.d (extensionArrow t) i j) ≫
            (extensionConeComponent t j k hjk).hom)
      rw [extensionConeComponent_inr_assoc,extensionInl_d,inrX_d_assoc,extensionConeComponent_inr])

set_option backward.isDefEq.respectTransparency false in
theorem extensionConeIso_natural {X Y X' Y' : ChainComplex V ℤ}
    (t : ExtensionDatum X Y) (t' : ExtensionDatum X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : ∀ i j, t.off i j ≫ f.f j = g.f i ≫ t'.off i j) :
    (extensionConeIso t).hom ≫ extensionMap t t' f g h =
      chainConeMap (degreeShiftOneMap g) f (extensionArrow_natural t t' f g h) ≫
        (extensionConeIso t').hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change (i-1)+1=i; omega
  change (extensionConeComponent t i j hij).hom ≫ biprod.map (f.f i) (g.f i) =
    (chainConeMap (degreeShiftOneMap g) f (extensionArrow_natural t t' f g h)).f i ≫
      (extensionConeComponent t' i j hij).hom
  apply ext_from_X (extensionArrow t) j i hij
  · rw [extensionConeComponent_inl_assoc,← Category.assoc (inlX _ _ _ _),chainConeMap_inl,
      Category.assoc,extensionConeComponent_inl]
    have hh : j+1=i := hij
    calc
      _ = (eqToHom (congrArg Y.X hh) ≫ g.f i) ≫
          (biprod.inr : Y'.X i ⟶ X'.X i ⊞ Y'.X i) := by
        rw [Category.assoc, biprod.inr_map]
      _ = _ := (congrArg (fun m => m ≫ (biprod.inr : Y'.X i ⟶ X'.X i ⊞ Y'.X i))
        (complex_map_transport g hh)).trans (Category.assoc _ _ _)
  · rw [extensionConeComponent_inr_assoc,← Category.assoc (inrX _ _),chainConeMap_inr,
      Category.assoc,extensionConeComponent_inr,biprod.inl_map]

set_option backward.isDefEq.respectTransparency false in
def extensionMapHomotopyEquiv {X Y X' Y' : ChainComplex V ℤ}
    (t : ExtensionDatum X Y) (t' : ExtensionDatum X' Y')
    (f : HomotopyEquiv X X') (g : HomotopyEquiv Y Y')
    (h : ∀ i j, t.off i j ≫ f.hom.f j = g.hom.f i ≫ t'.off i j) :
    HomotopyEquiv (extensionChain t) (extensionChain t') := by
  let a := degreeShiftOneHomotopyEquiv g
  let e := chainConeMapHomotopyEquiv a f (extensionArrow_natural t t' f.hom g.hom h)
  let e' := (HomotopyEquiv.ofIso (extensionConeIso t).symm).trans
    (e.trans (HomotopyEquiv.ofIso (extensionConeIso t')))
  have hh : e'.hom = extensionMap t t' f.hom g.hom h := by
    change (extensionConeIso t).inv ≫
      chainConeMap (degreeShiftOneMap g.hom) f.hom (extensionArrow_natural t t' f.hom g.hom h) ≫
        (extensionConeIso t').hom = _
    rw [← extensionConeIso_natural t t' f.hom g.hom h,Iso.inv_hom_id_assoc]
  exact {
    hom := extensionMap t t' f.hom g.hom h
    inv := e'.inv
    homotopyHomInvId := by rw [← hh]; exact e'.homotopyHomInvId
    homotopyInvHomId := by rw [← hh]; exact e'.homotopyInvHomId }

end Novikov
