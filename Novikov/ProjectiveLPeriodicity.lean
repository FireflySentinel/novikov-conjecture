module

public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov.AdditiveAdjoint

variable {C : Type*} [Category C] [Preadditive C] (d : AdditiveAdjoint C)

def evenShiftChain (X : ProjectiveChain (C:=C)) (k : ℤ) : ProjectiveChain (C:=C) where
  X i := X.X (i-k)
  d i j := X.d (i-k) (j-k)
  shape i j hij := by
    apply X.shape
    change ¬ (j-k)+1=i-k
    change ¬ j+1=i at hij
    omega
  d_comp_d' i j l _ _ := X.d_comp_d _ _ _

theorem evenShiftChain_bounded {X : ProjectiveChain (C:=C)} (hx : boundedProjectiveChain X) (k : ℤ) :
    boundedProjectiveChain (evenShiftChain X k) := by
  obtain ⟨a,b,h⟩ := hx
  refine ⟨a+k,b+k,fun i hi=>h (i-k) ?_⟩
  omega

def evenShiftMap {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (k : ℤ) :
    evenShiftChain X k ⟶ evenShiftChain Y k where
  f i := f.f (i-k)
  comm' _i _j _ := f.comm _ _

@[simp] theorem evenShiftMap_id (X : ProjectiveChain (C:=C)) (k : ℤ) :
    evenShiftMap (𝟙 X) k = 𝟙 (evenShiftChain X k) := rfl

@[simp] theorem evenShiftMap_comp {X Y Z : ProjectiveChain (C:=C)} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℤ) :
    evenShiftMap (f≫g) k = evenShiftMap f k ≫ evenShiftMap g k := rfl

@[simp] theorem evenShiftMap_zero (X Y : ProjectiveChain (C:=C)) (k : ℤ) :
    evenShiftMap (0 : X ⟶ Y) k = 0 := rfl

@[simp] theorem evenShiftMap_add {X Y : ProjectiveChain (C:=C)} (f g : X ⟶ Y) (k : ℤ) :
    evenShiftMap (f+g) k = evenShiftMap f k + evenShiftMap g k := rfl

set_option backward.isDefEq.respectTransparency false in
def evenShiftHomotopy {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y}
    (h : Homotopy f g) (k : ℤ) : Homotopy (evenShiftMap f k) (evenShiftMap g k) where
  hom i j := h.hom (i-k) (j-k)
  zero i j hij := by
    apply h.zero
    change ¬ (i-k)+1=j-k
    change ¬ i+1=j at hij
    omega
  comm i := by
    have hl : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    have hr : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    rw [dNext_eq (C:=evenShiftChain X k) (D:=evenShiftChain Y k) _ hl,
      prevD_eq (C:=evenShiftChain X k) (D:=evenShiftChain Y k) _ hr]
    have hl' : (ComplexShape.down ℤ).Rel (i-k) (i-1-k) := by change (i-1-k)+1=i-k; omega
    have hr' : (ComplexShape.down ℤ).Rel (i+1-k) (i-k) := by change (i-k)+1=i+1-k; omega
    have hc := h.comm (i-k)
    rw [dNext_eq (C:=X) (D:=Y) _ hl',prevD_eq (C:=X) (D:=Y) _ hr'] at hc
    exact hc

theorem orientationSign_even (k : ℤ) (hk : Even k) : orientationSign k=1 := by
  simp only [orientationSign,ite_eq_left hk]

theorem orientationSign_sub_even (i k : ℤ) (hk : Even k) :
    orientationSign (i-k)=orientationSign i := by
  rw [sub_eq_add_neg, orientationSign_add, orientationSign_even _ (Even.neg hk), mul_one]

def shiftedPairing (X : ProjectiveChain (C:=C)) (r k : ℤ) :
    GradedPairing d X r →+ GradedPairing d (evenShiftChain X k) (r+2*k) where
  toFun p q := p ⟨(q.val.1-k,q.val.2-k),by have h:=q.property; dsimp at h ⊢; omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shiftedPairing_boundary (X : ProjectiveChain (C:=C)) (r k : ℤ) (hk : Even k)
    (p : GradedPairing d X r) (q : GradingIndex (r+2*k-1)) :
    pairingBoundary d (evenShiftChain X k) (r+2*k) (shiftedPairing d X r k p) q =
      pairingBoundary d X r p ⟨(q.val.1-k,q.val.2-k),by have h:=q.property; dsimp at h ⊢; omega⟩ := by
  obtain ⟨⟨i,j⟩,hij⟩ := q
  dsimp at hij
  change projectiveAdjoint d (X.d (i+1-k) (i-k)) ≫
    p ⟨(i+1-k,j-k),by dsimp; omega⟩ +
    orientationSign i • (p ⟨(i-k,j+1-k),by dsimp; omega⟩ ≫ X.d (j+1-k) (j-k)) =
      projectiveAdjoint d (X.d (i-k+1) (i-k)) ≫
        p ⟨(i-k+1,j-k),by dsimp; omega⟩ +
      orientationSign (i-k) • (p ⟨(i-k,j-k+1),by dsimp; omega⟩ ≫ X.d (j-k+1) (j-k))
  rw [orientationSign_sub_even _ _ hk]
  have hi : i+1-k=i-k+1 := by omega
  have hj : j+1-k=j-k+1 := by omega
  have hl : (⟨i+1-k,by omega⟩ : {l : ℤ // l+(j-k)=r})=⟨i-k+1,by omega⟩ :=
    Subtype.ext hi
  have hr : (⟨j+1-k,by omega⟩ : {l : ℤ // (i-k)+l=r})=⟨j-k+1,by omega⟩ :=
    Subtype.ext hj
  let left (l : {l : ℤ // l+(j-k)=r}) : projectiveDualObj d (X.X (i-k)) ⟶ X.X (j-k) :=
    projectiveAdjoint d (X.d l.val (i-k)) ≫ p ⟨(l.val,j-k),l.property⟩
  let right (l : {l : ℤ // (i-k)+l=r}) : projectiveDualObj d (X.X (i-k)) ⟶ X.X (j-k) :=
    p ⟨(i-k,l.val),l.property⟩ ≫ X.d l.val (j-k)
  exact congrArg₂ (fun a b=>a+orientationSign i • b) (congrArg left hl) (congrArg right hr)

theorem orientationSign_shift_product (i j k : ℤ) (hk : Even k) :
    orientationSign ((i-k)*(j-k))=orientationSign (i*j) := by
  obtain ⟨l,rfl⟩ := hk
  have he : Even ((i-(l+l))*(j-(l+l))-i*j) := by
    refine ⟨-i*l-j*l+2*l*l,?_⟩
    ring
  have h : (i-(l+l))*(j-(l+l))=i*j+((i-(l+l))*(j-(l+l))-i*j) := by ring
  rw [h,orientationSign_add,orientationSign_even _ he,mul_one]

theorem shiftedPairing_transpose (X : ProjectiveChain (C:=C)) (r k : ℤ) (hk : Even k)
    (p : GradedPairing d X r) :
    gradedTranspose d (evenShiftChain X k) (r+2*k) (shiftedPairing d X r k p) =
      shiftedPairing d X r k (gradedTranspose d X r p) := by
  funext q
  obtain ⟨⟨i,j⟩,hij⟩ := q
  dsimp at hij
  change orientationSign (i*j) • pairingTranspose d (p ⟨(j-k,i-k),by dsimp; omega⟩) =
    orientationSign ((i-k)*(j-k)) • pairingTranspose d (p ⟨(j-k,i-k),by dsimp; omega⟩)
  rw [orientationSign_shift_product _ _ _ hk]

theorem shiftedPairing_push {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (r k : ℤ)
    (p : GradedPairing d X r) :
    shiftedPairing d Y r k (pushPairing d f r p) =
      pushPairing d (evenShiftMap f k) (r+2*k) (shiftedPairing d X r k p) := rfl

def shiftedPairingTo (X : ProjectiveChain (C:=C)) (r r' k : ℤ) (h : r'=r+2*k) :
    GradedPairing d X r →+ GradedPairing d (evenShiftChain X k) r' where
  toFun p q := p ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shiftedPairingTo_boundary (X : ProjectiveChain (C:=C)) (r r' k : ℤ)
    (h : r'=r+2*k) (hk : Even k) (p : GradedPairing d X r) (q : GradingIndex (r'-1)) :
    pairingBoundary d (evenShiftChain X k) r' (shiftedPairingTo d X r r' k h p) q =
      pairingBoundary d X r p ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩ := by
  subst r'
  exact shiftedPairing_boundary d X r k hk p q

theorem shiftedPairingTo_transpose (X : ProjectiveChain (C:=C)) (r r' k : ℤ)
    (h : r'=r+2*k) (hk : Even k) (p : GradedPairing d X r) :
    gradedTranspose d (evenShiftChain X k) r' (shiftedPairingTo d X r r' k h p) =
      shiftedPairingTo d X r r' k h (gradedTranspose d X r p) := by
  subst r'
  exact shiftedPairing_transpose d X r k hk p

def evenShiftStructureTo {X : ProjectiveChain (C:=C)} {n n' : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Even k) (hn : n'=n+2*k) :
    SymmetricStructure d (evenShiftChain X k) n' where
  leading := shiftedPairingTo d X n n' k hn p.leading
  higher s := shiftedPairingTo d X (n+(s+1:ℕ)) (n'+(s+1:ℕ)) k (by omega) (p.higher s)
  leadingCycle := by
    funext q
    rw [shiftedPairingTo_boundary d X n n' k hn hk]
    exact congrFun p.leadingCycle _
  firstBoundary q := by
    have hb := shiftedPairingTo_boundary d X (n+1) (n'+1) k (by omega) hk
      (p.higher 0) ⟨q.val,by have hq:=q.property; omega⟩
    rw [shiftedPairingTo_transpose _ _ _ _ _ hn hk]
    exact hb.trans (p.firstBoundary ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩)
  higherBoundary s q := by
    have hb := shiftedPairingTo_boundary d X (n+(s+2:ℕ)) (n'+(s+2:ℕ)) k (by omega) hk
      (p.higher (s+1)) ⟨q.val,by have hq:=q.property; omega⟩
    rw [shiftedPairingTo_transpose _ _ _ _ _ _ hk]
    exact hb.trans (p.higherBoundary s ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩)

abbrev evenShiftStructure {X : ProjectiveChain (C:=C)} {n : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Even k) :
    SymmetricStructure d (evenShiftChain X k) (n+2*k) :=
  evenShiftStructureTo d p k hk rfl

theorem eqToHom_adjoint_d (X : ProjectiveChain (C:=C)) {i i' j j' : ℤ}
    (hi : i=i') (hj : j=j') :
    projectiveAdjoint d (X.d j i) ≫ eqToHom (congrArg (fun t=>projectiveDualObj d (X.X t)) hj) =
      eqToHom (congrArg (fun t=>projectiveDualObj d (X.X t)) hi) ≫ projectiveAdjoint d (X.d j' i') := by
  subst i'
  subst j'
  simp

theorem evenShiftDualEq (X : ProjectiveChain (C:=C)) (n k : ℤ) (hk : Even k) :
    projectiveDualChain d (n+2*k) (evenShiftChain X k) =
      evenShiftChain (projectiveDualChain d n X) k := by
  have hi (i : ℤ) : (n+2*k-i)-k=n-(i-k) := by omega
  have hX : (projectiveDualChain d (n+2*k) (evenShiftChain X k)).X =
      (evenShiftChain (projectiveDualChain d n X) k).X := by
    funext i
    exact congrArg (fun t=>projectiveDualObj d (X.X t)) (hi i)
  apply HomologicalComplex.ext hX
  intro i j _
  have hsign : orientationSign (n+2*k-i+1)=orientationSign (n-(i-k)+1) := by
    rw [show n+2*k-i+1=(n-(i-k)+1)+k by omega,orientationSign_add,orientationSign_even _ hk,mul_one]
  change (orientationSign (n+2*k-i+1) • projectiveAdjoint d (X.d ((n+2*k-j)-k) ((n+2*k-i)-k))) ≫
    eqToHom (congrArg (fun t=>projectiveDualObj d (X.X t)) (hi j)) =
      eqToHom (congrArg (fun t=>projectiveDualObj d (X.X t)) (hi i)) ≫
      (orientationSign (n-(i-k)+1) • projectiveAdjoint d (X.d (n-(j-k)) (n-(i-k))))
  rw [hsign,zsmul_comp,comp_zsmul]
  exact congrArg (orientationSign (n-(i-k)+1) • ·) (eqToHom_adjoint_d d X (hi i) (hi j))

theorem pairing_eqToHom {X : ProjectiveChain (C:=C)} {n : ℤ} (p : GradedPairing d X n)
    {a a' b : ℤ} (h : a=a') (ha : a+b=n) :
    p ⟨(a,b),ha⟩ =
      eqToHom (congrArg (fun t=>projectiveDualObj d (X.X t)) h) ≫
        p ⟨(a',b),by omega⟩ := by
  subst a'
  simp

theorem evenShiftStructure_chainMap {X : ProjectiveChain (C:=C)} {n : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Even k) :
    (evenShiftStructure d p k hk).chainMap d =
      eqToHom (evenShiftDualEq d X n k hk) ≫ evenShiftMap (p.chainMap d) k := by
  apply HomologicalComplex.Hom.ext
  funext i
  have he : (n+2*k-i)-k=n-(i-k) := by omega
  change p.leading ⟨((n+2*k-i)-k,i-k),by dsimp; omega⟩ =
    (eqToHom (evenShiftDualEq d X n k hk)).f i ≫ p.leading ⟨(n-(i-k),i-k),by dsimp; omega⟩
  rw [HomologicalComplex.eqToHom_f]
  exact pairing_eqToHom d p.leading he (by omega)

theorem evenShiftDualEqTo (X : ProjectiveChain (C:=C)) (n n' k : ℤ)
    (hk : Even k) (hn : n'=n+2*k) :
    projectiveDualChain d n' (evenShiftChain X k) =
      evenShiftChain (projectiveDualChain d n X) k := by
  subst n'
  exact evenShiftDualEq d X n k hk

theorem evenShiftStructureTo_chainMap {X : ProjectiveChain (C:=C)} {n n' : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Even k) (hn : n'=n+2*k) :
    (evenShiftStructureTo d p k hk hn).chainMap d =
      eqToHom (evenShiftDualEqTo d X n n' k hk hn) ≫ evenShiftMap (p.chainMap d) k := by
  subst n'
  exact evenShiftStructure_chainMap d p k hk

set_option backward.isDefEq.respectTransparency false in
def evenShiftPoincareTo {n n' : ℤ} (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Even k) (hn : n'=n+2*k) :
    SymmetricPoincareComplex d n' where
  chain := evenShiftChain p.chain k
  bounded := evenShiftChain_bounded p.bounded k
  structureData := evenShiftStructureTo d p.structureData k hk hn
  homotopyInverse := evenShiftMap p.homotopyInverse k ≫ eqToHom (evenShiftDualEqTo d p.chain n n' k hk hn).symm
  formInv := by
    let e := evenShiftDualEqTo d p.chain n n' k hk hn
    have h := ((evenShiftHomotopy p.formInv k).compLeft (eqToHom e)).compRight (eqToHom e.symm)
    simpa only [evenShiftStructureTo_chainMap,evenShiftMap_comp,evenShiftMap_id,Category.assoc,
      Category.comp_id,Category.id_comp,eqToHom_trans,eqToHom_refl] using h
  invForm := by
    have h := evenShiftHomotopy p.invForm k
    simpa only [evenShiftStructureTo_chainMap,evenShiftMap_comp,evenShiftMap_id,Category.assoc,
      eqToHom_trans_assoc,eqToHom_refl,Category.id_comp] using h

abbrev evenShiftPoincare {n : ℤ} (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Even k) :
    SymmetricPoincareComplex d (n+2*k) :=
  evenShiftPoincareTo d p k hk rfl

def evenShiftRelative {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) (k : ℤ) (hk : Even k) :
    RelativeSymmetricStructure d (evenShiftMap f k) (n+2*k) where
  boundaryStructure := evenShiftStructureTo d p.boundaryStructure k hk (by omega)
  leading := shiftedPairingTo d Y n (n+2*k) k rfl p.leading
  higher s := shiftedPairingTo d Y (n+(s+1:ℕ)) (n+2*k+(s+1:ℕ)) k (by omega) (p.higher s)
  leadingBoundary := by
    funext q
    rw [shiftedPairingTo_boundary d Y n (n+2*k) k rfl hk]
    exact congrFun p.leadingBoundary _
  firstBoundary q := by
    have hb := shiftedPairingTo_boundary d Y (n+1) (n+2*k+1) k (by omega) hk
      (p.higher 0) ⟨q.val,by have hq:=q.property; omega⟩
    rw [shiftedPairingTo_transpose _ _ _ _ _ rfl hk]
    exact hb.trans (p.firstBoundary ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩)
  higherBoundary s q := by
    have hb := shiftedPairingTo_boundary d Y (n+(s+2:ℕ)) (n+2*k+(s+2:ℕ)) k (by omega) hk
      (p.higher (s+1)) ⟨q.val,by have hq:=q.property; omega⟩
    rw [shiftedPairingTo_transpose _ _ _ _ _ _ hk]
    exact hb.trans (p.higherBoundary s ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩)

section Cone

open HomologicalComplex homotopyCofiber

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [HasFiniteBiproducts C]
  {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (k : ℤ)

theorem downHasPrev (i : ℤ) : ∃ j, (ComplexShape.down ℤ).Rel j i := ⟨i+1,rfl⟩

def evenShiftCofiberHomotopy :
    Homotopy (evenShiftMap f k ≫ evenShiftMap (inr f) k) 0 := by
  simpa only [evenShiftMap_comp,evenShiftMap_zero] using
    evenShiftHomotopy (inrCompHomotopy f downHasPrev) k

def evenShiftCofiberHom :
    homotopyCofiber (evenShiftMap f k) ⟶ evenShiftChain (homotopyCofiber f) k :=
  desc _ (evenShiftMap (inr f) k) (evenShiftCofiberHomotopy f k)

theorem evenShiftCofiberHom_inr (i : ℤ) :
    inrX (evenShiftMap f k) i ≫ (evenShiftCofiberHom f k).f i = inrX f (i-k) :=
  inrX_desc_f _ _ _ i

theorem evenShiftCofiberHom_inl (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i)
    (hij' : (ComplexShape.down ℤ).Rel (j-k) (i-k)) :
    inlX (evenShiftMap f k) i j hij ≫ (evenShiftCofiberHom f k).f j = inlX f (i-k) (j-k) hij' := by
  rw [evenShiftCofiberHom,inlX_desc_f]
  change (inrCompHomotopy f downHasPrev).hom (i-k) (j-k)=_
  exact inrCompHomotopy_hom f downHasPrev _ _ hij'

set_option backward.isDefEq.respectTransparency false in
def evenShiftCofiberComponentIso (i : ℤ) :
    (homotopyCofiber (evenShiftMap f k)).X i ≅ (evenShiftChain (homotopyCofiber f) k).X i := by
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change j+1=i; dsimp [j]; omega
  have hij' : (ComplexShape.down ℤ).Rel (i-k) (j-k) := by change (j-k)+1=i-k; dsimp [j]; omega
  let inv : (homotopyCofiber f).X (i-k) ⟶ (homotopyCofiber (evenShiftMap f k)).X i :=
    fstX f (i-k) (j-k) hij' ≫ inlX (evenShiftMap f k) j i hij +
      sndX f (i-k) ≫ inrX (evenShiftMap f k) i
  refine ⟨(evenShiftCofiberHom f k).f i,inv,?_,?_⟩
  · apply ext_from_X (evenShiftMap f k) j i hij
    · rw [← Category.assoc,evenShiftCofiberHom_inl f k j i hij hij']
      simp only [inv,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
      exact (Category.comp_id _).symm
    · rw [← Category.assoc,evenShiftCofiberHom_inr]
      simp only [inv,comp_add,inrX_fstX_assoc,inrX_sndX_assoc,zero_comp,zero_add]
      exact (Category.comp_id _).symm
  · apply ext_from_X f (j-k) (i-k) hij'
    · rw [← Category.assoc]
      have he : inlX f (j-k) (i-k) hij' ≫ inv = inlX (evenShiftMap f k) j i hij := by
        simp only [inv,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
      rw [he,evenShiftCofiberHom_inl f k j i hij hij']
      exact (Category.comp_id _).symm
    · rw [← Category.assoc]
      have he : inrX f (i-k) ≫ inv = inrX (evenShiftMap f k) i := by
        simp only [inv,comp_add,inrX_fstX_assoc,inrX_sndX_assoc,zero_comp,zero_add]
      rw [he,evenShiftCofiberHom_inr]
      exact (Category.comp_id _).symm

def evenShiftCofiberIso : homotopyCofiber (evenShiftMap f k) ≅ evenShiftChain (homotopyCofiber f) k := by
  let _ (i : ℤ) : IsIso ((evenShiftCofiberHom f k).f i) := (evenShiftCofiberComponentIso f k i).isIso_hom
  let _ : IsIso (evenShiftCofiberHom f k) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (evenShiftCofiberHom f k)

@[simp] theorem evenShiftCofiberIso_hom :
    (evenShiftCofiberIso f k).hom=evenShiftCofiberHom f k := rfl

theorem relativeBoundary_shift_entry {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y)
    {r : ℤ} (p : GradedPairing d X r) {a a' b b' j : ℤ}
    (ha : a=a') (hb : b=b') (hab : a+b=r)
    (hj : (ComplexShape.down ℤ).Rel j b) (hj' : (ComplexShape.down ℤ).Rel j b') :
    (projectiveAdjoint d (f.f a) ≫ p ⟨(a,b),hab⟩) ≫ inlX f b j hj =
      eqToHom (congrArg (fun t=>projectiveDualObj d (Y.X t)) ha) ≫
        ((projectiveAdjoint d (f.f a') ≫ p ⟨(a',b'),by omega⟩) ≫ inlX f b' j hj') := by
  subst a'
  subst b'
  simp only [eqToHom_refl,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem evenShiftRelative_component {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y}
    {n : ℤ} (p : RelativeSymmetricStructure d f n) (k : ℤ) (hk : Even k) (i : ℤ) :
    (evenShiftRelative d p k hk).relativeComponent d i ≫ (evenShiftCofiberIso f k).hom.f i =
      (eqToHom (evenShiftDualEq d Y n k hk)).f i ≫ p.relativeComponent d (i-k) := by
  have ha : (n+2*k-i)-k=n-(i-k) := by omega
  have hb : (i-1)-k=i-k-1 := by omega
  have hsign : orientationSign (n+2*k-i+1)=orientationSign (n-(i-k)+1) := by
    rw [show n+2*k-i+1=(n-(i-k)+1)+k by omega,orientationSign_add,orientationSign_even _ hk,mul_one]
  have hj : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  have hj' : (ComplexShape.down ℤ).Rel (i-k) (i-1-k) := by change i-1-k+1=i-k; omega
  have hj'' : (ComplexShape.down ℤ).Rel (i-k) (i-k-1) := by change i-k-1+1=i-k; omega
  rw [evenShiftCofiberIso_hom,HomologicalComplex.eqToHom_f]
  change ((orientationSign (n+2*k-i+1) • (projectiveAdjoint d (f.f ((n+2*k-i)-k)) ≫
    p.boundaryStructure.leading ⟨((n+2*k-i)-k,i-1-k),by dsimp; omega⟩)) ≫
      inlX (evenShiftMap f k) (i-1) i hj +
    p.leading ⟨((n+2*k-i)-k,i-k),by dsimp; omega⟩ ≫ inrX (evenShiftMap f k) i) ≫
    (evenShiftCofiberHom f k).f i =
    eqToHom (congrArg (fun t=>projectiveDualObj d (Y.X t)) ha) ≫
      ((orientationSign (n-(i-k)+1) • (projectiveAdjoint d (f.f (n-(i-k))) ≫
        p.boundaryStructure.leading ⟨(n-(i-k),i-k-1),by dsimp; omega⟩)) ≫ inlX f (i-k-1) (i-k) hj'' +
        p.leading ⟨(n-(i-k),i-k),by dsimp; omega⟩ ≫ inrX f (i-k))
  rw [add_comp,Category.assoc,evenShiftCofiberHom_inl f k (i-1) i hj hj',
    Category.assoc,evenShiftCofiberHom_inr,comp_add,hsign]
  simp only [zsmul_comp,comp_zsmul]
  congr 1
  · exact congrArg (orientationSign (n-(i-k)+1) • ·)
      (relativeBoundary_shift_entry d f p.boundaryStructure.leading ha hb (by omega) hj' hj'')
  · rw [pairing_eqToHom d p.leading ha (by omega),Category.assoc]

set_option backward.isDefEq.respectTransparency false in
def evenShiftPair {n : ℤ} (p : SymmetricPoincarePair d n) (k : ℤ) (hk : Even k) :
    SymmetricPoincarePair d (n+2*k) where
  boundaryChain := evenShiftChain p.boundaryChain k
  chain := evenShiftChain p.chain k
  boundaryBounded := evenShiftChain_bounded p.boundaryBounded k
  bounded := evenShiftChain_bounded p.bounded k
  inclusion := evenShiftMap p.inclusion k
  relativeStructure := evenShiftRelative d p.relativeStructure k hk
  boundaryInverse := evenShiftMap p.boundaryInverse k ≫
    eqToHom (evenShiftDualEqTo d p.boundaryChain (n-1) (n+2*k-1) k hk (by omega)).symm
  boundaryFormInv := by
    let e := evenShiftDualEqTo d p.boundaryChain (n-1) (n+2*k-1) k hk (by omega)
    have h := ((evenShiftHomotopy p.boundaryFormInv k).compLeft (eqToHom e)).compRight (eqToHom e.symm)
    simpa only [evenShiftRelative,evenShiftStructureTo_chainMap,evenShiftMap_comp,evenShiftMap_id,
      Category.assoc,Category.comp_id,Category.id_comp,eqToHom_trans,eqToHom_refl] using h
  boundaryInvForm := by
    have h := evenShiftHomotopy p.boundaryInvForm k
    simpa only [evenShiftRelative,evenShiftStructureTo_chainMap,evenShiftMap_comp,evenShiftMap_id,
      Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp] using h
  relativeForm :=
    eqToHom (evenShiftDualEq d p.chain n k hk) ≫ evenShiftMap p.relativeForm k ≫
      (evenShiftCofiberIso p.inclusion k).inv
  relativeFormula i := by
    have he := congrArg (fun f : homotopyCofiber (evenShiftMap p.inclusion k) ⟶
      homotopyCofiber (evenShiftMap p.inclusion k)=>f.f i) (evenShiftCofiberIso p.inclusion k).hom_inv_id
    have h := congrArg (fun a=>a ≫ (evenShiftCofiberIso p.inclusion k).inv.f i)
      (evenShiftRelative_component d p.relativeStructure k hk i)
    change (evenShiftCofiberIso p.inclusion k).hom.f i ≫
      (evenShiftCofiberIso p.inclusion k).inv.f i=𝟙 _ at he
    rw [Category.assoc,he,Category.comp_id] at h
    change (eqToHom (evenShiftDualEq d p.chain n k hk)).f i ≫
      p.relativeForm.f (i-k) ≫ (evenShiftCofiberIso p.inclusion k).inv.f i=_
    rw [p.relativeFormula]
    simpa only [Category.assoc] using h.symm
  relativeInverse := (evenShiftCofiberIso p.inclusion k).hom ≫ evenShiftMap p.relativeInverse k ≫
    eqToHom (evenShiftDualEq d p.chain n k hk).symm
  relativeFormInv := by
    let e := evenShiftDualEq d p.chain n k hk
    have h := ((evenShiftHomotopy p.relativeFormInv k).compLeft (eqToHom e)).compRight (eqToHom e.symm)
    simpa only [evenShiftMap_comp,evenShiftMap_id,Category.assoc,Iso.inv_hom_id_assoc,
      eqToHom_trans,eqToHom_refl,Category.comp_id,Category.id_comp] using h
  relativeInvForm := by
    let e := evenShiftCofiberIso p.inclusion k
    have h := ((evenShiftHomotopy p.relativeInvForm k).compLeft e.hom).compRight e.inv
    simpa only [evenShiftMap_comp,evenShiftMap_id,Category.assoc,eqToHom_trans_assoc,
      eqToHom_refl,Category.id_comp,Iso.hom_inv_id,Category.comp_id] using h

theorem evenShiftPair_boundary {n : ℤ} (p : SymmetricPoincarePair d n) (k : ℤ) (hk : Even k) :
    (evenShiftPair d p k hk).boundary d =
      evenShiftPoincareTo d (p.boundary d) k hk (by omega) := rfl

end Cone

def evenShiftHomotopyEquiv {X Y : ProjectiveChain (C:=C)} (e : HomotopyEquiv X Y) (k : ℤ) :
    HomotopyEquiv (evenShiftChain X k) (evenShiftChain Y k) where
  hom := evenShiftMap e.hom k
  inv := evenShiftMap e.inv k
  homotopyHomInvId := by
    simpa only [evenShiftMap_comp,evenShiftMap_id] using evenShiftHomotopy e.homotopyHomInvId k
  homotopyInvHomId := by
    simpa only [evenShiftMap_comp,evenShiftMap_id] using evenShiftHomotopy e.homotopyInvHomId k

theorem evenShiftStructure_push {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) {n : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Even k) :
    evenShiftStructure d (pushSymmetricStructure d f p) k hk =
      pushSymmetricStructure d (evenShiftMap f k) (evenShiftStructure d p k hk) := rfl

theorem evenShiftStructure_add {X : ProjectiveChain (C:=C)} {n : ℤ}
    (p q : SymmetricStructure d X n) (k : ℤ) (hk : Even k) :
    evenShiftStructure d (addSymmetricStructures d p q) k hk =
      addSymmetricStructures d (evenShiftStructure d p k hk) (evenShiftStructure d q k hk) := rfl

theorem evenShiftStructure_homotopic {X : ProjectiveChain (C:=C)} {n : ℤ}
    {p q : SymmetricStructure d X n} (h : structureHomotopic d p q) (k : ℤ) (hk : Even k) :
    structureHomotopic d (evenShiftStructure d p k hk) (evenShiftStructure d q k hk) := by
  obtain ⟨η,ξ,h₀,h₁,hs⟩ := h
  refine ⟨shiftedPairingTo d X (n+1) (n+2*k+1) k (by omega) η,
    fun s=>shiftedPairingTo d X (n+(s+2:ℕ)) (n+2*k+(s+2:ℕ)) k (by omega) (ξ s),?_,?_,?_⟩
  · intro t
    have hb := shiftedPairingTo_boundary d X (n+1) (n+2*k+1) k (by omega) hk η
      ⟨t.val,by have ht:=t.property; omega⟩
    exact hb.trans (h₀ ⟨(t.val.1-k,t.val.2-k),by have ht:=t.property; dsimp at ht ⊢; omega⟩)
  · intro t
    have hb := shiftedPairingTo_boundary d X (n+2) (n+2*k+2) k (by omega) hk (ξ 0)
      ⟨t.val,by have ht:=t.property; omega⟩
    rw [shiftedPairingTo_transpose _ _ _ _ _ _ hk]
    exact hb.trans (h₁ ⟨(t.val.1-k,t.val.2-k),by have ht:=t.property; dsimp at ht ⊢; omega⟩)
  · intro s t
    have hb := shiftedPairingTo_boundary d X (n+(s+3:ℕ)) (n+2*k+(s+3:ℕ)) k (by omega) hk (ξ (s+1))
      ⟨t.val,by have ht:=t.property; omega⟩
    rw [shiftedPairingTo_transpose _ _ _ _ _ _ hk]
    exact hb.trans (hs s ⟨(t.val.1-k,t.val.2-k),by have ht:=t.property; dsimp at ht ⊢; omega⟩)

theorem evenShiftPoincare_equivalent {n : ℤ} {p q : SymmetricPoincareComplex d n}
    (h : p.equivalent d q) (k : ℤ) (hk : Even k) :
    (evenShiftPoincare d p k hk).equivalent d (evenShiftPoincare d q k hk) := by
  obtain ⟨e,he⟩ := h
  refine ⟨evenShiftHomotopyEquiv e k,?_⟩
  exact (evenShiftStructure_push d e.hom p.structureData k hk) ▸ evenShiftStructure_homotopic d he k hk

set_option backward.isDefEq.respectTransparency false in
theorem evenShiftPoincare_sum {n : ℤ} {p q r : SymmetricPoincareComplex d n}
    (h : p.orthogonalSum d q r) (k : ℤ) (hk : Even k) :
    (evenShiftPoincare d p k hk).orthogonalSum d (evenShiftPoincare d q k hk) (evenShiftPoincare d r k hk) := by
  obtain ⟨i,j,π,ρ,hi,hj,hij,hji,hs,he⟩ := h
  refine ⟨evenShiftMap i k,evenShiftMap j k,evenShiftMap π k,evenShiftMap ρ k,?_,?_,?_,?_,?_,?_⟩
  · rw [← evenShiftMap_comp,hi,evenShiftMap_id]
    rfl
  · rw [← evenShiftMap_comp,hj,evenShiftMap_id]
    rfl
  · rw [← evenShiftMap_comp,hij,evenShiftMap_zero]
  · rw [← evenShiftMap_comp,hji,evenShiftMap_zero]
  · rw [← evenShiftMap_comp,← evenShiftMap_comp,← evenShiftMap_add,hs,evenShiftMap_id]
    rfl
  · have hh := evenShiftStructure_homotopic d he k hk
    rw [evenShiftStructure_add,evenShiftStructure_push,evenShiftStructure_push] at hh
    exact hh

theorem cast_evenShiftPoincareTo {n m m' : ℤ} (p : SymmetricPoincareComplex d n)
    (k : ℤ) (hk : Even k) (hm : m=n+2*k) (h : m=m') :
    cast (congrArg (SymmetricPoincareComplex d) h) (evenShiftPoincareTo d p k hk hm) =
      evenShiftPoincareTo d p k hk (h.symm.trans hm) := by
  subst m'
  rfl

theorem evenShiftPoincareTo_cast {n n' m : ℤ} (p : SymmetricPoincareComplex d n)
    (k : ℤ) (hk : Even k) (hm : m=n+2*k) (h : n=n') :
    evenShiftPoincareTo d (cast (congrArg (SymmetricPoincareComplex d) h) p) k hk
      (hm.trans (congrArg (fun n=>n+2*k) h)) = evenShiftPoincareTo d p k hk hm := by
  subst n'
  rfl

theorem cast_symmetricPair_boundary [HasFiniteBiproducts C] {n n' : ℤ}
    (p : SymmetricPoincarePair d n) (h : n=n') :
    (cast (congrArg (SymmetricPoincarePair d) h) p).boundary d =
      cast (congrArg (SymmetricPoincareComplex d) (congrArg (fun n=>n-1) h)) (p.boundary d) := by
  subst n'
  rfl

theorem evenShiftPoincare_nullCobordant [HasFiniteBiproducts C] {n : ℤ}
    (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Even k)
    (h : nullCobordant d (cast (congrArg (SymmetricPoincareComplex d) (by omega : n=n+1-1)) p)) :
    nullCobordant d (cast (congrArg (SymmetricPoincareComplex d)
      (by omega : n+2*k=n+2*k+1-1)) (evenShiftPoincare d p k hk)) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨cast (congrArg (SymmetricPoincarePair d) (by omega : n+1+2*k=n+2*k+1))
    (evenShiftPair d q k hk),?_⟩
  rw [cast_symmetricPair_boundary,evenShiftPair_boundary,hq]
  rw [evenShiftPoincareTo_cast,cast_evenShiftPoincareTo]
  exact (cast_evenShiftPoincareTo d p k hk rfl (by omega : n+2*k=n+2*k+1-1)).symm
  all_goals omega

def evenShiftLMap [HasFiniteBiproducts C] (n k : ℤ) (hk : Even k) :
    ProjectiveSymmetricL d n →+ ProjectiveSymmetricL d (n+2*k) :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun p=>
    symmetricLClass d (evenShiftPoincare d p k hk)) (by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      cases hx with
      | equivalence p q e =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _=0
        simp only [map_sub,FreeAbelianGroup.lift_apply_of]
        rw [symmetricLClass_equivalent d _ _ (evenShiftPoincare_equivalent d e k hk),sub_self]
      | sum p q r h =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _=0
        simp only [map_sub,FreeAbelianGroup.lift_apply_of]
        rw [symmetricLClass_sum d _ _ _ (evenShiftPoincare_sum d h k hk)]
        abel
      | boundary p hp =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _=0
        simp only [FreeAbelianGroup.lift_apply_of]
        unfold symmetricLClass
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        exact AddSubgroup.subset_closure (.boundary _ (evenShiftPoincare_nullCobordant d p k hk hp)))

@[simp] theorem evenShiftLMap_class [HasFiniteBiproducts C] {n : ℤ} (k : ℤ) (hk : Even k)
    (p : SymmetricPoincareComplex d n) :
    evenShiftLMap d n k hk (symmetricLClass d p) = symmetricLClass d (evenShiftPoincare d p k hk) := by
  exact FreeAbelianGroup.lift_apply_of _ _

theorem eqToHom_index_d {X : ProjectiveChain (C:=C)} {a b a' b' : ℤ}
    (ha : a=a') (hb : b=b') :
    X.d a b ≫ eqToHom (congrArg X.X hb) =
      eqToHom (congrArg X.X ha) ≫ X.d a' b' := by
  subst a'
  subst b'
  simp

theorem evenShiftChainCancelEq (X : ProjectiveChain (C:=C)) (k : ℤ) :
    evenShiftChain (evenShiftChain X k) (-k)=X := by
  have ha (i : ℤ) : i-(-k)-k=i := by omega
  have hX : (evenShiftChain (evenShiftChain X k) (-k)).X=X.X :=
    funext fun i=>congrArg X.X (ha i)
  apply HomologicalComplex.ext hX
  intro i j _
  exact eqToHom_index_d (ha i) (ha j)

theorem pairing_transport_indices {X : ProjectiveChain (C:=C)} {n : ℤ}
    (p : GradedPairing d X n) {a a' b b' : ℤ} (ha : a=a') (hb : b=b') (h : a+b=n) :
    projectiveAdjoint d (eqToHom (congrArg X.X ha)) ≫ p ⟨(a,b),h⟩ ≫
      eqToHom (congrArg X.X hb) = p ⟨(a',b'),by omega⟩ := by
  subst a'
  subst b'
  simp only [eqToHom_refl,projectiveAdjoint_id,Category.id_comp,Category.comp_id]

theorem symmetricStructure_ext' {X : ProjectiveChain (C:=C)} {n : ℤ}
    {p q : SymmetricStructure d X n} (h₁ : p.leading=q.leading) (h₂ : p.higher=q.higher) : p=q := by
  cases p
  cases q
  dsimp at h₁ h₂
  subst h₁
  subst h₂
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem evenShiftStructure_cancel {X : ProjectiveChain (C:=C)} {n : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Even k) :
    pushSymmetricStructure d (eqToHom (evenShiftChainCancelEq X k))
      (evenShiftStructureTo d (evenShiftStructure d p k hk) (-k) (Even.neg hk) (by omega))=p := by
  apply symmetricStructure_ext'
  · funext t
    change projectiveAdjoint d ((eqToHom (evenShiftChainCancelEq X k)).f t.val.1) ≫
      p.leading ⟨(t.val.1-(-k)-k,t.val.2-(-k)-k),by have ht:=t.property; dsimp at ht ⊢; omega⟩ ≫
      (eqToHom (evenShiftChainCancelEq X k)).f t.val.2 = p.leading t
    rw [HomologicalComplex.eqToHom_f,HomologicalComplex.eqToHom_f]
    exact pairing_transport_indices d p.leading (by omega) (by omega)
      (by have ht:=t.property; omega)
  · funext s t
    change projectiveAdjoint d ((eqToHom (evenShiftChainCancelEq X k)).f t.val.1) ≫
      p.higher s ⟨(t.val.1-(-k)-k,t.val.2-(-k)-k),by have ht:=t.property; dsimp at ht ⊢; omega⟩ ≫
      (eqToHom (evenShiftChainCancelEq X k)).f t.val.2 = p.higher s t
    rw [HomologicalComplex.eqToHom_f,HomologicalComplex.eqToHom_f]
    exact pairing_transport_indices d (p.higher s) (by omega) (by omega)
      (by have ht:=t.property; omega)

set_option backward.isDefEq.respectTransparency false in
theorem evenShiftPoincare_cancel {n : ℤ} (p : SymmetricPoincareComplex d n)
    (k : ℤ) (hk : Even k) :
    (evenShiftPoincareTo d (evenShiftPoincare d p k hk) (-k) (Even.neg hk) (by omega)).equivalent d p := by
  refine ⟨HomotopyEquiv.ofIso (eqToIso (evenShiftChainCancelEq p.chain k)),?_⟩
  rw [show (HomotopyEquiv.ofIso (eqToIso (evenShiftChainCancelEq p.chain k))).hom =
    eqToHom (evenShiftChainCancelEq p.chain k) from rfl]
  change structureHomotopic d (pushSymmetricStructure d (eqToHom (evenShiftChainCancelEq p.chain k))
    (evenShiftStructureTo d (evenShiftStructure d p.structureData k hk) (-k) (Even.neg hk) (by omega))) p.structureData
  rw [evenShiftStructure_cancel]
  exact structureHomotopic_refl d _

def evenShiftLMapTo [HasFiniteBiproducts C] (n m k : ℤ) (hk : Even k) (hm : m=n+2*k) :
    ProjectiveSymmetricL d n →+ ProjectiveSymmetricL d m := by
  subst m
  exact evenShiftLMap d n k hk

@[simp] theorem evenShiftLMapTo_class [HasFiniteBiproducts C] {n m : ℤ}
    (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Even k) (hm : m=n+2*k) :
    evenShiftLMapTo d n m k hk hm (symmetricLClass d p) =
      symmetricLClass d (evenShiftPoincareTo d p k hk hm) := by
  subst m
  exact evenShiftLMap_class d k hk p

theorem evenShiftLMapTo_inverse [HasFiniteBiproducts C] (n m k : ℤ) (hk : Even k) (hm : m=n+2*k) :
    (evenShiftLMapTo d m n (-k) (Even.neg hk) (by omega)).comp (evenShiftLMapTo d n m k hk hm) =
      AddMonoidHom.id (ProjectiveSymmetricL d n) := by
  subst m
  apply symmetricLClass_hom_ext d
  intro p
  rw [AddMonoidHom.comp_apply,evenShiftLMapTo_class,evenShiftLMapTo_class,AddMonoidHom.id_apply]
  exact symmetricLClass_equivalent d _ _ (evenShiftPoincare_cancel d p k hk)

def projectiveLPeriodicityFour [HasFiniteBiproducts C] (n : ℤ) :
    ProjectiveSymmetricL d n ≃+ ProjectiveSymmetricL d (n+4) where
  __ := evenShiftLMapTo d n (n+4) 2 (by decide) (by omega)
  invFun := evenShiftLMapTo d (n+4) n (-2) (by decide) (by omega)
  left_inv x := DFunLike.congr_fun (evenShiftLMapTo_inverse d n (n+4) 2 (by decide) (by omega)) x
  right_inv x := by
    have h := DFunLike.congr_fun (evenShiftLMapTo_inverse d (n+4) n (-2) (by decide) (by omega)) x
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.id_apply,neg_neg] at h
    exact h

end Novikov.AdditiveAdjoint
