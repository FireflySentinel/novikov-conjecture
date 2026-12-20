module

public import Novikov.SurgeryLefschetz
public import Novikov.SurgeryDualDegree
public import Novikov.SurgeryDualHomotopy
public import Novikov.SurgeryConeHomotopyMap
public import Novikov.SurgeryRelative

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def oddConeDualRetract {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i : ℤ) :
    (projectiveDualChain d 2 (HomologicalComplex.homotopyCofiber f)).X i ⟶ (projectiveDualChain d 1 X).X i :=
  projectiveAdjoint d (inlX f ((2-i)-1) (2-i) (by change (2-i)-1+1=2-i; omega)) ≫
    (dualDegreeOfShiftComponent d 1 X i).hom

set_option backward.isDefEq.respectTransparency false in
def oddRelativeLefschetzTranspose {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 2) :
    projectiveDualChain d 2 (HomologicalComplex.homotopyCofiber f) ⟶ Y :=
  projectiveDualChainMap d 2 (relativeStructureChainMap d s) ≫ (projectiveDoubleDualTwoIso d Y).hom

set_option backward.isDefEq.respectTransparency false in
def oddRelativeLefschetzHomotopyComponent {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 2) (i j : ℤ) :
    (projectiveDualChain d 2 (HomologicalComplex.homotopyCofiber f)).X i ⟶
      (HomologicalComplex.homotopyCofiber f).X j :=
  if h : (ComplexShape.down ℤ).Rel j i then
    oddConeDualRetract d f i ≫ s.boundaryStructure.leading ⟨(1-i,i),by dsimp; omega⟩ ≫ inlX f i j h
  else 0

set_option backward.isDefEq.respectTransparency false in
theorem oddRelativeLefschetzHomotopyComponent_rel {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 2) (i j : ℤ) (h : (ComplexShape.down ℤ).Rel j i) :
    oddRelativeLefschetzHomotopyComponent d s i j =
      oddConeDualRetract d f i ≫ s.boundaryStructure.leading ⟨(1-i,i),by dsimp; omega⟩ ≫ inlX f i j h :=
  dite_eq_left h

omit [HasFiniteBiproducts C] in
theorem strictDegreeTwo_pairingTranspose_at {X : ProjectiveChain (C := C)} (p : GradedPairing d X 2)
    (hp : gradedTranspose d X 2 p = p) (i j : ℤ) (hij : i+j=2) :
    pairingTranspose d (p ⟨(j,i),by dsimp; omega⟩) =
      orientationSign j • p ⟨(i,j),hij⟩ := by
  have h := congrFun hp ⟨(i,j),hij⟩
  change orientationSign (i*j) • pairingTranspose d (p ⟨(j,i),by dsimp; omega⟩) = _ at h
  have he : orientationSign (2*j) = 1 := ite_eq_left ⟨j,by omega⟩
  have hs : orientationSign (i*j) = orientationSign j := by
    rw [show i*j=2*j+j*(0-j) by rw [show i=2-j by omega]; ring,
      orientationSign_add, he, orientationSign_square_degree, one_mul]
  rw [hs] at h
  have h' := congrArg (orientationSign j • ·) h
  rwa [smul_smul, orientationSign_sq, one_smul] at h'

set_option backward.isDefEq.respectTransparency false in
theorem oddRelativeLefschetzTranspose_component {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 2)
    (hs : gradedTranspose d X 1 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d Y 2 s.leading=s.leading) (i : ℤ) :
    (oddRelativeLefschetzTranspose d s).f i =
      -(oddConeDualRetract d f i ≫ (s.boundaryStructure.chainMap d).f i ≫ f.f i) +
      (show (projectiveDualChain d 2 (HomologicalComplex.homotopyCofiber f)).X i ⟶ Y.X i from
        projectiveAdjoint d (inrX f (2-i)) ≫ s.leading ⟨(2-i,i),by dsimp; omega⟩) := by
  let a := 2-i
  let b := 2-a
  let c := a-1
  have ha : b=i := by dsimp [a,b]; omega
  have hc : c=1-i := by dsimp [a,c]; omega
  have hca : (ComplexShape.down ℤ).Rel a c := by change (2-i-1)+1=2-i; omega
  let t := eqToHom (congrArg Y.X ha)
  let u := eqToHom (congrArg (fun j => projectiveDualObj d (X.X j)) hc)
  let r := projectiveAdjoint d (inlX f c a hca)
  let z := projectiveAdjoint d (inrX f a)
  have ht' : pairingTranspose d (s.leading ⟨(b,a),by dsimp [b]; omega⟩) ≫ t =
      orientationSign i • s.leading ⟨(a,i),by dsimp [a]; omega⟩ := by
    have aux : ∀ (p q j : ℤ) (h : q=j) (hh : p+j=2),
        pairingTranspose d (s.leading ⟨(q,p),by dsimp; omega⟩) ≫ eqToHom (congrArg Y.X h) =
          orientationSign j • s.leading ⟨(p,j),hh⟩ := by
      intro p q j h hh
      subst q
      rw [eqToHom_refl,Category.comp_id]
      exact strictDegreeTwo_pairingTranspose_at d s.leading ht p j hh
    exact aux a b i ha (by dsimp [a]; omega)
  have hs' : pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp [b,c]; omega⟩) ≫
      f.f b ≫ t = u ≫ (s.boundaryStructure.chainMap d).f i ≫ f.f i := by
    have aux : ∀ (b c i j : ℤ) (hb : b=i) (hc : c=j) (hij : j+i=1),
        pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp; omega⟩) ≫
          f.f b ≫ eqToHom (congrArg Y.X hb) =
          (eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) hc) ≫
            s.boundaryStructure.leading ⟨(j,i),hij⟩ ≫ f.f i) := by
      intro b c i j hb hc hij
      subst b
      subst c
      simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
      rw [strictDegreeOne_pairingTranspose_at d s.boundaryStructure.leading hs j i hij]
    exact aux b c i (1-i) ha hc (by omega)
  have hcast : eqToHom (doubleDualObjectEq d 2 i Y) =
      eqToHom (projectiveDualObj_dual d (Y.X b)) ≫ t := by
    let h := projectiveDualObj_dual d (Y.X b)
    change eqToHom (doubleDualObjectEq d 2 i Y) = eqToHom h ≫ eqToHom (congrArg Y.X ha)
    rw [eqToHom_trans]
  have hsign : orientationSign (2-a+1) = -orientationSign i := by
    rw [show 2-a+1=i+1 by dsimp [a]; omega,orientationSign_succ]
  change projectiveAdjoint d (s.relativeComponent d a) ≫
    eqToHom (doubleDualObjectEq d 2 i Y) ≫ (orientationSign i • 𝟙 _) = _
  rw [comp_zsmul, Category.comp_id, comp_zsmul, hcast, ← Category.assoc,
    projectiveAdjoint_doubleDual_eq_transpose]
  unfold RelativeSymmetricStructure.relativeComponent
  rw [pairingTranspose_add,add_comp,pairingTranspose_comp,pairingTranspose_comp,
    pairingTranspose_zsmul,pairingTranspose_adjoint_comp, smul_add]
  change orientationSign i • ((r ≫ (orientationSign (2-a+1) •
      (pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp [b,c]; omega⟩) ≫ f.f b))) ≫ t) +
    orientationSign i • ((z ≫ pairingTranspose d (s.leading ⟨(b,a),by dsimp [b]; omega⟩)) ≫ t) = _
  have hleft : orientationSign i • ((r ≫ (orientationSign (2-a+1) •
      (pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp [b,c]; omega⟩) ≫ f.f b))) ≫ t) =
        -(r ≫ u ≫ (s.boundaryStructure.chainMap d).f i ≫ f.f i) := by
    let φ := pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp [b,c]; omega⟩)
    let sgn := orientationSign (2-a+1)
    have h : (r ≫ (sgn • (φ ≫ f.f b))) ≫ t = sgn • (r ≫ (φ ≫ f.f b ≫ t)) := by
      simp only [Category.assoc, zsmul_comp, comp_zsmul]
    rw [h]
    unfold φ sgn
    rw [hs', hsign, smul_smul, mul_neg, orientationSign_sq, neg_one_zsmul]
  have hright : orientationSign i •
      ((z ≫ pairingTranspose d (s.leading ⟨(b,a),by dsimp [b]; omega⟩)) ≫ t) =
        z ≫ s.leading ⟨(a,i),by dsimp [a]; omega⟩ := by
    rw [Category.assoc, ht', comp_zsmul, smul_smul, orientationSign_sq, one_smul]
  rw [hleft,hright]
  simp only [oddConeDualRetract,Category.assoc]
  rfl

def oddConeDualTransport {X : ProjectiveChain (C := C)} {i j : ℤ}
    (hij : (ComplexShape.down ℤ).Rel i j) : projectiveDualObj d (X.X (2-i)) ⟶
      (projectiveDualChain d 1 X).X j :=
  eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) (show 2-i=1-j by
    have h : j+1=i := hij
    omega))

set_option backward.isDefEq.respectTransparency false in
theorem oddConeDualRetract_d {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    (projectiveDualChain d 2 (HomologicalComplex.homotopyCofiber f)).d i j ≫ oddConeDualRetract d f j =
      oddConeDualRetract d f i ≫ (projectiveDualChain d 1 X).d i j +
      (show (projectiveDualChain d 2 (HomologicalComplex.homotopyCofiber f)).X i ⟶
          (projectiveDualChain d 1 X).X j from
        orientationSign (3-i) • (projectiveAdjoint d (inrX f (2-i)) ≫
          projectiveAdjoint d (f.f (2-i)) ≫ oddConeDualTransport d (X := X) hij)) := by
  let a := 2-i
  let b := 2-j
  let c := a-1
  let e := b-1
  have hi : j+1=i := hij
  have hab : (ComplexShape.down ℤ).Rel b a := by change (2-i)+1=2-j; omega
  have hac : (ComplexShape.down ℤ).Rel a c := by change (2-i-1)+1=2-i; omega
  have hbe : (ComplexShape.down ℤ).Rel b e := by change (2-j-1)+1=2-j; omega
  let t := (dualDegreeOfShiftComponent d 1 X j).hom
  let u := (dualDegreeOfShiftComponent d 1 X i).hom
  let p := inlX f c a hac
  let q := inlX f e b hbe
  have he : e=a := by dsimp [a,b,e]; omega
  have htp : ∀ (x : ℤ) (hx : x=a) (hb : (ComplexShape.down ℤ).Rel b x),
      inlX f x b hb ≫ HomologicalComplex.homotopyCofiber.d f b a =
        -(X.d x c ≫ p) + eqToHom (congrArg X.X hx) ≫ f.f a ≫ inrX f a := by
    intro x hx hb
    subst x
    rw [eqToHom_refl,Category.id_comp]
    exact inlX_d f b a c hab hac
  have hd := htp e he hbe
  have htr : ∀ (x : ℤ) (hx : x=a) (hh : x=1-j),
      projectiveAdjoint d (eqToHom (congrArg X.X hx)) ≫
        eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) hh) =
          eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) (hx.symm.trans hh)) := by
    intro x hx hh
    subst x
    rw [eqToHom_refl,projectiveAdjoint_id,Category.id_comp]
  have hsg : orientationSign (2-i+1)=orientationSign (3-i) := by rw [show 2-i+1=3-i by omega]
  have h1 : u ≫ (projectiveDualChain d 1 X).d i j =
      (orientationSign (3-i) • projectiveAdjoint d (-X.d e c)) ≫ t := by
    have hh := dualDegreeOfShiftComponent_comm d 1 X i j
    change u ≫ (projectiveDualChain d 1 X).d i j =
      (orientationSign (2-i+1) • projectiveAdjoint d (-X.d e c)) ≫ t at hh
    rw [hsg] at hh
    exact hh
  change (orientationSign (2-i+1) • projectiveAdjoint d (HomologicalComplex.homotopyCofiber.d f b a)) ≫
    (projectiveAdjoint d q ≫ t) = (projectiveAdjoint d p ≫ u) ≫ (projectiveDualChain d 1 X).d i j + _
  rw [Category.assoc (projectiveAdjoint d p) u]
  rw [h1,hsg,zsmul_comp,← Category.assoc (projectiveAdjoint d (HomologicalComplex.homotopyCofiber.d f b a)),
    ← projectiveAdjoint_comp,hd,projectiveAdjoint_add,add_comp,smul_add]
  have hdneg : projectiveAdjoint d (-(X.d e c ≫ p)) =
      projectiveAdjoint d p ≫ projectiveAdjoint d (-X.d e c) := by
    rw [← projectiveAdjoint_comp,neg_comp]
  apply congrArg₂ (fun x y : projectiveDualObj d ((HomologicalComplex.homotopyCofiber f).X a) ⟶
      (projectiveDualChain d 1 X).X j => x+y)
  · calc
      _ = orientationSign (3-i) • (projectiveAdjoint d p ≫ (projectiveAdjoint d (-X.d e c) ≫ t)) := by
        rw [hdneg,Category.assoc]
      _ = projectiveAdjoint d p ≫ (orientationSign (3-i) • (projectiveAdjoint d (-X.d e c) ≫ t)) :=
        (comp_zsmul _ _ _).symm
      _ = _ := congrArg (fun m : projectiveDualObj d (X.X c) ⟶ (projectiveDualChain d 1 X).X j =>
        projectiveAdjoint d p ≫ m) (zsmul_comp (projectiveAdjoint d (-X.d e c)) t (orientationSign (3-i))).symm
  · rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
    simp only [Category.assoc]
    change orientationSign (3-i) • (projectiveAdjoint d (inrX f a) ≫ projectiveAdjoint d (f.f a) ≫
      projectiveAdjoint d (eqToHom (congrArg X.X he)) ≫
      eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) (show e=1-j by dsimp [e,b]; omega))) = _
    rw [htr e he (by dsimp [e,b]; omega)]
    rfl

set_option backward.isDefEq.respectTransparency false in
def oddRelativeLefschetzHomotopy {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 2)
    (hs : gradedTranspose d X 1 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d Y 2 s.leading=s.leading) :
    Homotopy (projectiveDualChainMap d 2 (inr f) ≫ relativeStructureChainMap d s)
      (oddRelativeLefschetzTranspose d s ≫ inr f) where
  hom := oddRelativeLefschetzHomotopyComponent d s
  zero i j h := dite_eq_right h
  comm i := by
    let j := i-1
    let k := i+1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    have hki : (ComplexShape.down ℤ).Rel k i := rfl
    have he : 2-i=1-j := by dsimp [j]; omega
    let D := projectiveDualChain d 2 (HomologicalComplex.homotopyCofiber f)
    let B := s.boundaryStructure.chainMap d
    let R := oddConeDualRetract d f
    let a := projectiveAdjoint d (inrX f (2-i))
    let U := s.leading ⟨(2-i,i),by dsimp; omega⟩
    rw [dNext_eq _ hij,prevD_eq _ hki,oddRelativeLefschetzHomotopyComponent_rel _ _ _ _ hij,
      oddRelativeLefschetzHomotopyComponent_rel _ _ _ _ hki]
    let M := projectiveDualObj d ((HomologicalComplex.homotopyCofiber f).X (2-i)) ⟶
      HomologicalComplex.homotopyCofiber.X f i
    let x : M := D.d i j ≫ (R j ≫ B.f j ≫ inlX f j i hij)
    let y : M := (R i ≫ B.f i ≫ inlX f i k hki) ≫ HomologicalComplex.homotopyCofiber.d f k i
    let z : M := (oddRelativeLefschetzTranspose d s).f i ≫ inrX f i
    change a ≫ s.relativeComponent d i = x+y+z
    apply ext_to_X f i j hij
    · let p := fstX f i j hij
      change (a ≫ s.relativeComponent d i) ≫ p = (x+y+z) ≫ p
      rw [show (x+y+z) ≫ p = x≫p + y≫p + z≫p from by rw [add_comp,add_comp]]
      simp only [x,y,z,p,Category.assoc,relativeComponent_fst_rel _ _ _ _ hij,
        inlX_fstX,Category.comp_id,inrX_fstX,comp_zero,add_zero]
      have hproj : inlX f i k hki ≫ (-fstX f k i hki ≫ X.d i j) = -X.d i j := by
        have h := congrArg (fun w : X.X i ⟶ X.X i => w ≫ X.d i j) (inlX_fstX f i k hki)
        simp only [Category.assoc,Category.id_comp] at h
        calc
          _ = -(inlX f i k hki ≫ fstX f k i hki ≫ X.d i j) := comp_neg _ _
          _ = _ := congrArg Neg.neg h
      rw [d_fstX f k i j hki hij,hproj,comp_neg,comp_neg]
      let b : D.X i ⟶ (projectiveDualChain d 1 X).X j :=
        orientationSign (3-i) • (a ≫ projectiveAdjoint d (f.f (2-i)) ≫ oddConeDualTransport d (X := X) hij)
      have hR : D.d i j ≫ R j = R i ≫ (projectiveDualChain d 1 X).d i j + b :=
        oddConeDualRetract_d d f i j hij
      have hB : (projectiveDualChain d 1 X).d i j ≫ B.f j = B.f i ≫ X.d i j := (B.comm i j).symm
      rw [← Category.assoc (D.d i j) (R j),hR,add_comp,Category.assoc,hB]
      have hT : oddConeDualTransport d (X := X) hij ≫ B.f j =
          s.boundaryStructure.leading ⟨(2-i,j),by dsimp [j]; omega⟩ := by
        have aux : ∀ (x j : ℤ) (h : x=1-j),
            eqToHom (congrArg (fun z => projectiveDualObj d (X.X z)) h) ≫ B.f j =
              s.boundaryStructure.leading ⟨(x,j),by dsimp; omega⟩ := by
          intro x j h
          subst x
          rw [eqToHom_refl,Category.id_comp]
          rfl
        exact aux (2-i) j he
      simp only [b,zsmul_comp,comp_zsmul,Category.assoc,hT]
      have hsign : 2-i+1=3-i := by omega
      rw [hsign]
      abel
    · let p := sndX f i
      change (a ≫ s.relativeComponent d i) ≫ p = (x+y+z) ≫ p
      rw [show (x+y+z) ≫ p = x≫p + y≫p + z≫p from by rw [add_comp,add_comp]]
      simp only [x,y,z,p,Category.assoc,relativeComponent_snd,inlX_sndX,
        comp_zero,zero_add,inrX_sndX,Category.comp_id]
      rw [d_sndX f k i hki,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
      rw [oddRelativeLefschetzTranspose_component d s hs ht i]
      change a ≫ U = (R i ≫ B.f i ≫ f.f i) +
        (-(R i ≫ B.f i ≫ f.f i) + (a ≫ U : D.X i ⟶ Y.X i))
      abel

end Novikov.AdditiveAdjoint
