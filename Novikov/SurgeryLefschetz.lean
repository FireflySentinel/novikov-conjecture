module

public import Novikov.SurgeryDualSplit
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
def coneDualRetract {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i : ℤ) :
    (projectiveDualChain d 1 (HomologicalComplex.homotopyCofiber f)).X i ⟶ (projectiveDualChain d 0 X).X i :=
  projectiveAdjoint d (inlX f ((1-i)-1) (1-i) (by change (1-i)-1+1=1-i; omega)) ≫
    (dualOneOfShiftComponent d X i).hom

set_option backward.isDefEq.respectTransparency false in
def relativeLefschetzTranspose {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 1) :
    projectiveDualChain d 1 (HomologicalComplex.homotopyCofiber f) ⟶ Y :=
  projectiveDualChainMap d 1 (relativeStructureChainMap d s) ≫ (projectiveDoubleDualOneIso d Y).hom

set_option backward.isDefEq.respectTransparency false in
def relativeLefschetzHomotopyComponent {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 1) (i j : ℤ) :
    (projectiveDualChain d 1 (HomologicalComplex.homotopyCofiber f)).X i ⟶
      (HomologicalComplex.homotopyCofiber f).X j :=
  if h : (ComplexShape.down ℤ).Rel j i then
    coneDualRetract d f i ≫ s.boundaryStructure.leading ⟨(0-i,i),by dsimp; omega⟩ ≫ inlX f i j h
  else 0

set_option backward.isDefEq.respectTransparency false in
theorem relativeLefschetzHomotopyComponent_rel {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 1) (i j : ℤ) (h : (ComplexShape.down ℤ).Rel j i) :
    relativeLefschetzHomotopyComponent d s i j =
      coneDualRetract d f i ≫ s.boundaryStructure.leading ⟨(0-i,i),by dsimp; omega⟩ ≫ inlX f i j h :=
  dite_eq_left h

theorem orientationSign_consecutive_product (i : ℤ) :
    orientationSign (i*(1-i)) = 1 := by
  have hh : Even (i*(1-i)) := by
    obtain ⟨n,hn⟩ := Int.even_mul_succ_self (-i)
    refine ⟨-n,?_⟩
    nlinarith
  exact ite_eq_left hh

theorem orientationSign_neg (i : ℤ) : orientationSign (-i)=orientationSign i := by
  unfold orientationSign
  exact if_congr even_neg rfl rfl

theorem orientationSign_square_degree (i : ℤ) : orientationSign (i*(0-i)) = orientationSign i := by
  rw [zero_sub,Int.mul_neg,orientationSign_neg]
  unfold orientationSign
  have hp : Even (i*i) ↔ Even i := by
    rw [Int.even_mul]
    exact ⟨fun h => h.elim id id, Or.inl⟩
  exact if_congr hp rfl rfl

omit [HasFiniteBiproducts C] in
theorem strictDegreeZero_pairingTranspose_at {X : ProjectiveChain (C := C)}
    (s : SymmetricStructure d X 0) (hs : gradedTranspose d X 0 s.leading=s.leading) (i j : ℤ)
    (hij : i+j=0) :
    pairingTranspose d (s.leading ⟨(j,i),by dsimp; omega⟩) =
      orientationSign i • s.leading ⟨(i,j),hij⟩ := by
  have hh := congrFun hs ⟨(i,j),hij⟩
  change orientationSign (i*j) • pairingTranspose d (s.leading ⟨(j,i),by dsimp; omega⟩) =
    s.leading ⟨(i,j),hij⟩ at hh
  have hs' : orientationSign (i*j)=orientationSign i := by
    have h : j=0-i := by omega
    rw [h,orientationSign_square_degree]
  rw [hs'] at hh
  have hh' := congrArg (orientationSign i • ·) hh
  rw [smul_smul,orientationSign_sq,one_smul] at hh'
  exact hh'

omit [HasFiniteBiproducts C] in
theorem strictDegreeOne_pairingTranspose_at {X : ProjectiveChain (C := C)} (p : GradedPairing d X 1)
    (hp : gradedTranspose d X 1 p = p) (i j : ℤ) (hij : i+j=1) :
    pairingTranspose d (p ⟨(j,i),by dsimp; omega⟩) = p ⟨(i,j),hij⟩ := by
  have hh := congrFun hp ⟨(i,j),hij⟩
  change orientationSign (i*j) • pairingTranspose d (p ⟨(j,i),by dsimp; omega⟩) =
    p ⟨(i,j),hij⟩ at hh
  have hs : orientationSign (i*j)=1 := by
    rw [show j=1-i by omega,orientationSign_consecutive_product]
  rw [hs,one_smul] at hh
  exact hh

omit [HasFiniteBiproducts C] in
theorem projectiveAdjoint_doubleDual_eq_transpose {P Q : Karoubi C} (g : projectiveDualObj d P ⟶ Q) :
    projectiveAdjoint d g ≫ eqToHom (projectiveDualObj_dual d P) = pairingTranspose d g := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f,Karoubi.eqToHom_f]
  change d.adj P.X Q.X g.f ≫ (d.adj P.X P.X (d.adj P.X P.X P.p) ≫ 𝟙 _) = d.adj P.X Q.X g.f
  rw [d.adj_adj,Category.comp_id]
  exact Karoubi.comp_p (pairingTranspose d g)

set_option backward.isDefEq.respectTransparency false in
theorem relativeLefschetzTranspose_component {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 1)
    (hs : gradedTranspose d X 0 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d Y 1 s.leading=s.leading) (i : ℤ) :
    (relativeLefschetzTranspose d s).f i =
      -(coneDualRetract d f i ≫ (s.boundaryStructure.chainMap d).f i ≫ f.f i) +
      (show (projectiveDualChain d 1 (HomologicalComplex.homotopyCofiber f)).X i ⟶ Y.X i from
        projectiveAdjoint d (inrX f (1-i)) ≫ s.leading ⟨(1-i,i),by dsimp; omega⟩) := by
  let a := 1-i
  let b := 1-a
  let c := a-1
  have ha : b=i := by dsimp [a,b]; omega
  have hc : c=0-i := by dsimp [a,c]; omega
  have hca : (ComplexShape.down ℤ).Rel a c := by change (1-i-1)+1=1-i; omega
  let t := eqToHom (congrArg Y.X ha)
  let u := eqToHom (congrArg (fun j => projectiveDualObj d (X.X j)) hc)
  let r := projectiveAdjoint d (inlX f c a hca)
  let z := projectiveAdjoint d (inrX f a)
  have ht' : pairingTranspose d (s.leading ⟨(b,a),by dsimp [b]; omega⟩) ≫ t =
      s.leading ⟨(a,i),by dsimp [a]; omega⟩ := by
    have aux : ∀ (p q j : ℤ) (h : q=j) (hh : p+j=1),
        pairingTranspose d (s.leading ⟨(q,p),by dsimp; omega⟩) ≫ eqToHom (congrArg Y.X h) =
          s.leading ⟨(p,j),hh⟩ := by
      intro p q j h hh
      subst q
      rw [eqToHom_refl,Category.comp_id]
      exact strictDegreeOne_pairingTranspose_at d s.leading ht p j hh
    exact aux a b i ha (by dsimp [a]; omega)
  have hs' : pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp [b,c]; omega⟩) ≫
      f.f b ≫ t = orientationSign i •
        (u ≫ (s.boundaryStructure.chainMap d).f i ≫ f.f i) := by
    have aux : ∀ (b c i j : ℤ) (hb : b=i) (hc : c=j) (hij : j+i=0),
        pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp; omega⟩) ≫
          f.f b ≫ eqToHom (congrArg Y.X hb) = orientationSign i •
          (eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) hc) ≫
            s.boundaryStructure.leading ⟨(j,i),hij⟩ ≫ f.f i) := by
      intro b c i j hb hc hij
      subst b
      subst c
      simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
      rw [strictDegreeZero_pairingTranspose_at d s.boundaryStructure hs j i hij,zsmul_comp]
      have h : orientationSign j=orientationSign i := by
        rw [show j = -i by omega,orientationSign_neg]
      rw [h]
    exact aux b c i (0-i) ha hc (by omega)
  have hcast : eqToHom (doubleDualObjectEq d 1 i Y) =
      eqToHom (projectiveDualObj_dual d (Y.X b)) ≫ t := by
    let h := projectiveDualObj_dual d (Y.X b)
    change eqToHom (doubleDualObjectEq d 1 i Y) = eqToHom h ≫ eqToHom (congrArg Y.X ha)
    rw [eqToHom_trans]
  have hsign : orientationSign (1-a+1) = -orientationSign i := by
    rw [show 1-a+1=i+1 by dsimp [a]; omega,orientationSign_succ]
  change projectiveAdjoint d (s.relativeComponent d a) ≫ eqToHom (doubleDualObjectEq d 1 i Y) = _
  rw [hcast,← Category.assoc,projectiveAdjoint_doubleDual_eq_transpose]
  unfold RelativeSymmetricStructure.relativeComponent
  rw [pairingTranspose_add,add_comp,pairingTranspose_comp,pairingTranspose_comp,
    pairingTranspose_zsmul,pairingTranspose_adjoint_comp]
  change (r ≫ (orientationSign (1-a+1) •
      (pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp [b,c]; omega⟩) ≫ f.f b))) ≫ t +
    (z ≫ pairingTranspose d (s.leading ⟨(b,a),by dsimp [b]; omega⟩)) ≫ t = _
  have hleft : (r ≫ (orientationSign (1-a+1) •
      (pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp [b,c]; omega⟩) ≫ f.f b))) ≫ t =
        -(r ≫ u ≫ (s.boundaryStructure.chainMap d).f i ≫ f.f i) := by
    let φ := pairingTranspose d (s.boundaryStructure.leading ⟨(b,c),by dsimp [b,c]; omega⟩)
    let sgn := orientationSign (1-a+1)
    calc
      _ = r ≫ ((sgn • (φ ≫ f.f b)) ≫ t) := Category.assoc _ _ _
      _ = r ≫ (sgn • (φ ≫ f.f b ≫ t)) := congrArg (r ≫ ·)
        ((zsmul_comp _ _ _).trans (congrArg (sgn • ·) (Category.assoc φ (f.f b) t)))
      _ = _ := by
        change r ≫ (orientationSign (1-a+1) • (φ ≫ f.f b ≫ t)) = _
        unfold φ
        rw [hs',hsign,smul_smul,neg_mul,orientationSign_sq,neg_one_zsmul,comp_neg]
  rw [hleft,Category.assoc z,ht']
  simp only [coneDualRetract,Category.assoc]
  rfl

def coneDualTransport {X : ProjectiveChain (C := C)} {i j : ℤ}
    (hij : (ComplexShape.down ℤ).Rel i j) : projectiveDualObj d (X.X (1-i)) ⟶
      (projectiveDualChain d 0 X).X j :=
  eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) (show 1-i=0-j by
    have h : j+1=i := hij
    omega))

set_option backward.isDefEq.respectTransparency false in
theorem coneDualRetract_d {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    (projectiveDualChain d 1 (HomologicalComplex.homotopyCofiber f)).d i j ≫ coneDualRetract d f j =
      coneDualRetract d f i ≫ (projectiveDualChain d 0 X).d i j +
      (show (projectiveDualChain d 1 (HomologicalComplex.homotopyCofiber f)).X i ⟶
          (projectiveDualChain d 0 X).X j from
        orientationSign (2-i) • (projectiveAdjoint d (inrX f (1-i)) ≫
          projectiveAdjoint d (f.f (1-i)) ≫ coneDualTransport d (X := X) hij)) := by
  let a := 1-i
  let b := 1-j
  let c := a-1
  let e := b-1
  have hi : j+1=i := hij
  have hab : (ComplexShape.down ℤ).Rel b a := by change (1-i)+1=1-j; omega
  have hac : (ComplexShape.down ℤ).Rel a c := by change (1-i-1)+1=1-i; omega
  have hbe : (ComplexShape.down ℤ).Rel b e := by change (1-j-1)+1=1-j; omega
  let t := (dualOneOfShiftComponent d X j).hom
  let u := (dualOneOfShiftComponent d X i).hom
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
  have htr : ∀ (x : ℤ) (hx : x=a) (hh : x=0-j),
      projectiveAdjoint d (eqToHom (congrArg X.X hx)) ≫
        eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) hh) =
          eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) (hx.symm.trans hh)) := by
    intro x hx hh
    subst x
    rw [eqToHom_refl,projectiveAdjoint_id,Category.id_comp]
  have hsg : orientationSign (1-i+1)=orientationSign (2-i) := by rw [show 1-i+1=2-i by omega]
  have h1 : u ≫ (projectiveDualChain d 0 X).d i j =
      (orientationSign (2-i) • projectiveAdjoint d (-X.d e c)) ≫ t := by
    have hh := dualOneOfShiftComponent_comm d X i j
    change u ≫ (projectiveDualChain d 0 X).d i j =
      (orientationSign (1-i+1) • projectiveAdjoint d (-X.d e c)) ≫ t at hh
    rw [hsg] at hh
    exact hh
  change (orientationSign (1-i+1) • projectiveAdjoint d (HomologicalComplex.homotopyCofiber.d f b a)) ≫
    (projectiveAdjoint d q ≫ t) = (projectiveAdjoint d p ≫ u) ≫ (projectiveDualChain d 0 X).d i j + _
  rw [Category.assoc (projectiveAdjoint d p) u]
  rw [h1,hsg,zsmul_comp,← Category.assoc (projectiveAdjoint d (HomologicalComplex.homotopyCofiber.d f b a)),
    ← projectiveAdjoint_comp,hd,projectiveAdjoint_add,add_comp,smul_add]
  have hdneg : projectiveAdjoint d (-(X.d e c ≫ p)) =
      projectiveAdjoint d p ≫ projectiveAdjoint d (-X.d e c) := by
    rw [← projectiveAdjoint_comp,neg_comp]
  apply congrArg₂ (fun x y : projectiveDualObj d ((HomologicalComplex.homotopyCofiber f).X a) ⟶
      (projectiveDualChain d 0 X).X j => x+y)
  · calc
      _ = orientationSign (2-i) • (projectiveAdjoint d p ≫ (projectiveAdjoint d (-X.d e c) ≫ t)) := by
        rw [hdneg,Category.assoc]
      _ = projectiveAdjoint d p ≫ (orientationSign (2-i) • (projectiveAdjoint d (-X.d e c) ≫ t)) :=
        (comp_zsmul _ _ _).symm
      _ = _ := congrArg (fun m : projectiveDualObj d (X.X c) ⟶ (projectiveDualChain d 0 X).X j =>
        projectiveAdjoint d p ≫ m) (zsmul_comp (projectiveAdjoint d (-X.d e c)) t (orientationSign (2-i))).symm
  · rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
    simp only [Category.assoc]
    change orientationSign (2-i) • (projectiveAdjoint d (inrX f a) ≫ projectiveAdjoint d (f.f a) ≫
      projectiveAdjoint d (eqToHom (congrArg X.X he)) ≫
      eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) (show e=0-j by dsimp [e,b]; omega))) = _
    rw [htr e he (by dsimp [e,b]; omega)]
    rfl

set_option backward.isDefEq.respectTransparency false in
def relativeLefschetzHomotopy {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 1)
    (hs : gradedTranspose d X 0 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d Y 1 s.leading=s.leading) :
    Homotopy (projectiveDualChainMap d 1 (inr f) ≫ relativeStructureChainMap d s)
      (relativeLefschetzTranspose d s ≫ inr f) where
  hom := relativeLefschetzHomotopyComponent d s
  zero i j h := dite_eq_right h
  comm i := by
    let j := i-1
    let k := i+1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    have hki : (ComplexShape.down ℤ).Rel k i := rfl
    have he : 1-i=0-j := by dsimp [j]; omega
    let D := projectiveDualChain d 1 (HomologicalComplex.homotopyCofiber f)
    let B := s.boundaryStructure.chainMap d
    let R := coneDualRetract d f
    let a := projectiveAdjoint d (inrX f (1-i))
    let U := s.leading ⟨(1-i,i),by dsimp; omega⟩
    rw [dNext_eq _ hij,prevD_eq _ hki,relativeLefschetzHomotopyComponent_rel _ _ _ _ hij,
      relativeLefschetzHomotopyComponent_rel _ _ _ _ hki]
    let M := projectiveDualObj d ((HomologicalComplex.homotopyCofiber f).X (1-i)) ⟶
      HomologicalComplex.homotopyCofiber.X f i
    let x : M := D.d i j ≫ (R j ≫ B.f j ≫ inlX f j i hij)
    let y : M := (R i ≫ B.f i ≫ inlX f i k hki) ≫ HomologicalComplex.homotopyCofiber.d f k i
    let z : M := (relativeLefschetzTranspose d s).f i ≫ inrX f i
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
      let b : D.X i ⟶ (projectiveDualChain d 0 X).X j :=
        orientationSign (2-i) • (a ≫ projectiveAdjoint d (f.f (1-i)) ≫ coneDualTransport d (X := X) hij)
      have hR : D.d i j ≫ R j = R i ≫ (projectiveDualChain d 0 X).d i j + b :=
        coneDualRetract_d d f i j hij
      have hB : (projectiveDualChain d 0 X).d i j ≫ B.f j = B.f i ≫ X.d i j := (B.comm i j).symm
      rw [← Category.assoc (D.d i j) (R j),hR,add_comp,Category.assoc,hB]
      have hT : coneDualTransport d (X := X) hij ≫ B.f j =
          s.boundaryStructure.leading ⟨(1-i,j),by dsimp [j]; omega⟩ := by
        have aux : ∀ (x j : ℤ) (h : x=0-j),
            eqToHom (congrArg (fun z => projectiveDualObj d (X.X z)) h) ≫ B.f j =
              s.boundaryStructure.leading ⟨(x,j),by dsimp; omega⟩ := by
          intro x j h
          subst x
          rw [eqToHom_refl,Category.id_comp]
          rfl
        exact aux (1-i) j he
      simp only [b,zsmul_comp,comp_zsmul,Category.assoc,hT]
      have hsign : 1-i+1=2-i := by omega
      rw [hsign]
      abel
    · let p := sndX f i
      change (a ≫ s.relativeComponent d i) ≫ p = (x+y+z) ≫ p
      rw [show (x+y+z) ≫ p = x≫p + y≫p + z≫p from by rw [add_comp,add_comp]]
      simp only [x,y,z,p,Category.assoc,relativeComponent_snd,inlX_sndX,
        comp_zero,zero_add,inrX_sndX,Category.comp_id]
      rw [d_sndX f k i hki,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
      rw [relativeLefschetzTranspose_component d s hs ht i]
      change a ≫ U = (R i ≫ B.f i ≫ f.f i) +
        (-(R i ≫ B.f i ≫ f.f i) + (a ≫ U : D.X i ⟶ Y.X i))
      abel

end Novikov.AdditiveAdjoint
