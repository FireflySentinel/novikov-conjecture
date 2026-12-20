module

public import Novikov.SurgeryGluingForm
public import Novikov.SurgeryLefschetz

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasFiniteBiproducts C] in
theorem gradedPairing_entry_cast {X : ProjectiveChain (C:=C)} {n a a' b : ℤ}
    (v : GradedPairing d X n) (h : a+b=n) (h' : a'+b=n) (e : a=a') :
    v ⟨(a,b),h⟩=eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) e)≫v ⟨(a',b),h'⟩ := by
  subst a'
  simp only [eqToHom_refl,Category.id_comp]

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)
  (r : SymmetricStructure d Y 0)

abbrev gluingInnerInl (i j : ℤ) (h : (ComplexShape.down ℤ).Rel i j) :
    Y.X j ⟶ (gluedInterior f).X i :=
  inlX (gluingArrow f) j i h

abbrev gluingInnerInr (i : ℤ) : A.X i ⟶ (gluedInterior f).X i :=
  inrX (gluingArrow f) i

set_option backward.isDefEq.respectTransparency false in
theorem pushPairingDifference_glue_entry (a b : ℤ) (hab : a+b=1) :
    pushPairingDifference d 0 r.leading r.leadingCycle (gluingSharedHomotopy f)
      ⟨(a,b),by omega⟩ =
      projectiveAdjoint d (gluingInnerInl f a (a-1) (by change a-1+1=a; omega))≫
        r.leading ⟨(a-1,b),by omega⟩≫(gluingSharedPositive f).f b+
      (show projectiveDualObj d ((gluedInterior f).X a) ⟶ (gluedInterior f).X b from
        orientationSign a • (projectiveAdjoint d ((gluingSharedNegative f).f a)≫
          r.leading ⟨(a,b-1),by omega⟩≫gluingInnerInl f b (b-1) (by change b-1+1=b; omega))) := by
  let E := gluedInterior f
  let g := gluingArrow f
  let p := gluingSharedPositive f
  let q := gluingSharedNegative f
  let j := b-1
  let c := 0-j
  let e := 0-b
  have hc : a=c := by dsimp [c,j]; omega
  have he : e=a-1 := by dsimp [e]; omega
  have hj : (ComplexShape.down ℤ).Rel b j := by change b-1+1=b; omega
  have ha : (ComplexShape.down ℤ).Rel c e := by change e+1=c; dsimp [c,e,j]; omega
  have ha' : (ComplexShape.down ℤ).Rel a (a-1) := by change a-1+1=a; omega
  let F := fun i => projectiveDualObj d (E.X i)
  let D := fun i => projectiveDualObj d (Y.X i)
  let l := gluingInnerInl f c e ha
  let l' := gluingInnerInl f a (a-1) ha'
  let l'' := gluingInnerInl f b j hj
  let S := r.leading
  unfold pushPairingDifference pairingFromHomotopy
  rw [pushPairingMapHomotopy_hom,gluingSharedHomotopy_component f ha,gluingSharedHomotopy_component f hj]
  change orientationSign a • (eqToHom (congrArg F hc)≫
    ((orientationSign c • projectiveAdjoint d l)≫S ⟨(e,b),by dsimp [e]; omega⟩≫p.f b+
      projectiveAdjoint d (q.f c)≫S ⟨(c,j),by dsimp [c]; omega⟩≫l'')) =
    projectiveAdjoint d l'≫S ⟨(a-1,b),by omega⟩≫p.f b+
      (show F a ⟶ E.X b from
        orientationSign a • (projectiveAdjoint d (q.f a)≫S ⟨(a,j),by dsimp [j]; omega⟩≫l''))
  have h₁ : eqToHom (congrArg F hc)≫projectiveAdjoint d l =
      projectiveAdjoint d l'≫eqToHom (congrArg D he.symm) := by
    have ht (x x' y y' : ℤ) (hxx : x=x') (hyy : y=y') (hyx : (ComplexShape.down ℤ).Rel y x)
        (hyx' : (ComplexShape.down ℤ).Rel y' x') :
        eqToHom (congrArg F hyy)≫projectiveAdjoint d (inlX g x' y' hyx') =
          projectiveAdjoint d (inlX g x y hyx)≫eqToHom (congrArg D hxx) := by
      subst x'
      subst y'
      rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact ht (a-1) e a c he.symm hc ha' ha
  have h₂ : eqToHom (congrArg F hc)≫projectiveAdjoint d (q.f c) =
      projectiveAdjoint d (q.f a)≫eqToHom (congrArg D hc) := by
    have ht (x y : ℤ) (h : x=y) : eqToHom (congrArg F h)≫projectiveAdjoint d (q.f y) =
        projectiveAdjoint d (q.f x)≫eqToHom (congrArg D h) := by
      subst y
      rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact ht a c hc
  have hcS : orientationSign a * orientationSign c=1 := by
    rw [← hc,orientationSign_sq]
  rw [comp_add,smul_add,zsmul_comp,comp_zsmul,smul_smul,hcS,one_smul]
  rw [← Category.assoc (eqToHom (congrArg F hc)),h₁,← Category.assoc (eqToHom (congrArg F hc)),h₂]
  simp only [Category.assoc]
  have h₃ := gradedPairing_entry_cast d S (show a-1+b=0 by omega) (show e+b=0 by dsimp [e]; omega) he.symm
  have h₄ := gradedPairing_entry_cast d S (show a+j=0 by dsimp [j]; omega) (show c+j=0 by dsimp [c]; omega) hc
  rw [← Category.assoc (eqToHom (congrArg D he.symm)),← h₃,
    ← Category.assoc (eqToHom (congrArg D hc)),← h₄]

omit [HasFiniteBiproducts C] in
theorem pairingTranspose_sandwich {P Q P' Q' : Karoubi C}
    (u : P ⟶ P') (v : Q ⟶ Q') (b : projectiveDualObj d P ⟶ Q) :
    pairingTranspose d (projectiveAdjoint d u≫b≫v) =
      projectiveAdjoint d v≫pairingTranspose d b≫u := by
  rw [pairingTranspose_adjoint_comp,pairingTranspose_comp,Category.assoc]

omit [HasFiniteBiproducts C] in
theorem symmetricPairingTranspose_entry {X : ProjectiveChain (C:=C)} {n a b : ℤ}
    (p : GradedPairing d X n) (h : gradedTranspose d X n p=p) (hab : a+b=n) :
    pairingTranspose d (p ⟨(b,a),by omega⟩)=orientationSign (a*b) • p ⟨(a,b),hab⟩ := by
  have he := congrFun h ⟨(a,b),hab⟩
  change orientationSign (a*b) • pairingTranspose d (p ⟨(b,a),by omega⟩)=p ⟨(a,b),hab⟩ at he
  rw [← he,smul_smul,orientationSign_sq,one_smul]

set_option backward.isDefEq.respectTransparency false in
theorem gluingCorrection_double_entry (H : ProjectiveHomUniqueHalf (C:=C))
    (hr : gradedTranspose d Y 0 r.leading=r.leading) (a b : ℤ) (hab : a+b=1) :
    let P := gluingSharedPositive f+gluingSharedNegative f
    let l := gluingInnerInl f a (a-1) (by change a-1+1=a; omega)
    let l' := gluingInnerInl f b (b-1) (by change b-1+1=b; omega)
    gluingCorrection d f H r ⟨(a,b),hab⟩+gluingCorrection d f H r ⟨(a,b),hab⟩ =
      projectiveAdjoint d l≫r.leading ⟨(a-1,b),by omega⟩≫P.f b+
        (show projectiveDualObj d ((gluedInterior f).X a) ⟶ (gluedInterior f).X b from
          orientationSign a • (projectiveAdjoint d (P.f a)≫r.leading ⟨(a,b-1),by omega⟩≫l')) := by
  let P := gluingSharedPositive f
  let Q := gluingSharedNegative f
  let l := gluingInnerInl f a (a-1) (by change a-1+1=a; omega)
  let l' := gluingInnerInl f b (b-1) (by change b-1+1=b; omega)
  let x := r.leading ⟨(a-1,b),by omega⟩
  let y := r.leading ⟨(a,b-1),by omega⟩
  let z := r.leading ⟨(b-1,a),by omega⟩
  let w := r.leading ⟨(b,a-1),by omega⟩
  let η : GradedPairing d (gluedInterior f) 1 := pushPairingDifference d 0 r.leading r.leadingCycle (gluingSharedHomotopy f)
  let q : GradingIndex 1 := ⟨(a,b),hab⟩
  have hv : gluingCorrection d f H r q+gluingCorrection d f H r q =
      η q + orientationSign (a*b) • pairingTranspose d (η ⟨(b,a),by omega⟩) :=
    congrFun (halfPairing_double d H (gluedInterior f) 1 (η+gradedTranspose d _ 1 η)) q
  change gluingCorrection d f H r q+gluingCorrection d f H r q =
    projectiveAdjoint d l≫x≫(P.f b+Q.f b)+
      (show projectiveDualObj d ((gluedInterior f).X a) ⟶ (gluedInterior f).X b from
        orientationSign a • (projectiveAdjoint d (P.f a+Q.f a)≫y≫l'))
  rw [hv]
  have ha : orientationSign (a*b)=1 := by
    rw [show b=1-a by omega,orientationSign_consecutive_product]
  rw [ha,one_smul]
  have h₁ : η q = projectiveAdjoint d l≫x≫P.f b+
      (show projectiveDualObj d ((gluedInterior f).X a) ⟶ (gluedInterior f).X b from
        orientationSign a • (projectiveAdjoint d (Q.f a)≫y≫l')) :=
    pushPairingDifference_glue_entry d f r a b hab
  have h₂ : η ⟨(b,a),by omega⟩=projectiveAdjoint d l'≫z≫P.f a+
      (show projectiveDualObj d ((gluedInterior f).X b) ⟶ (gluedInterior f).X a from
        orientationSign b • (projectiveAdjoint d (Q.f b)≫w≫l)) :=
    pushPairingDifference_glue_entry d f r b a (by omega)
  have hz : pairingTranspose d z=orientationSign a • y := by
    have h := symmetricPairingTranspose_entry d r.leading hr (show a+(b-1)=0 by omega)
    change pairingTranspose d z = orientationSign (a*(b-1)) • y at h
    have hs : orientationSign (a*(b-1))=orientationSign a := by
      rw [show b-1=0-a by omega,orientationSign_square_degree]
    rw [hs] at h
    exact h
  have hw : pairingTranspose d w=orientationSign b • x := by
    have h := symmetricPairingTranspose_entry d r.leading hr (show (a-1)+b=0 by omega)
    change pairingTranspose d w = orientationSign ((a-1)*b) • x at h
    have hs : orientationSign ((a-1)*b)=orientationSign b := by
      rw [mul_comm,show a-1=0-b by omega,orientationSign_square_degree]
    rw [hs] at h
    exact h
  rw [h₁,h₂,pairingTranspose_add,pairingTranspose_zsmul,pairingTranspose_sandwich,pairingTranspose_sandwich,hz,hw]
  simp only [zsmul_comp,comp_zsmul,smul_smul,orientationSign_sq,one_smul,
    projectiveAdjoint_add,add_comp,comp_add,smul_add]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem gluingCorrection_double_snd (H : ProjectiveHomUniqueHalf (C:=C))
    (hr : gradedTranspose d Y 0 r.leading=r.leading) (a b : ℤ) (hab : a+b=1) :
    let l := gluingInnerInl f a (a-1) (by change a-1+1=a; omega)
    (gluingCorrection d f H r ⟨(a,b),hab⟩+gluingCorrection d f H r ⟨(a,b),hab⟩)≫
        sndX (gluingArrow f) b =
      projectiveAdjoint d l≫r.leading ⟨(a-1,b),by omega⟩≫
        (((gluingBoundaryPositive W Y).f b+(gluingBoundaryNegative W Y).f b)≫f.f b) := by
  rw [gluingCorrection_double_entry d f r H hr a b hab]
  dsimp only
  let P := gluingBoundaryPositive W Y
  let Q := gluingBoundaryNegative W Y
  let L := gluingInnerInl f a (a-1) (by change a-1+1=a; omega)
  let M := gluingInnerInl f b (b-1) (by change b-1+1=b; omega)
  let G := gluingArrow f
  change (projectiveAdjoint d L≫r.leading ⟨(a-1,b),by omega⟩≫
    ((P.f b≫f.f b≫gluingInnerInr f b)+(Q.f b≫f.f b≫gluingInnerInr f b))+
    orientationSign a • (projectiveAdjoint d ((P.f a≫f.f a≫gluingInnerInr f a)+(Q.f a≫f.f a≫gluingInnerInr f a))≫
      r.leading ⟨(a,b-1),by omega⟩≫M))≫sndX G b =
    projectiveAdjoint d L≫r.leading ⟨(a-1,b),by omega⟩≫((P.f b+Q.f b)≫f.f b)
  unfold L M gluingInnerInl gluingInnerInr G
  simp only [Category.assoc,add_comp,comp_add,zsmul_comp,inlX_sndX,inrX_sndX,comp_zero,smul_zero,
    add_zero,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem gluingCorrection_double_fst (H : ProjectiveHomUniqueHalf (C:=C))
    (hr : gradedTranspose d Y 0 r.leading=r.leading) (a b : ℤ) (hab : a+b=1) :
    let hj : (ComplexShape.down ℤ).Rel b (b-1) := by change b-1+1=b; omega
    (gluingCorrection d f H r ⟨(a,b),hab⟩+gluingCorrection d f H r ⟨(a,b),hab⟩)≫
        fstX (gluingArrow f) b (b-1) hj =
      orientationSign a • (projectiveAdjoint d (((gluingBoundaryPositive W Y).f a+
        (gluingBoundaryNegative W Y).f a)≫f.f a≫inrX (gluingArrow f) a)≫
          r.leading ⟨(a,b-1),by omega⟩) := by
  rw [gluingCorrection_double_entry d f r H hr a b hab]
  dsimp only
  let P := gluingBoundaryPositive W Y
  let Q := gluingBoundaryNegative W Y
  let L := gluingInnerInl f a (a-1) (by change a-1+1=a; omega)
  let M := gluingInnerInl f b (b-1) (by change b-1+1=b; omega)
  let G := gluingArrow f
  let hb : (ComplexShape.down ℤ).Rel b (b-1) := by change b-1+1=b; omega
  change (projectiveAdjoint d L≫r.leading ⟨(a-1,b),by omega⟩≫
    ((P.f b≫f.f b≫gluingInnerInr f b)+(Q.f b≫f.f b≫gluingInnerInr f b))+
    orientationSign a • (projectiveAdjoint d ((P.f a≫f.f a≫gluingInnerInr f a)+(Q.f a≫f.f a≫gluingInnerInr f a))≫
      r.leading ⟨(a,b-1),by omega⟩≫M))≫fstX G b (b-1) hb =
      orientationSign a • (projectiveAdjoint d ((P.f a+Q.f a)≫f.f a≫gluingInnerInr f a)≫
        r.leading ⟨(a,b-1),by omega⟩)
  unfold L M gluingInnerInl gluingInnerInr G
  simp only [Category.assoc,add_comp,comp_add,zsmul_comp,inlX_fstX,inrX_fstX,comp_zero,
    add_zero,zero_add,Category.comp_id]

end Novikov.AdditiveAdjoint
