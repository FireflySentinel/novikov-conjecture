module

public import Novikov.SurgeryGluingNullComponents

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)

omit d in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem gluedToOldCofiber_snd (i : ℤ) :
    (gluedToOldCofiber f).f i≫sndX f i =
      sndX (gluedBoundaryInclusion f) i≫sndX (gluingArrow f) i := by
  let b := gluedBoundaryInclusion f
  let a := gluingArrow f
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  apply ext_from_X b j i hij
  · rw [gluedToOldCofiber_outerInl_assoc,inlX_sndX,comp_zero,inlX_sndX_assoc,zero_comp]
  · apply ext_from_X a j i hij
    · change _≫inrX b i≫(gluedToOldCofiber f).f i≫sndX f i =
        _≫inrX b i≫sndX b i≫sndX a i
      rw [gluedToOldCofiber_innerInl_assoc,inlX_sndX,comp_zero,
        inrX_sndX_assoc,inlX_sndX]
    · change _≫inrX b i≫(gluedToOldCofiber f).f i≫sndX f i =
        _≫inrX b i≫sndX b i≫sndX a i
      rw [gluedToOldCofiber_innerInr_assoc,inrX_sndX_assoc,inrX_sndX,inrX_sndX]

omit d in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem gluedToOldCofiber_fst (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (gluedToOldCofiber f).f i≫fstX f i j hij =
      fstX (gluedBoundaryInclusion f) i j hij≫(gluingBoundaryExternal W Y).f j+
      sndX (gluedBoundaryInclusion f) i≫fstX (gluingArrow f) i j hij≫(gluingBoundaryShared W Y).f j := by
  let b := gluedBoundaryInclusion f
  let a := gluingArrow f
  apply ext_from_X b j i hij
  · rw [gluedToOldCofiber_outerInl_assoc,inlX_fstX,Category.comp_id,comp_add,
        inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
  · apply ext_from_X a j i hij
    · change _≫inrX b i≫(gluedToOldCofiber f).f i≫fstX f i j hij =
        _≫inrX b i≫(fstX b i j hij≫(gluingBoundaryExternal W Y).f j+
          sndX b i≫fstX a i j hij≫(gluingBoundaryShared W Y).f j)
      rw [gluedToOldCofiber_innerInl_assoc,inlX_fstX,Category.comp_id,comp_add,
        inrX_fstX_assoc,inrX_sndX_assoc,zero_comp,zero_add,inlX_fstX_assoc]
    · change _≫inrX b i≫(gluedToOldCofiber f).f i≫fstX f i j hij =
        _≫inrX b i≫(fstX b i j hij≫(gluingBoundaryExternal W Y).f j+
          sndX b i≫fstX a i j hij≫(gluingBoundaryShared W Y).f j)
      rw [gluedToOldCofiber_innerInr_assoc,inrX_fstX,comp_add,
        inrX_fstX_assoc,inrX_sndX_assoc,zero_comp,zero_add,inrX_fstX_assoc,zero_comp]

variable (s : RelativeSymmetricStructure d f 1) (p : SymmetricStructure d W 0) (r : SymmetricStructure d Y 0)
  (hs : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
  (H : ProjectiveHomUniqueHalf (C:=C))

set_option backward.isDefEq.respectTransparency false in
theorem gluingNullCorrection_double_snd (i : ℤ) :
    ((gluingNullCorrection d f s p r hs H).f i+(gluingNullCorrection d f s p r hs H).f i)≫sndX f i =
      projectiveAdjoint d (inlX (gluingArrow f) ((1-i)-1) (1-i)
        (by change (1-i)-1+1=1-i; omega))≫
        r.leading ⟨((1-i)-1,i),by dsimp; omega⟩≫
        ((gluingBoundaryPositive W Y).f i+(gluingBoundaryNegative W Y).f i)≫f.f i := by
  let j := i-1
  let k := i+1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  have hki : (ComplexShape.down ℤ).Rel k i := rfl
  rw [gluingNullCorrection_double d f s p r hs H i j k hij hki,add_comp,
    gluingCorrectingHomotopy_double d f s p r hs H j i hij,gluingCorrectingHomotopy_double d f s p r hs H i k hki]
  simp only [Category.assoc,inlX_sndX,comp_zero,zero_add]
  have hR : inlX f i k hki≫(homotopyCofiber f).d k i≫sndX f i=f.f i := by
    change inlX f i k hki≫homotopyCofiber.d f k i≫sndX f i = f.f i
    rw [d_sndX f k i hki,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
  rw [hR]

set_option backward.isDefEq.respectTransparency false in
theorem gluingNullCorrection_double_fst (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    let a := 1-i
    let L := inrX (gluingArrow f) a
    ((gluingNullCorrection d f s p r hs H).f i+(gluingNullCorrection d f s p r hs H).f i)≫fstX f i j hij =
      orientationSign (a+1) • (projectiveAdjoint d ((gluingArrow f).f a≫L)≫
        r.leading ⟨(a,j),by have h : j+1=i := hij; omega⟩≫
        ((gluingBoundaryPositive W Y).f j+(gluingBoundaryNegative W Y).f j)) := by
  have hj : j=i-1 := by have h : j+1=i := hij; omega
  subst j
  let j := i-1
  let k := i+1
  let a := 1-i
  let g := gluingArrow f
  let E := homotopyCofiber g
  let T : Y.X a ⟶ E.X a := g.f a≫inrX g a
  let P := gluingBoundaryPositive W Y+gluingBoundaryNegative W Y
  let l : Y.X (a-1) ⟶ E.X a := inlX g (a-1) a (by change a-1+1=a; omega)
  let m := 1-j
  have hma : m-1=a := by dsimp [m,j,a]; omega
  have hki : (ComplexShape.down ℤ).Rel k i := rfl
  rw [gluingNullCorrection_double d f s p r hs H i j k hij hki,add_comp,
    gluingCorrectingHomotopy_double d f s p r hs H j i hij,gluingCorrectingHomotopy_double d f s p r hs H i k hki]
  let b := r.leading ⟨(a,j),by dsimp [a,j]; omega⟩
  let c := r.leading ⟨(a-1,i),by dsimp [a]; omega⟩
  have hD : (projectiveDualChain d 1 E).d i j =
      orientationSign (a+1) • projectiveAdjoint d (E.d m a) := rfl
  rw [hD,zsmul_comp,zsmul_comp]
  simp only [Category.assoc]
  have hX : inlX f i k hki≫(homotopyCofiber f).d k i≫fstX f i j hij =
      -((gluingBoundary W Y).d i j) := by
    change inlX f i k hki≫homotopyCofiber.d f k i≫fstX f i j hij = -(gluingBoundary W Y).d i j
    rw [d_fstX f k i j hki hij,comp_neg,inlX_fstX_assoc]
  change orientationSign (a+1) •
      (projectiveAdjoint d (E.d m a)≫projectiveAdjoint d (inlX g (m-1) m _)≫
        r.leading ⟨(m-1,j),by dsimp [m,a,j]; omega⟩≫P.f j≫inlX f j i hij≫fstX f i j hij)+
      projectiveAdjoint d l≫c≫P.f i≫inlX f i k hki≫(homotopyCofiber f).d k i≫fstX f i j hij = _
  rw [inlX_fstX,Category.comp_id,hX,comp_neg]
  have hPc : P.f i≫(gluingBoundary W Y).d i j=Y.d i j≫P.f j := P.comm i j
  rw [hPc]
  have hL (m' : ℤ) (h : m'-1=a) :
      ∀ hx : (ComplexShape.down ℤ).Rel m' (m'-1),
      projectiveAdjoint d (E.d m' a)≫projectiveAdjoint d (inlX g (m'-1) m' hx)≫
        r.leading ⟨(m'-1,j),by dsimp [a,j] at h ⊢; omega⟩ =
          projectiveAdjoint d T≫b-
          projectiveAdjoint d l≫projectiveAdjoint d (Y.d a (a-1))≫b := by
    intro hx
    have hm : m'=a+1 := by omega
    subst m'
    have ht (x : ℤ) (he : x=a) (hh : (ComplexShape.down ℤ).Rel (a+1) x) :
        projectiveAdjoint d (E.d (a+1) a)≫projectiveAdjoint d (inlX g x (a+1) hh)≫
          r.leading ⟨(x,j),by dsimp [a,j] at he ⊢; omega⟩ =
            projectiveAdjoint d T≫b-
            projectiveAdjoint d l≫projectiveAdjoint d (Y.d a (a-1))≫b := by
      subst x
      let hrel : (ComplexShape.down ℤ).Rel a (a-1) := by change a-1+1=a; omega
      rw [← Category.assoc (projectiveAdjoint d (E.d (a+1) a)),← projectiveAdjoint_comp]
      change projectiveAdjoint d (inlX g a (a+1) rfl≫homotopyCofiber.d g (a+1) a)≫b = _
      rw [inlX_d g (a+1) a (a-1) rfl hrel]
      change projectiveAdjoint d (-(Y.d a (a-1)≫l)+T)≫b = _
      have hAdd := map_add (projectiveAdjointHom d (Y.X a) (E.X a))
         (-(Y.d a (a-1)≫l)) T
      change projectiveAdjoint d (-(Y.d a (a-1)≫l)+T) =
        projectiveAdjoint d (-(Y.d a (a-1)≫l))+projectiveAdjoint d T at hAdd
      have hn : projectiveAdjoint d (-(Y.d a (a-1)≫l))=-projectiveAdjoint d (Y.d a (a-1)≫l) :=
        (projectiveAdjointHom d (Y.X a) (E.X a)).map_neg _
      rw [hAdd,hn,projectiveAdjoint_comp,add_comp,neg_comp,Category.assoc]
      abel
    exact ht _ h hx
  rw [← Category.assoc (projectiveAdjoint d (inlX g (m-1) m _)),
      ← Category.assoc (projectiveAdjoint d (E.d m a)),hL m hma]
  have hcycle := congrFun r.leadingCycle ⟨((a-1),j),by dsimp [a,j]; omega⟩
  change projectiveAdjoint d (Y.d ((a-1)+1) (a-1))≫
      r.leading ⟨((a-1)+1,j),by dsimp [a,j]; omega⟩+
      orientationSign (a-1) • (r.leading ⟨(a-1,j+1),by dsimp [a,j]; omega⟩≫Y.d (j+1) j)=0 at hcycle
  have hcycle' : projectiveAdjoint d (Y.d a (a-1))≫b+orientationSign (a-1) • (c≫Y.d i j)=0 := by
    have ha₁ : (a-1)+1=a := by omega
    have hj₁ : j+1=i := by dsimp [j]; omega
    let hA (v : {v : ℤ // v+j=0}) : projectiveDualObj d (Y.X (a-1)) ⟶ Y.X j := projectiveAdjoint d (Y.d v.val (a-1))≫r.leading ⟨(v.val,j),v.property⟩
    let hB (v : {v : ℤ // a-1+v=0}) : projectiveDualObj d (Y.X (a-1)) ⟶ Y.X j := r.leading ⟨(a-1,v.val),v.property⟩≫Y.d v.val j
    have ha' : (⟨(a-1)+1,by dsimp [a,j]; omega⟩ : {v : ℤ // v+j=0}) = ⟨a,by dsimp [a,j]; omega⟩ :=
      Subtype.ext ha₁
    have hj' : (⟨j+1,by dsimp [a,j]; omega⟩ : {v : ℤ // a-1+v=0}) = ⟨i,by dsimp [a,j]; omega⟩ :=
      Subtype.ext hj₁
    have hxA := congrArg hA ha'
    have hxB := congrArg hB hj'
    dsimp only [hA] at hxA
    dsimp only [hB] at hxB
    rw [hxA,hxB] at hcycle
    exact hcycle
  have hS : orientationSign (a+1)*orientationSign (a-1)=1 := by
    rw [show a+1=(a-1)+1+1 by omega,orientationSign_succ,orientationSign_succ,neg_neg,orientationSign_sq]
  have hZ : orientationSign (a+1) •
      (projectiveAdjoint d l≫projectiveAdjoint d (Y.d a (a-1))≫b≫P.f j) =
      -(projectiveAdjoint d l≫c≫Y.d i j≫P.f j) := by
    have h := congrArg (fun z => orientationSign (a+1) • (projectiveAdjoint d l≫z≫P.f j)) hcycle'
    simp only [add_comp,comp_add,Category.assoc,smul_add,zsmul_comp,comp_zsmul,smul_smul,hS,one_smul,
      zero_comp,comp_zero,smul_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  change _ = orientationSign (a+1) • (projectiveAdjoint d T≫b≫P.f j)
  simp only [sub_comp,smul_sub,Category.assoc]
  rw [hZ]
  simp only [comp_neg]
  abel

end Novikov.AdditiveAdjoint
