module

public import Novikov.SurgeryOddGluingIdentities

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint.OddGluing

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)
  (s : RelativeSymmetricStructure d f 2) (p : SymmetricStructure d W 1) (r : SymmetricStructure d Y 1)
  (H : ProjectiveHomUniqueHalf (C:=C))
  (hs : gradedTranspose d A 2 s.leading=s.leading)
  (hb : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
  (hp : gradedTranspose d W 1 p.leading=p.leading)
  (hr : gradedTranspose d Y 1 r.leading=r.leading)

abbrev gluedLefschetz :=
  relativeStructureChainMap d (gluedRelativeStructure d f H s p r hs hb hp hr)

set_option backward.isDefEq.respectTransparency false in
theorem gluedLefschetz_snd_double (i : ℤ) :
    ((gluedLefschetz d f s p r H hs hb hp hr).f i≫(gluedToOldCofiber f).f i+
      (gluedLefschetz d f s p r H hs hb hp hr).f i≫(gluedToOldCofiber f).f i)≫sndX f i =
      ((gluingOldLefschetzOnCone d f s).f i+(gluingOldLefschetzOnCone d f s).f i)≫sndX f i-
        ((gluingNullCorrection d f s p r hb H).f i+(gluingNullCorrection d f s p r hb H).f i)≫sndX f i := by
  let a := 2-i
  let R := gluedRelativeStructure d f H s p r hs hb hp hr
  let g := gluingArrow f
  let b := gluedBoundaryInclusion f
  let P := gluingBoundaryPositive W Y
  let Q := gluingBoundaryNegative W Y
  let u := gluingInnerInr f a
  let L := gluingInnerInl f a (a-1) (by change a-1+1=a; omega)
  let q : GradingIndex 2 := ⟨(a,i),by dsimp [a]; omega⟩
  let old : (projectiveDualChain d 2 (gluedInterior f)).X i ⟶ (homotopyCofiber f).X i :=
    projectiveAdjoint d u≫s.relativeComponent d i
  change (R.relativeComponent d i≫(gluedToOldCofiber f).f i+
    R.relativeComponent d i≫(gluedToOldCofiber f).f i)≫sndX f i =
    (old+old)≫sndX f i-_
  rw [gluingNullCorrection_double_snd d f s p r hb H i]
  simp only [old,add_comp,Category.assoc,gluedToOldCofiber_snd,← Category.assoc (R.relativeComponent d i),
    relativeComponent_snd,comp_add]
  change (R.leading q≫sndX g i)+(R.leading q≫sndX g i) =
    projectiveAdjoint d u≫s.leading q+projectiveAdjoint d u≫s.leading q-
      (projectiveAdjoint d L≫r.leading ⟨(a-1,i),by dsimp [a]; omega⟩≫P.f i≫f.f i+
        projectiveAdjoint d L≫r.leading ⟨(a-1,i),by dsimp [a]; omega⟩≫Q.f i≫f.f i)
  have hP : projectiveAdjoint d L≫r.leading ⟨(a-1,i),by dsimp [a]; omega⟩≫(P.f i+Q.f i)≫f.f i=
      (projectiveAdjoint d L≫r.leading ⟨(a-1,i),by dsimp [a]; omega⟩≫P.f i≫f.f i+
        projectiveAdjoint d L≫r.leading ⟨(a-1,i),by dsimp [a]; omega⟩≫Q.f i≫f.f i) := by
    simp only [add_comp,comp_add]
  rw [← hP]
  change ((projectiveAdjoint d u≫s.leading q≫gluingInnerInr f i)-
    gluingCorrection d f H r q)≫sndX g i+
    ((projectiveAdjoint d u≫s.leading q≫gluingInnerInr f i)-gluingCorrection d f H r q)≫sndX g i = _
  have h := gluingCorrection_double_snd d f r H hr a i (by dsimp [a]; omega)
  change (gluingCorrection d f H r q+gluingCorrection d f H r q)≫sndX g i =
      projectiveAdjoint d L≫r.leading ⟨(a-1,i),by dsimp [a]; omega⟩≫((P.f i+Q.f i)≫f.f i) at h
  rw [add_comp] at h
  rw [sub_comp]
  simp only [Category.assoc]
  have hz : gluingInnerInr f i≫sndX g i=𝟙 (A.X i) := inrX_sndX _ _
  rw [hz,Category.comp_id,← h]
  abel

include hb in
set_option backward.isDefEq.respectTransparency false in
theorem gluingBoundaryPairing_double_difference (a j : ℤ) (haj : a+j=1) :
    let g := gluingArrow f
    let P := gluingBoundaryPositive W Y
    let Q := gluingBoundaryNegative W Y
    let W₀ := gluingBoundaryExternal W Y
    let u := gluingInnerInr f a
    let q : GradingIndex 1 := ⟨(a,j),haj⟩
    (projectiveAdjoint d u≫projectiveAdjoint d (f.f a)≫s.boundaryStructure.leading q+
      projectiveAdjoint d u≫projectiveAdjoint d (f.f a)≫s.boundaryStructure.leading q) -
      (projectiveAdjoint d ((P.f a+Q.f a)≫f.f a≫u)≫r.leading q≫(gluingBoundaryShared W Y).f j) -
      (projectiveAdjoint d (g.f a≫u)≫r.leading q≫(P.f j+Q.f j)) =
      projectiveAdjoint d (W₀.f a≫f.f a≫u)≫p.leading q≫W₀.f j+
      projectiveAdjoint d (W₀.f a≫f.f a≫u)≫p.leading q≫W₀.f j := by
  dsimp only
  rw [hb]
  let P := gluingBoundaryPositive W Y
  let Q := gluingBoundaryNegative W Y
  let W₀ := gluingBoundaryExternal W Y
  let u := gluingInnerInr f a
  let g := gluingArrow f
  let q : GradingIndex 1 := ⟨(a,j),haj⟩
  have hh (i : ℤ) : (gluingBoundaryShared W Y).f i=P.f i-Q.f i :=
    congrArg (fun m=>HomologicalComplex.Hom.f m i) (gluingBoundaryShared_difference W Y)
  have hG : g.f a≫u = (gluingBoundaryShared W Y).f a≫f.f a≫u := by
    change ((gluingBoundaryShared W Y).f a≫f.f a)≫u = _
    rw [Category.assoc]
  rw [hG,hh j,hh a]
  change (projectiveAdjoint d u≫projectiveAdjoint d (f.f a)≫
    ((projectiveAdjoint d (W₀.f a)≫p.leading q≫W₀.f j)+
      (projectiveAdjoint d (P.f a)≫r.leading q≫P.f j)-
        (projectiveAdjoint d (Q.f a)≫r.leading q≫Q.f j))+
    projectiveAdjoint d u≫projectiveAdjoint d (f.f a)≫
      ((projectiveAdjoint d (W₀.f a)≫p.leading q≫W₀.f j)+
        (projectiveAdjoint d (P.f a)≫r.leading q≫P.f j)-
          (projectiveAdjoint d (Q.f a)≫r.leading q≫Q.f j)))-
      (projectiveAdjoint d ((P.f a+Q.f a)≫f.f a≫u)≫r.leading q≫(P.f j-Q.f j))-
      (projectiveAdjoint d ((P.f a-Q.f a)≫f.f a≫u)≫r.leading q≫(P.f j+Q.f j))=_
  have hsub {U V : Karoubi C} (x y : U ⟶ V) :
      projectiveAdjoint d (x-y)=projectiveAdjoint d x-projectiveAdjoint d y :=
    (projectiveAdjointHom d U V).map_sub x y
  simp only [projectiveAdjoint_comp,projectiveAdjoint_add,hsub,comp_add,comp_sub,add_comp,sub_comp,Category.assoc]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem gluedLefschetz_fst_double (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    ((gluedLefschetz d f s p r H hs hb hp hr).f i≫(gluedToOldCofiber f).f i+
      (gluedLefschetz d f s p r H hs hb hp hr).f i≫(gluedToOldCofiber f).f i)≫fstX f i j hij =
      ((gluingOldLefschetzOnCone d f s).f i+(gluingOldLefschetzOnCone d f s).f i)≫fstX f i j hij-
        ((gluingNullCorrection d f s p r hb H).f i+(gluingNullCorrection d f s p r hb H).f i)≫fstX f i j hij := by
  have hj : j=i-1 := by have h : j+1=i := hij; omega
  subst j
  let j := i-1
  let a := 2-i
  let g := gluingArrow f
  let b := gluedBoundaryInclusion f
  let R := gluedRelativeStructure d f H s p r hs hb hp hr
  let P := gluingBoundaryPositive W Y
  let Q := gluingBoundaryNegative W Y
  let W₀ := gluingBoundaryExternal W Y
  let S := gluingBoundaryShared W Y
  let u := gluingInnerInr f a
  let q : GradingIndex 1 := ⟨(a,j),by dsimp [a,j]; omega⟩
  let t : GradingIndex 2 := ⟨(a,i),by dsimp [a]; omega⟩
  let old : (projectiveDualChain d 2 (gluedInterior f)).X i ⟶ (homotopyCofiber f).X i :=
    projectiveAdjoint d u≫s.relativeComponent d i
  change (R.relativeComponent d i≫(gluedToOldCofiber f).f i+
    R.relativeComponent d i≫(gluedToOldCofiber f).f i)≫fstX f i j hij =
    (old+old)≫fstX f i j hij-_
  rw [gluingNullCorrection_double_fst d f s p r hb H i j hij]
  simp only [old,add_comp,Category.assoc,gluedToOldCofiber_fst,comp_add,
    ← Category.assoc (R.relativeComponent d i),relativeComponent_fst_rel d R i j hij,relativeComponent_snd,
    relativeComponent_fst_rel d s i j hij]
  have hL : R.leading t≫fstX g i j hij+R.leading t≫fstX g i j hij =
      -(orientationSign a • (projectiveAdjoint d ((P.f a+Q.f a)≫f.f a≫u)≫r.leading q)) := by
    change ((projectiveAdjoint d u≫s.leading t≫gluingInnerInr f i)-gluingCorrection d f H r t)≫fstX g i j hij+
      ((projectiveAdjoint d u≫s.leading t≫gluingInnerInr f i)-gluingCorrection d f H r t)≫fstX g i j hij=_
    have h := gluingCorrection_double_fst d f r H hr a i (by dsimp [a]; omega)
    change (gluingCorrection d f H r t+gluingCorrection d f H r t)≫fstX g i j hij =
      orientationSign a • (projectiveAdjoint d ((P.f a+Q.f a)≫f.f a≫u)≫r.leading q) at h
    rw [add_comp] at h
    rw [sub_comp]
    simp only [Category.assoc]
    have hz : gluingInnerInr f i≫fstX g i j hij=0 := inrX_fstX _ _ _ _
    rw [hz]
    simp only [comp_zero,zero_sub]
    rw [← neg_add,h]
  have hsign : -orientationSign a=orientationSign (a+1) := (orientationSign_succ a).symm
  have he := gluingBoundaryPairing_double_difference d f s p r hb a j q.property
  have hB : (b.f a)=W₀.f a≫f.f a≫u := rfl
  rw [hB]
  simp only [zsmul_comp,comp_zsmul,Category.assoc]
  let D₀ := projectiveDualObj d ((gluedInterior f).X a)
  let X : D₀ ⟶ (gluingBoundary W Y).X j := R.leading t≫fstX g i j hij≫S.f j
  let B : D₀ ⟶ (gluingBoundary W Y).X j :=
    projectiveAdjoint d (W₀.f a≫f.f a≫u)≫p.leading q≫W₀.f j
  let C₀ : D₀ ⟶ (gluingBoundary W Y).X j :=
    projectiveAdjoint d u≫projectiveAdjoint d (f.f a)≫s.boundaryStructure.leading q
  let E₀ : D₀ ⟶ (gluingBoundary W Y).X j :=
    projectiveAdjoint d ((P.f a+Q.f a)≫f.f a≫u)≫r.leading q≫S.f j
  let D : D₀ ⟶ (gluingBoundary W Y).X j :=
    projectiveAdjoint d (g.f a≫u)≫r.leading q≫(P.f j+Q.f j)
  let D₁ : D₀ ⟶ (gluingBoundary W Y).X j :=
    projectiveAdjoint d (g.f a≫u)≫r.leading q≫P.f j
  let D₂ : D₀ ⟶ (gluingBoundary W Y).X j :=
    projectiveAdjoint d (g.f a≫u)≫r.leading q≫Q.f j
  let ε := orientationSign (a+1)
  change (ε • B+X)+(ε • B+X) = ε • C₀+ε • C₀-ε • (D₁+D₂)
  have hD : D₁+D₂=D := by
    dsimp only [D,D₁,D₂]
    simp only [comp_add]
  rw [hD]
  have hcorr : X+X=ε • E₀ := by
    dsimp only [X,E₀,ε]
    calc
      _ = (R.leading t≫fstX g i j hij+R.leading t≫fstX g i j hij)≫S.f j := by
        rw [add_comp]
        simp only [Category.assoc]
      _ = _ := by
        rw [hL,neg_comp,zsmul_comp,← neg_smul,hsign]
        simp only [Category.assoc]
  have hsum : (ε • B+X)+(ε • B+X)=(X+X)+ε • (B+B) := by
    rw [smul_add]
    abel
  rw [hsum,hcorr]
  dsimp only at he
  change C₀+C₀-E₀-D=B+B at he
  have he' : E₀+(B+B)=C₀+C₀-D := by
    rw [← he]
    abel
  simpa only [smul_add,smul_sub] using congrArg (ε • ·) he'

end Novikov.AdditiveAdjoint.OddGluing
