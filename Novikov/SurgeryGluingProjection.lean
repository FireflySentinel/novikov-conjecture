module

public import Novikov.SurgeryGluingForm
public import Novikov.SurgeryLefschetzEquivalence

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
  (s : RelativeSymmetricStructure d f 1) (p : SymmetricStructure d W 0) (r : SymmetricStructure d Y 0)

theorem gluingPositive_projection (W Y : ProjectiveChain (C:=C)) :
    gluingBoundaryPositive W Y≫gluingBoundaryProjection W Y=𝟙 _ := by
  unfold gluingBoundaryPositive gluingBoundaryProjection cylinderBoundaryInclusion
  rw [Category.assoc,binaryChainInr_snd_assoc,binaryChainInl_desc]

set_option backward.isDefEq.respectTransparency false in
theorem gluingBoundaryPairing_project
    (hs : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
    (q : GradingIndex 0) :
    projectiveAdjoint d (f.f q.val.1)≫s.boundaryStructure.leading q≫(gluingBoundaryProjection W Y).f q.val.2 =
      projectiveAdjoint d ((gluingArrow f).f q.val.1)≫r.leading q := by
  let w := gluingBoundaryExternal W Y
  let l := gluingBoundaryPositive W Y
  let r₀ := gluingBoundaryNegative W Y
  let e := gluingBoundaryProjection W Y
  have hw : w.f q.val.2≫e.f q.val.2=0 :=
    congrArg (fun g => HomologicalComplex.Hom.f g q.val.2) (gluingBoundaryExternal_projection W Y)
  have hu : l.f q.val.2≫e.f q.val.2=𝟙 _ :=
    congrArg (fun g => HomologicalComplex.Hom.f g q.val.2) (gluingPositive_projection W Y)
  have hv : r₀.f q.val.2≫e.f q.val.2=𝟙 _ :=
    congrArg (fun g => HomologicalComplex.Hom.f g q.val.2) (gluingSection_projection W Y)
  rw [hs]
  change projectiveAdjoint d (f.f q.val.1)≫
    ((projectiveAdjoint d (w.f q.val.1)≫p.leading q≫w.f q.val.2)+
      (projectiveAdjoint d (l.f q.val.1)≫r.leading q≫l.f q.val.2)-
      (projectiveAdjoint d (r₀.f q.val.1)≫r.leading q≫r₀.f q.val.2))≫e.f q.val.2 = _
  simp only [Preadditive.sub_comp,add_comp,Category.assoc,hw,hu,hv,comp_zero,zero_add,Category.comp_id]
  rw [comp_sub,← Category.assoc (projectiveAdjoint d (f.f q.val.1)),
    ← Category.assoc (projectiveAdjoint d (f.f q.val.1)),← sub_comp,
    ← projectiveAdjoint_comp,← projectiveAdjoint_comp]
  have hd := map_sub (projectiveAdjointHom d (Y.X q.val.1) (A.X q.val.1))
    (l.f q.val.1≫f.f q.val.1) (r₀.f q.val.1≫f.f q.val.1)
  change projectiveAdjoint d (l.f q.val.1≫f.f q.val.1-r₀.f q.val.1≫f.f q.val.1) =
    projectiveAdjoint d (l.f q.val.1≫f.f q.val.1)-
      projectiveAdjoint d (r₀.f q.val.1≫f.f q.val.1) at hd
  rw [← hd,← sub_comp]
  have he := congrArg (fun g => HomologicalComplex.Hom.f g q.val.1)
    (gluingBoundaryShared_difference W Y)
  change (gluingBoundaryShared W Y).f q.val.1 = l.f q.val.1-r₀.f q.val.1 at he
  rw [← he]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem gluingOldLefschetz_projection
    (hs : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading) :
    relativeStructureChainMap d s≫gluedCofiberProjection f =
      projectiveDualChainMap d 1 (gluingArrow f)≫(dualOneShiftIso d Y).hom≫
        degreeShiftUpMap (r.chainMap d) := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := 1-i
  have ha : a+j=0 := by dsimp [a,j]; omega
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  change s.relativeComponent d i≫(fstX f i j hij≫(gluingBoundaryProjection W Y).f j) =
    projectiveAdjoint d ((gluingArrow f).f a)≫(dualOneShiftComponent d Y i).hom≫(r.chainMap d).f j
  rw [← Category.assoc (s.relativeComponent d i),relativeComponent_fst_rel d s i j hij,zsmul_comp]
  change orientationSign (a+1) • ((projectiveAdjoint d (f.f a)≫s.boundaryStructure.leading ⟨(a,j),ha⟩)≫
       (gluingBoundaryProjection W Y).f j) = _
  rw [Category.assoc,gluingBoundaryPairing_project d f s p r hs ⟨(a,j),ha⟩]
  change orientationSign (a+1) • (projectiveAdjoint d ((gluingArrow f).f a)≫r.leading ⟨(a,j),ha⟩) =
    projectiveAdjoint d ((gluingArrow f).f a)≫
      (((orientationSign (a+1) • 𝟙 _)≫eqToHom (congrArg (fun k => projectiveDualObj d (Y.X k))
        (show a=0-j by dsimp [a,j]; omega)))≫r.leading ⟨(0-j,j),by dsimp; omega⟩)
  simp only [Category.assoc,zsmul_comp,comp_zsmul]
  have hp (k k' : ℤ) (hk : k+j=0) (hk' : k'+j=0) (e : k=k') :
      r.leading ⟨(k,j),hk⟩ =
        eqToHom (congrArg (fun n => projectiveDualObj d (Y.X n)) e)≫r.leading ⟨(k',j),hk'⟩ := by
    subst k'
    rw [eqToHom_refl,Category.id_comp]
  rw [← hp a (0-j) ha _ (by dsimp [a,j]; omega)]
  exact congrArg (fun z => orientationSign (a+1) • (projectiveAdjoint d ((gluingArrow f).f a)≫z))
    (Category.id_comp (r.leading ⟨(a,j),ha⟩)).symm

end Novikov.AdditiveAdjoint
