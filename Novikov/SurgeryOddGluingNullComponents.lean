module

public import Novikov.SurgeryOddGluingLefschetz
public import Novikov.SurgeryOddGluingCorrection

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
  (hs : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
  (H : ProjectiveHomUniqueHalf (C:=C))

abbrev gluingCorrectingHomotopy :=
  liftHomotopyComponents (gluingMidpointSection f H) (gluingQuotientNullHomotopy d f s p r hs)

abbrev gluingNullCorrection :=
  nullCorrection (gluingMidpointSection f H) (gluingQuotientNullHomotopy d f s p r hs)

set_option backward.isDefEq.respectTransparency false in
theorem gluingCorrectingHomotopy_double (i k : ℤ) (hik : (ComplexShape.down ℤ).Rel k i) :
    gluingCorrectingHomotopy d f s p r hs H i k + gluingCorrectingHomotopy d f s p r hs H i k =
      projectiveAdjoint d (inlX (gluingArrow f) ((2-i)-1) (2-i)
        (by change (2-i)-1+1=2-i; omega))≫
      r.leading ⟨((2-i)-1,i),by dsimp; omega⟩≫
      ((gluingBoundaryPositive W Y).f i+(gluingBoundaryNegative W Y).f i)≫inlX f i k hik := by
  have h : k=i+1 := hik.symm
  subst k
  let a := gluingArrow f
  let g := gluingQuotientNullHomotopy d f s p r hs
  let σ := gluingMidpointSection f H
  change g.hom i (i+1)≫σ (i+1)+g.hom i (i+1)≫σ (i+1)=_
  rw [← comp_add,gluingQuotientNullHomotopy_component]
  have hσ : σ (i+1)+σ (i+1) =
    ((gluingBoundaryPositive W Y).f ((i+1)-1)+(gluingBoundaryNegative W Y).f ((i+1)-1))≫
      inlX f ((i+1)-1) (i+1) (by change i+1-1+1=i+1; omega) :=
    halfAddEquiv_double (H _ _) _
  rw [hσ]
  unfold oddConeDualRetract
  simp only [Category.assoc]
  have hd₁ : (dualDegreeOfShiftComponent d 1 Y i).hom≫(r.chainMap d).f i =
      r.leading ⟨((2-i)-1,i),by dsimp; omega⟩ := by
    have e : (2-i)-1=1-i := by omega
    change eqToHom (congrArg (fun k => projectiveDualObj d (Y.X k)) e)≫
      r.leading ⟨(1-i,i),by dsimp; omega⟩=_
    exact (gradedPairing_entry_cast d r.leading _ _ e).symm
  rw [← Category.assoc (dualDegreeOfShiftComponent d 1 Y i).hom,hd₁]
  have hL (j : ℤ) (e : i=j) (hij : (ComplexShape.down ℤ).Rel (i+1) j) :
    eqToHom (congrArg Y.X e)≫
      (((gluingBoundaryPositive W Y).f j+(gluingBoundaryNegative W Y).f j)≫inlX f j (i+1) hij) =
      ((gluingBoundaryPositive W Y).f i+(gluingBoundaryNegative W Y).f i)≫inlX f i (i+1) rfl := by
    subst j
    rw [eqToHom_refl,Category.id_comp]
  rw [hL ((i+1)-1) (by omega) (by change i+1-1+1=i+1; omega)]

set_option backward.isDefEq.respectTransparency false in
theorem gluingNullCorrection_double (i j k : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) (hki : (ComplexShape.down ℤ).Rel k i) :
    (gluingNullCorrection d f s p r hs H).f i+(gluingNullCorrection d f s p r hs H).f i =
      (projectiveDualChain d 2 (gluedInterior f)).d i j≫
        (gluingCorrectingHomotopy d f s p r hs H j i+gluingCorrectingHomotopy d f s p r hs H j i)+
      (gluingCorrectingHomotopy d f s p r hs H i k+gluingCorrectingHomotopy d f s p r hs H i k)≫
        (homotopyCofiber f).d k i := by
  change dNext i (gluingCorrectingHomotopy d f s p r hs H)+prevD i (gluingCorrectingHomotopy d f s p r hs H)+
    (dNext i (gluingCorrectingHomotopy d f s p r hs H)+prevD i (gluingCorrectingHomotopy d f s p r hs H))=_
  rw [dNext_eq _ hij,prevD_eq _ hki,comp_add,add_comp,add_add_add_comm]

end Novikov.AdditiveAdjoint.OddGluing
