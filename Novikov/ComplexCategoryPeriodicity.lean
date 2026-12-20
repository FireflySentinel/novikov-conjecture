module

public import Novikov.ProjectiveLComplexPeriodicity
public import Novikov.InducedSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

open AdditiveAdjoint

universe v u w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
  [CategoryTheory.Linear ℂ C] [CategoryTheory.Linear ℂ D] (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)

def complexCategoryImaginary (h : ∀ (P Q : C) (f : P ⟶ Q), d.adj P Q (Complex.I • f)=-(Complex.I • d.adj P Q f)) :
    d.matrixAdjointData.ProjectiveImaginary := by
  apply AdditiveAdjoint.projectiveImaginaryOfLinear
  intro P Q f
  apply Mat_.hom_ext
  intro i j
  exact h _ _ _

variable (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
  (hd : ∀ (P Q : C) (f : P ⟶ Q), d.adj P Q (Complex.I • f)=-(Complex.I • d.adj P Q f))
  (hd' : ∀ (P Q : D) (f : P ⟶ Q), d'.adj P Q (Complex.I • f)=-(Complex.I • d'.adj P Q f))
  (h : ∀ {P Q : C} (f : P ⟶ Q), F.map (d.adj P Q f)=d'.adj (F.obj P) (F.obj Q) (F.map f))

set_option backward.isDefEq.respectTransparency false in
theorem complexCategoryImaginary_mapPairing {X Y : Karoubi (Mat_ C)}
    (p : d.matrixAdjointData.projectiveDualObj X ⟶ Y) :
    mapProjectivePairing F d d' h ((complexCategoryImaginary d hd).mulI _ _ p) =
      (complexCategoryImaginary d' hd').mulI _ _ (mapProjectivePairing F d d' h p) := by
  apply Karoubi.hom_ext
  rw [mapProjectivePairing_f]
  have hp := mapProjectivePairing_f F d d' h p
  change F.mapMat_.map (Complex.I • p.f) = Complex.I • (mapProjectivePairing F d d' h p).f
  rw [hp]
  apply Mat_.hom_ext
  intro i j
  exact F.map_smul Complex.I (p.f i j)

set_option backward.isDefEq.respectTransparency false in
theorem mapComplexCategoryOddShift_equivalent {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n)
    (k : ℤ) (hk : Odd k) :
    (mapSymmetricPoincareComplex F d d' h (d.matrixAdjointData.oddShiftPoincare (complexCategoryImaginary d hd) p k hk)).equivalent
      d'.matrixAdjointData (d'.matrixAdjointData.oddShiftPoincare (complexCategoryImaginary d' hd')
        (mapSymmetricPoincareComplex F d d' h p) k hk) := by
  let a := mapSymmetricPoincareComplex F d d' h (d.matrixAdjointData.oddShiftPoincare (complexCategoryImaginary d hd) p k hk)
  let b := d'.matrixAdjointData.oddShiftPoincare (complexCategoryImaginary d' hd') (mapSymmetricPoincareComplex F d d' h p) k hk
  change a.equivalent d'.matrixAdjointData b
  have he : a.chain=b.chain := rfl
  refine ⟨HomotopyEquiv.ofIso (eqToIso he),?_⟩
  have hpair {r : ℤ} (q : d.matrixAdjointData.GradedPairing p.chain r) {i j : ℤ} (hij : i+j=r) :
      let M := mapProjectivePairingHom F d d' h (p.chain.X i) (p.chain.X j)
      M (orientationSign j • (complexCategoryImaginary d hd).mulI _ _ (q ⟨(i,j),hij⟩)) =
        orientationSign j • (complexCategoryImaginary d' hd').mulI _ _ (M (q ⟨(i,j),hij⟩)) := by
    intro M
    rw [map_zsmul]
    exact congrArg (orientationSign j • ·) (complexCategoryImaginary_mapPairing d d' F hd hd' h _)
  have hs : a.structureData=he.symm ▸ b.structureData := by
    apply symmetricStructure_ext'
    · funext t
      exact hpair p.structureData.leading (i:=t.val.1-k) (j:=t.val.2-k) (by have ht:=t.property; omega)
    · funext j t
      exact hpair (p.structureData.higher j) (i:=t.val.1-k) (j:=t.val.2-k) (by have ht:=t.property; omega)
  change d'.matrixAdjointData.structureHomotopic
    (d'.matrixAdjointData.pushSymmetricStructure (eqToHom he) a.structureData) b.structureData
  cases he
  rw [eqToHom_refl,pushSymmetricStructure_id,hs]
  exact structureHomotopic_refl _ _

theorem complexCategoryPeriodicity_natural (n : ℤ) :
    (projectiveSymmetricLMap F d d' h (n+2)).comp
      (d.matrixAdjointData.projectiveLPeriodicityTwo (complexCategoryImaginary d hd) n).toAddMonoidHom =
      (d'.matrixAdjointData.projectiveLPeriodicityTwo (complexCategoryImaginary d' hd') n).toAddMonoidHom.comp
        (projectiveSymmetricLMap F d d' h n) := by
  apply symmetricLClass_hom_ext
  intro p
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  change projectiveSymmetricLMap F d d' h (n+2)
    (oddShiftLMapTo d.matrixAdjointData (complexCategoryImaginary d hd) n (n+2) 1 (by decide) (by omega) _) =
      oddShiftLMapTo d'.matrixAdjointData (complexCategoryImaginary d' hd') n (n+2) 1 (by decide) (by omega)
        (projectiveSymmetricLMap F d d' h n _)
  rw [oddShiftLMapTo_class,projectiveSymmetricLMap_class,projectiveSymmetricLMap_class,oddShiftLMapTo_class]
  exact symmetricLClass_equivalent _ _ _ (mapComplexCategoryOddShift_equivalent d d' F hd hd' h p 1 (by decide))

end Novikov
