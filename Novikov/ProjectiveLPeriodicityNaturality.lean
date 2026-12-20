module

public import Novikov.ProjectiveLPeriodicity
public import Novikov.InducedSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) =
      d'.adj (F.obj X) (F.obj Y) (F.map f))

set_option backward.isDefEq.respectTransparency false in
theorem mapEvenShiftPoincare_equivalent {n : ℤ}
    (p : d.matrixAdjointData.SymmetricPoincareComplex n)
    (k : ℤ) (hk : Even k) :
    (mapSymmetricPoincareComplex F d d' h (d.matrixAdjointData.evenShiftPoincare p k hk)).equivalent
      d'.matrixAdjointData
      (d'.matrixAdjointData.evenShiftPoincare (mapSymmetricPoincareComplex F d d' h p) k hk) := by
  let a := mapSymmetricPoincareComplex F d d' h (d.matrixAdjointData.evenShiftPoincare p k hk)
  let b := d'.matrixAdjointData.evenShiftPoincare (mapSymmetricPoincareComplex F d d' h p) k hk
  change a.equivalent d'.matrixAdjointData b
  have he : a.chain=b.chain := rfl
  refine ⟨HomotopyEquiv.ofIso (eqToIso he),?_⟩
  have hs : a.structureData = he.symm ▸ b.structureData := by
    apply AdditiveAdjoint.symmetricStructure_ext'
    · rfl
    · rfl
  change d'.matrixAdjointData.structureHomotopic
    (d'.matrixAdjointData.pushSymmetricStructure (eqToHom he) a.structureData) b.structureData
  cases he
  rw [eqToHom_refl,pushSymmetricStructure_id]
  rw [hs]
  exact AdditiveAdjoint.structureHomotopic_refl _ _

theorem evenShiftLMap_natural (n k : ℤ) (hk : Even k) :
    (projectiveSymmetricLMap F d d' h (n+2*k)).comp (d.matrixAdjointData.evenShiftLMap n k hk) =
      (d'.matrixAdjointData.evenShiftLMap n k hk).comp (projectiveSymmetricLMap F d d' h n) := by
  apply AdditiveAdjoint.symmetricLClass_hom_ext
  intro p
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AdditiveAdjoint.evenShiftLMap_class,projectiveSymmetricLMap_class,
    projectiveSymmetricLMap_class,AdditiveAdjoint.evenShiftLMap_class]
  exact AdditiveAdjoint.symmetricLClass_equivalent _ _ _ (mapEvenShiftPoincare_equivalent F d d' h p k hk)

theorem projectiveLPeriodicityFour_natural (n : ℤ) :
    (projectiveSymmetricLMap F d d' h (n+4)).comp
      (d.matrixAdjointData.projectiveLPeriodicityFour n).toAddMonoidHom =
      (d'.matrixAdjointData.projectiveLPeriodicityFour n).toAddMonoidHom.comp
        (projectiveSymmetricLMap F d d' h n) := by
  exact evenShiftLMap_natural F d d' h n 2 (by decide)

end Novikov
