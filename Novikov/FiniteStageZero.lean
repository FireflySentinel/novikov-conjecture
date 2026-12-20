module

public import Novikov.FiniteStageNull

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℂ C] (d : AdditiveAdjoint C)

omit [CategoryTheory.Linear ℂ C] in
theorem finiteAmbientComplexMap_strict {s : Finset C} {n : ℤ}
    (p : (finiteFullAdjoint d s).matrixAdjointData.SymmetricPoincareComplex n)
    (h : gradedTranspose _ p.chain n p.structureData.leading=p.structureData.leading)
    (hz : ∀ j, p.structureData.higher j=0) :
    gradedTranspose d.matrixAdjointData (finiteAmbientComplexMap d p).chain n (finiteAmbientComplexMap d p).structureData.leading =
      (finiteAmbientComplexMap d p).structureData.leading ∧
      ∀ j, (finiteAmbientComplexMap d p).structureData.higher j=0 := by
  let F := finiteStageInclusion s
  let d₀ := finiteFullAdjoint d s
  let hd {X Y : finiteFullSubcategory s} (f : X ⟶ Y) : F.map (d₀.adj X Y f)=d.adj (F.obj X) (F.obj Y) (F.map f) := rfl
  constructor
  · change gradedTranspose d.matrixAdjointData _ n (mapGradedPairing F d₀ d hd p.chain n p.structureData.leading)=_
    rw [← mapGradedPairing_transpose,h]
    rfl
  · intro j
    change mapGradedPairing F d₀ d hd p.chain _ (p.structureData.higher j)=0
    rw [hz,map_zero]

theorem finiteStageZero_zero {s : Finset C}
    (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL 0)
    (hx : finiteStageAmbientLMap d s 0 x=0) :
    ∃ (t : Finset C) (h : s ⊆ t), finiteStageLMap d h 0 x=0 := by
  let d₀ := (finiteFullAdjoint d s).matrixAdjointData
  let H₀ := karoubiComplexUniqueHalf (C:=Mat_ (finiteFullSubcategory s))
  obtain ⟨p,rfl⟩ := StrictZeroComplex.class_surjective d₀ H₀ x
  obtain ⟨hp,hq⟩ := finiteAmbientComplexMap_strict d p.complex p.transpose p.higher_zero
  let P : StrictZeroComplex d.matrixAdjointData := ⟨finiteAmbientComplexMap d p.complex,hp,hq⟩
  have hP : symmetricLClass d.matrixAdjointData P.complex=0 := by
    change symmetricLClass d.matrixAdjointData (finiteAmbientComplexMap d p.complex)=0
    exact (projectiveSymmetricLMap_class (finiteStageInclusion s) (finiteFullAdjoint d s) d (fun _ => rfl) p.complex).symm.trans hx
  have hN := StrictZeroComplex.actual_nullCobordant_of_symmetricLClass_zero d.matrixAdjointData
    (karoubiComplexUniqueHalf (C:=Mat_ C)) P hP
  exact finiteStageNull_lift (n:=1) d p.complex hN

theorem finiteStageZero_one {s : Finset C}
    (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL 1)
    (hx : finiteStageAmbientLMap d s 1 x=0) :
    ∃ (t : Finset C) (h : s ⊆ t), finiteStageLMap d h 1 x=0 := by
  let d₀ := (finiteFullAdjoint d s).matrixAdjointData
  let H₀ := karoubiComplexUniqueHalf (C:=Mat_ (finiteFullSubcategory s))
  obtain ⟨p,rfl⟩ := StrictOddComplex.class_surjective d₀ H₀ x
  obtain ⟨hp,hq⟩ := finiteAmbientComplexMap_strict d p.complex p.transpose p.higher_zero
  let P : StrictOddComplex d.matrixAdjointData := ⟨finiteAmbientComplexMap d p.complex,hp,hq⟩
  have hP : symmetricLClass d.matrixAdjointData P.complex=0 := by
    change symmetricLClass d.matrixAdjointData (finiteAmbientComplexMap d p.complex)=0
    exact (projectiveSymmetricLMap_class (finiteStageInclusion s) (finiteFullAdjoint d s) d (fun _ => rfl) p.complex).symm.trans hx
  have hN := StrictOddComplex.actual_nullCobordant_of_symmetricLClass_zero d.matrixAdjointData
    (karoubiComplexUniqueHalf (C:=Mat_ C)) P hP
  exact finiteStageNull_lift (n:=2) d p.complex hN

end Novikov
