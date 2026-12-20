module

public import Novikov.FiniteProjectiveSupport
public import Novikov.ProjectiveLComplexPeriodicity
public import Novikov.LZeroCancellation
public import Novikov.LOneCancellation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

abbrev finiteStageTransition {s t : Finset C} (h : s ⊆ t) : finiteFullSubcategory s ⥤ finiteFullSubcategory t :=
  ObjectProperty.ιOfLE (show finiteObjectProperty s ≤ finiteObjectProperty t from fun _ hx => h hx)

instance finiteStageTransition_additive {s t : Finset C} (h : s ⊆ t) : (finiteStageTransition h).Additive where
  map_add := by intros; rfl

def finiteStageLMap {s t : Finset C} (h : s ⊆ t) (n : ℤ) :
    (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n →+
      (finiteFullAdjoint d t).matrixAdjointData.ProjectiveSymmetricL n :=
  projectiveSymmetricLMap (finiteStageTransition h) (finiteFullAdjoint d s) (finiteFullAdjoint d t) (fun _ => rfl) n

abbrev finiteStageAmbientLMap (s : Finset C) (n : ℤ) :
    (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n →+ d.matrixAdjointData.ProjectiveSymmetricL n :=
  projectiveSymmetricLMap (finiteStageInclusion s) (finiteFullAdjoint d s) d (fun _ => rfl) n

set_option backward.isDefEq.respectTransparency false in
theorem finiteStageAmbientLMap_eq_generic (s : Finset C) (n : ℤ) : finiteStageAmbientLMap d s n =
    ProjectiveLFunctor.projectiveSymmetricLMap (finiteProjectiveDuality d s) n := by
  apply symmetricLClass_hom_ext
  intro p
  unfold finiteStageAmbientLMap
  rw [projectiveSymmetricLMap_class (finiteStageInclusion s) (finiteFullAdjoint d s) d (fun _ => rfl),
      ProjectiveLFunctor.projectiveSymmetricLMap_class (finiteProjectiveDuality d s)]
  apply symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.refl _,?_⟩
  change structureHomotopic d.matrixAdjointData
    (pushSymmetricStructure d.matrixAdjointData (𝟙 _) (ProjectiveLFunctor.mapSymmetricStructure (finiteProjectiveDuality d s) p.structureData)) _
  rw [pushSymmetricStructure_id]
  exact structureHomotopic_refl _ _

theorem finiteStageLMap_compAmbient {s t : Finset C} (h : s ⊆ t) (n : ℤ) :
    (finiteStageAmbientLMap d t n).comp (finiteStageLMap d h n)=finiteStageAmbientLMap d s n := by
  exact (projectiveSymmetricLMap_comp (finiteFullAdjoint d s) (finiteStageTransition h) (finiteStageInclusion t)
    (finiteFullAdjoint d t) d (fun _ => rfl) (fun _ => rfl) n).symm

theorem finiteStageLMap_comp {s t r : Finset C} (h : s ⊆ t) (k : t ⊆ r) (n : ℤ) :
    (finiteStageLMap d k n).comp (finiteStageLMap d h n)=finiteStageLMap d (h.trans k) n := by
  exact (projectiveSymmetricLMap_comp (finiteFullAdjoint d s) (finiteStageTransition h) (finiteStageTransition k)
    (finiteFullAdjoint d t) (finiteFullAdjoint d r) (fun _ => rfl) (fun _ => rfl) n).symm

end Novikov

namespace Novikov.AdditiveAdjoint

universe w z

variable {C : Type w} [Category.{z} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))

include H in
theorem StrictZeroComplex.class_surjective (x : ProjectiveSymmetricL d 0) :
    ∃ p : StrictZeroComplex d, symmetricLClass d p.complex=x := by
  let q := QuotientAddGroup.mk' (symmetricLRelations d 0)
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (symmetricLRelations d 0) x
  change ∃ p : StrictZeroComplex d, symmetricLClass d p.complex=q y
  induction y using FreeAbelianGroup.induction_on with
  | zero =>
    obtain ⟨P,hP⟩ := StrictZeroComplex.geometricallyZero_zero d
    exact ⟨StrictZeroComplex.zero d,by rw [map_zero,← hP]; exact symmetricLClass_poincarePair_zero d P⟩
  | of p => exact ⟨StrictZeroComplex.strictify d H p,StrictZeroComplex.strictify_class d H p⟩
  | neg y ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨P,hP⟩ := StrictZeroComplex.geometricallyZero_sum_dual d H p
    refine ⟨StrictZeroComplex.dual d p,?_⟩
    have h := symmetricLClass_poincarePair_zero d P
    rw [hP,symmetricLClass_sum d _ _ _ (StrictZeroComplex.sum_orthogonal d p (StrictZeroComplex.dual d p)),hp] at h
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right h
  | add x y hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨r,hr⟩ := hy
    exact ⟨StrictZeroComplex.sum d p r,by rw [symmetricLClass_sum d _ _ _ (StrictZeroComplex.sum_orthogonal d p r),hp,hr,map_add]⟩

include H in
theorem StrictOddComplex.class_surjective (x : ProjectiveSymmetricL d 1) :
    ∃ p : StrictOddComplex d, symmetricLClass d p.complex=x := by
  let q := QuotientAddGroup.mk' (symmetricLRelations d 1)
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (symmetricLRelations d 1) x
  change ∃ p : StrictOddComplex d, symmetricLClass d p.complex=q y
  induction y using FreeAbelianGroup.induction_on with
  | zero =>
    obtain ⟨P,hP⟩ := StrictOddComplex.geometricallyZero_zero d
    exact ⟨StrictOddComplex.zero d,by rw [map_zero,← hP]; exact symmetricLClass_oddPoincarePair_zero d P⟩
  | of p => exact ⟨StrictOddComplex.strictify d H p,StrictOddComplex.strictify_class d H p⟩
  | neg y ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨P,hP⟩ := StrictOddComplex.geometricallyZero_sum_dual d H p
    refine ⟨StrictOddComplex.dual d p,?_⟩
    have h := symmetricLClass_oddPoincarePair_zero d P
    rw [hP,symmetricLClass_sum d _ _ _ (StrictOddComplex.sum_orthogonal d p (StrictOddComplex.dual d p)),hp] at h
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right h
  | add x y hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨r,hr⟩ := hy
    exact ⟨StrictOddComplex.sum d p r,by rw [symmetricLClass_sum d _ _ _ (StrictOddComplex.sum_orthogonal d p r),hp,hr,map_add]⟩

end Novikov.AdditiveAdjoint
