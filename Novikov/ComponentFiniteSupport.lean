module

public import Novikov.ComponentReturn
public import Novikov.FiniteStageCornerNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.ProjectiveLFunctor Novikov.AdditiveAdjoint
open scoped Classical TensorProduct DirectSum

namespace Novikov

variable {C : Type} [Category.{0} C] [Preadditive C] {I : Type} (κ : C → I)
    (hzero : ∀ {X Y : C}, κ X≠κ Y → ∀ f : X ⟶ Y, f=0) (d : AdditiveAdjoint C)

def componentPredicate (c : I) (X : C) : Bool := decide (κ X=c)

include hzero in
theorem componentPredicate_zero (c : I) {X Y : C} (h : componentPredicate κ c X≠componentPredicate κ c Y)
    (f : X ⟶ Y) : f=0 :=
  hzero (fun he=>h (by simp [componentPredicate,he])) f

def componentSelectedFunctor (c : I) : ComponentCategory (componentPredicate κ c) true ⥤ ComponentCategory κ c where
  obj X := ⟨X.obj,of_decide_eq_true X.property⟩
  map f := ObjectProperty.homMk f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance componentSelectedFunctor_additive (c : I) : (componentSelectedFunctor κ c).Additive where
  map_add := by intros; rfl

def componentSelectedMap (c : I) :
    AdjointMap (componentAdjoint (componentPredicate κ c) d true).matrixAdjointData
      (componentAdjoint κ d c).matrixAdjointData :=
  adjointMapFromFunctor (componentSelectedFunctor κ c) (componentAdjoint (componentPredicate κ c) d true)
    (componentAdjoint κ d c) (fun _=>rfl)

theorem componentSelectedMap_comp (c : I) :
    ((componentMatAdjointMap (componentPredicate κ c) (componentPredicate_zero κ hzero c) d true).comp
      (componentSelectedMap κ d c)).comp (componentInclusionAdjointMap κ d c)=
      componentFullProjection (componentPredicate κ c) (componentPredicate_zero κ hzero c) d true := by
  apply adjointMap_eq_of_fields
  · rfl
  · intro X Y f
    exact heq_of_eq rfl

theorem componentSelectedClass (c : I) {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    ∃ b : (componentAdjoint κ d c).matrixAdjointData.ProjectiveSymmetricL n,
      componentInclusionLMap κ d c n b=
        d.matrixAdjointData.symmetricLClass
          (componentPoincareComplex (componentPredicate κ c) (componentPredicate_zero κ hzero c) d true p) := by
  let A := componentMatAdjointMap (componentPredicate κ c) (componentPredicate_zero κ hzero c) d true
  let B := componentSelectedMap κ d c
  let E := componentInclusionAdjointMap κ d c
  let a := d.matrixAdjointData.symmetricLClass p
  refine ⟨ProjectiveLFunctor.projectiveSymmetricLMap B.duality n
    (ProjectiveLFunctor.projectiveSymmetricLMap A.duality n a),?_⟩
  change ProjectiveLFunctor.projectiveSymmetricLMap E.duality n
      (ProjectiveLFunctor.projectiveSymmetricLMap B.duality n (ProjectiveLFunctor.projectiveSymmetricLMap A.duality n a))=_
  rw [← AddMonoidHom.comp_apply (ProjectiveLFunctor.projectiveSymmetricLMap B.duality n),
    ← AdjointMap.projectiveSymmetricLMap_comp,← AddMonoidHom.comp_apply,
    ← AdjointMap.projectiveSymmetricLMap_comp,componentSelectedMap_comp κ hzero d c]
  exact ProjectiveLFunctor.projectiveSymmetricLMap_class _ p

def componentSupport (F : Finset I) {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) : Prop :=
  ∀ i : ℤ, IsZero (p.chain.X i) ∨ ∀ j : (p.chain.X i).X.ι, κ ((p.chain.X i).X.X j)∈F

theorem componentSupport_finite {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    ∃ F : Finset I, componentSupport κ d F p := by
  obtain ⟨a,b,h⟩ := p.bounded
  let F := (Finset.Icc a b).biUnion (fun i => Finset.univ.image (fun j : (p.chain.X i).X.ι=>κ ((p.chain.X i).X.X j)))
  refine ⟨F,?_⟩
  intro i
  by_cases hi : i∈Finset.Icc a b
  · exact Or.inr (fun j=>Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
  · exact Or.inl (h i (by simp only [Finset.mem_Icc] at hi; omega))

theorem componentSupport_empty_class_zero {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n)
    (h : componentSupport κ d ∅ p) : d.matrixAdjointData.symmetricLClass p=0 := by
  apply symmetricLClass_zero_of_chain
  intro i
  rcases h i with hi|hi
  · exact (IsZero.iff_id_eq_zero _).mp hi
  · apply Karoubi.hom_ext
    apply Mat_.hom_ext
    intro j k
    exact (Finset.notMem_empty _ (hi j)).elim

theorem componentSupport_complement {F : Finset I} (c : I) {n : ℤ}
    (p : d.matrixAdjointData.SymmetricPoincareComplex n) (h : componentSupport κ d (insert c F) p) :
    componentSupport κ d F
      (componentPoincareComplex (componentPredicate κ c) (componentPredicate_zero κ hzero c) d false p) := by
  intro i
  rcases h i with hi|hi
  · left
    let M := componentFullProjection (componentPredicate κ c) (componentPredicate_zero κ hzero c) d false
    change IsZero (M.projectiveFunctor.obj (p.chain.X i))
    rw [IsZero.iff_id_eq_zero,← M.projectiveFunctor.map_id,(IsZero.iff_id_eq_zero _).mp hi,M.projectiveFunctor.map_zero]
  · right
    intro j
    have hj := hi j.val
    have hn : κ ((p.chain.X i).X.X j.val)≠c := by simpa [componentPredicate] using j.property
    exact (Finset.mem_insert.mp hj).resolve_left hn

abbrev ComponentLGroup (n : ℤ) (c : I) := (componentAdjoint κ d c).matrixAdjointData.ProjectiveSymmetricL n

def componentDirectSumLMap (n : ℤ) :
    (⨁ c, ComponentLGroup κ d n c) →ₗ[ℤ] d.matrixAdjointData.ProjectiveSymmetricL n :=
  DirectSum.toModule ℤ I _ (fun c => (componentInclusionLMap κ d c n).toIntLinearMap)

theorem componentDirectSumLMap_lof [dec : DecidableEq I] (n : ℤ) (i : I) (a : ComponentLGroup κ d n i) :
    componentDirectSumLMap κ d n (DirectSum.lof ℤ I (ComponentLGroup κ d n) i a) =
      componentInclusionLMap κ d i n a := by
  have e : dec = fun i j => Classical.propDecidable (i = j) := Subsingleton.elim _ _
  subst dec
  rw [componentDirectSumLMap, DirectSum.toModule_lof]
  rfl

include hzero in
theorem componentDirectSumLMap_class_range {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n)
    (F : Finset I) (h : componentSupport κ d F p) :
    d.matrixAdjointData.symmetricLClass p∈(componentDirectSumLMap κ d n).range := by
  induction F using Finset.induction_on generalizing p with
  | empty =>
    rw [componentSupport_empty_class_zero κ d p h]
    exact (componentDirectSumLMap κ d n).range.zero_mem
  | @insert c F hc ih =>
    let T := componentPoincareComplex (componentPredicate κ c) (componentPredicate_zero κ hzero c) d true p
    let B := componentPoincareComplex (componentPredicate κ c) (componentPredicate_zero κ hzero c) d false p
    have hs : d.matrixAdjointData.symmetricLClass p=
        d.matrixAdjointData.symmetricLClass T+d.matrixAdjointData.symmetricLClass B :=
      componentPoincareLClass_split (componentPredicate κ c) (componentPredicate_zero κ hzero c) d p
    obtain ⟨a,ha⟩ := componentSelectedClass κ hzero d c p
    have hT : d.matrixAdjointData.symmetricLClass T∈(componentDirectSumLMap κ d n).range :=
      ⟨DirectSum.lof ℤ I (ComponentLGroup κ d n) c a,
        by rw [componentDirectSumLMap_lof]; exact ha⟩
    have hB : d.matrixAdjointData.symmetricLClass B∈(componentDirectSumLMap κ d n).range :=
      ih B (componentSupport_complement κ hzero d c p h)
    rw [hs]
    exact (componentDirectSumLMap κ d n).range.add_mem hT hB

include hzero in
theorem componentDirectSumLMap_surjective (n : ℤ) :
    Function.Surjective (componentDirectSumLMap κ d n) := by
  intro a
  let q := QuotientAddGroup.mk' (d.matrixAdjointData.symmetricLRelations n)
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (d.matrixAdjointData.symmetricLRelations n) a
  change q z∈(componentDirectSumLMap κ d n).range
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact (componentDirectSumLMap κ d n).range.zero_mem
  | of p =>
    obtain ⟨F,hF⟩ := componentSupport_finite κ d p
    exact componentDirectSumLMap_class_range κ hzero d p F hF
  | neg z hz => rw [map_neg]; exact (componentDirectSumLMap κ d n).range.neg_mem hz
  | add a b ha hb => rw [map_add]; exact (componentDirectSumLMap κ d n).range.add_mem ha hb

theorem componentDirectSumLMap_component (n : ℤ) (i : I) :
    (componentProjectionLMap κ hzero d i n).toIntLinearMap.comp (componentDirectSumLMap κ d n)=
      DirectSum.component ℤ I (ComponentLGroup κ d n) i := by
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro a
  change componentProjectionLMap κ hzero d i n
    (DirectSum.toModule ℤ I _ _ (DirectSum.lof ℤ I (ComponentLGroup κ d n) j a))=
      DirectSum.component ℤ I (ComponentLGroup κ d n) i (DirectSum.lof ℤ I (ComponentLGroup κ d n) j a)
  rw [DirectSum.toModule_lof]
  by_cases h : j=i
  · subst j
    rw [DirectSum.component.lof_self]
    exact DFunLike.congr_fun (componentProjectionLMap_same κ hzero d i n) a
  · rw [DirectSum.component.of, dite_eq_right h]
    exact DFunLike.congr_fun (componentProjectionLMap_cross κ hzero d h n) a

include hzero in
theorem componentDirectSumLMap_injective (n : ℤ) :
    Function.Injective (componentDirectSumLMap κ d n) := by
  intro a b h
  apply DirectSum.ext_component ℤ
  intro i
  rw [← DFunLike.congr_fun (componentDirectSumLMap_component κ hzero d n i) a,
    ← DFunLike.congr_fun (componentDirectSumLMap_component κ hzero d n i) b]
  exact congrArg (componentProjectionLMap κ hzero d i n) h

def componentDirectSumLEquiv (n : ℤ) : (⨁ c, ComponentLGroup κ d n c) ≃ₗ[ℤ]
    d.matrixAdjointData.ProjectiveSymmetricL n :=
  LinearEquiv.ofBijective (componentDirectSumLMap κ d n)
    ⟨componentDirectSumLMap_injective κ hzero d n,componentDirectSumLMap_surjective κ hzero d n⟩

end Novikov
