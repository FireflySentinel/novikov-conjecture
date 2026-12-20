module

public import Novikov.ProjectiveFullLift
public import Novikov.SemisimpleProjectiveComplex
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint Novikov.ProjectiveLFunctor
open scoped Classical ZeroObject

namespace Novikov

section LiftChain

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]

def liftChainOfComponents (X : ChainComplex D ℤ) (Y : ℤ → C) (e : ∀ i, F.obj (Y i) ≅ X.X i) : ChainComplex C ℤ where
  X := Y
  d i j := F.preimage ((e i).hom≫X.d i j≫(e j).inv)
  shape i j h := by
    apply F.map_injective
    rw [F.map_preimage,F.map_zero,X.shape i j h,zero_comp,comp_zero]
  d_comp_d' i j k _ _ := by
    apply F.map_injective
    rw [F.map_comp,F.map_preimage,F.map_preimage,F.map_zero]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    rw [← Category.assoc (X.d i j),X.d_comp_d,zero_comp,comp_zero]

def mapLiftChainOfComponentsIso (X : ChainComplex D ℤ) (Y : ℤ → C) (e : ∀ i, F.obj (Y i) ≅ X.X i) :
    (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (liftChainOfComponents F X Y e) ≅ X := by
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro i j _
  change (e i).hom≫X.d i j=F.map (F.preimage ((e i).hom≫X.d i j≫(e j).inv))≫(e j).hom
  rw [F.map_preimage]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

end LiftChain

section FiniteSupport

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

abbrev finiteObjectProperty (s : Finset C) : ObjectProperty C := fun x => x ∈ s

abbrev finiteFullSubcategory (s : Finset C) := (finiteObjectProperty s).FullSubcategory

def finiteFullAdjoint (s : Finset C) : AdditiveAdjoint (finiteFullSubcategory s) where
  adj X Y := {
    toFun f := ObjectProperty.homMk (d.adj X.obj Y.obj f.hom)
    map_zero' := ObjectProperty.hom_ext _ (map_zero _)
    map_add' f g := ObjectProperty.hom_ext _ (map_add _ f.hom g.hom) }
  adj_id X := ObjectProperty.hom_ext _ (d.adj_id X.obj)
  adj_comp f g := ObjectProperty.hom_ext _ (d.adj_comp f.hom g.hom)
  adj_adj f := ObjectProperty.hom_ext _ (d.adj_adj f.hom)

abbrev finiteStageInclusion (s : Finset C) : finiteFullSubcategory s ⥤ C := (finiteObjectProperty s).ι

abbrev finiteProjectiveInclusion (s : Finset C) := completedProjectiveFunctor (finiteStageInclusion s)

instance finiteProjectiveInclusion_faithful (s : Finset C) : (finiteProjectiveInclusion s).Faithful :=
  inferInstanceAs (((functorExtension₂ _ _).obj (finiteStageInclusion s).mapMat_).Faithful)

instance finiteProjectiveInclusion_full (s : Finset C) : (finiteProjectiveInclusion s).Full :=
  inferInstanceAs (((functorExtension₂ _ _).obj (finiteStageInclusion s).mapMat_).Full)

def finiteProjectiveDuality (s : Finset C) :
    DualityCompatibility (finiteProjectiveInclusion s) (finiteFullAdjoint d s).matrixAdjointData d.matrixAdjointData where
  dualIso := Novikov.projectiveDualMapIso (finiteStageInclusion s) (finiteFullAdjoint d s) d (fun _ => rfl)
  dual_natural := Novikov.projectiveDualMapIso_natural (finiteStageInclusion s) (finiteFullAdjoint d s) d (fun _ => rfl)
  pairing_transpose := Novikov.mapProjectivePairing_transpose (finiteStageInclusion s) (finiteFullAdjoint d s) d (fun _ => rfl)

def projectiveObjectSupport (P : Karoubi (Mat_ C)) : Finset C := Finset.univ.image P.X.X

def projectiveChainObjectSupport (X : ProjectiveChain (C:=Mat_ C)) (l r : ℤ) : Finset C :=
  (Finset.Icc l r).biUnion (fun i => projectiveObjectSupport (X.X i))

theorem projectiveObjectSupport_mem (X : ProjectiveChain (C:=Mat_ C)) (l r i : ℤ)
    (h : l ≤ i ∧ i ≤ r) (j : (X.X i).X.ι) : (X.X i).X.X j ∈ projectiveChainObjectSupport X l r :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_Icc.mpr h,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
def liftSupportedProjective (s : Finset C) (P : Karoubi (Mat_ C)) (h : ∀ j, P.X.X j ∈ s) :
    Karoubi (Mat_ (finiteFullSubcategory s)) := by
  let Q : Mat_ (finiteFullSubcategory s) := ⟨P.X.ι,fun j => ⟨P.X.X j,h j⟩⟩
  let q : Q ⟶ Q := fun i j => ObjectProperty.homMk (P.p i j)
  let F := (finiteStageInclusion s).mapMat_
  have hq : F.map q=P.p := rfl
  refine ⟨Q,q,?_⟩
  apply F.map_injective
  rw [F.map_comp,hq]
  exact P.idem

theorem mappedSupportedProjective (s : Finset C) (P : Karoubi (Mat_ C)) (h : ∀ j, P.X.X j ∈ s) :
    (finiteProjectiveInclusion s).obj (liftSupportedProjective s P h)=P := by
  cases P
  rfl

def liftBoundedChainObjects (X : ProjectiveChain (C:=Mat_ C)) (l r : ℤ)
    (s : Finset C) (h : projectiveChainObjectSupport X l r ⊆ s) (i : ℤ) : Karoubi (Mat_ (finiteFullSubcategory s)) :=
  if hi : l ≤ i ∧ i ≤ r then liftSupportedProjective s (X.X i) (fun j => h (projectiveObjectSupport_mem X l r i hi j)) else 0

def liftBoundedChainComponentIso (X : ProjectiveChain (C:=Mat_ C)) (l r : ℤ)
    (hb : ∀ i, i < l ∨ r < i → IsZero (X.X i)) (s : Finset C)
    (h : projectiveChainObjectSupport X l r ⊆ s) (i : ℤ) :
    (finiteProjectiveInclusion s).obj (liftBoundedChainObjects X l r s h i) ≅ X.X i := by
  unfold liftBoundedChainObjects
  split_ifs with hi
  · exact eqToIso (mappedSupportedProjective s _ _)
  · have hzero : IsZero ((finiteProjectiveInclusion s).obj (0 : Karoubi (Mat_ (finiteFullSubcategory s)))) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      rw [← CategoryTheory.Functor.map_id, (IsZero.iff_id_eq_zero _).mp (isZero_zero _),CategoryTheory.Functor.map_zero]
    exact hzero.iso (hb i (by omega))

def liftBoundedChain (X : ProjectiveChain (C:=Mat_ C)) (l r : ℤ)
    (hb : ∀ i, i < l ∨ r < i → IsZero (X.X i)) (s : Finset C) (h : projectiveChainObjectSupport X l r ⊆ s) :
    ProjectiveChain (C:=Mat_ (finiteFullSubcategory s)) :=
  liftChainOfComponents (finiteProjectiveInclusion s) X (liftBoundedChainObjects X l r s h)
    (liftBoundedChainComponentIso X l r hb s h)

def mappedLiftBoundedChainIso (X : ProjectiveChain (C:=Mat_ C)) (l r : ℤ)
    (hb : ∀ i, i < l ∨ r < i → IsZero (X.X i)) (s : Finset C) (h : projectiveChainObjectSupport X l r ⊆ s) :
    (ProjectiveLFunctor.projectiveChainMapFunctor (finiteProjectiveInclusion s)).obj (liftBoundedChain X l r hb s h) ≅ X :=
  mapLiftChainOfComponentsIso (finiteProjectiveInclusion s) X _ _

theorem boundedChain_of_iso {V : Type*} [Category.{v} V] [Preadditive V]
    {X Y : ChainComplex V ℤ} (e : X ≅ Y) (l r : ℤ) (h : ∀ i, i < l ∨ r < i → IsZero (X.X i))
    (i : ℤ) (hi : i < l ∨ r < i) : IsZero (Y.X i) :=
  (h i hi).of_iso (HomologicalComplex.Hom.isoApp e i).symm

set_option backward.isDefEq.respectTransparency false in
theorem finiteStageLClass_lift {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) (l r : ℤ)
    (hb : ∀ i, i < l ∨ r < i → IsZero (p.chain.X i)) (s : Finset C)
    (h : projectiveChainObjectSupport p.chain l r ⊆ s) :
    ∃ q : (finiteFullAdjoint d s).matrixAdjointData.SymmetricPoincareComplex n,
      ProjectiveLFunctor.projectiveSymmetricLMap (finiteProjectiveDuality d s) n
        ((finiteFullAdjoint d s).matrixAdjointData.symmetricLClass q)=d.matrixAdjointData.symmetricLClass p := by
  let F := finiteProjectiveInclusion s
  let H := finiteProjectiveDuality d s
  let X := liftBoundedChain p.chain l r hb s h
  let e := mappedLiftBoundedChainIso p.chain l r hb s h
  have hX : boundedProjectiveChain ((ProjectiveLFunctor.projectiveChainMapFunctor F).obj X) :=
    ⟨l,r,fun i hi => boundedChain_of_iso e.symm l r hb i hi⟩
  let p' := pushPoincareComplex d.matrixAdjointData p (HomotopyEquiv.ofIso e.symm) hX
  let e' : HomotopyEquiv (projectiveDualChain d.matrixAdjointData n p'.chain) p'.chain :=
    ⟨p'.structureData.chainMap d.matrixAdjointData,p'.homotopyInverse,p'.formInv,p'.invForm⟩
  let q := liftPoincareComplex H p'.structureData e' rfl hX
  have hs : (ProjectiveLFunctor.mapSymmetricPoincareComplex H q).structureData=p'.structureData :=
    mappedLiftPoincareComplex_structure H _ _ _ _
  have he : (ProjectiveLFunctor.mapSymmetricPoincareComplex H q).equivalent d.matrixAdjointData p' := by
    refine ⟨HomotopyEquiv.refl _,?_⟩
    change structureHomotopic d.matrixAdjointData (pushSymmetricStructure d.matrixAdjointData (𝟙 _) _) _
    rw [pushSymmetricStructure_id,hs]
    exact structureHomotopic_refl _ _
  refine ⟨q,?_⟩
  rw [ProjectiveLFunctor.projectiveSymmetricLMap_class]
  exact (d.matrixAdjointData.symmetricLClass_equivalent _ _ he).trans
    (d.matrixAdjointData.symmetricLClass_equivalent _ _ (pushPoincareComplex_equivalent d.matrixAdjointData p
      (HomotopyEquiv.ofIso e.symm) hX)).symm

theorem exists_finiteStageLClass_lift {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    ∃ (s : Finset C) (q : (finiteFullAdjoint d s).matrixAdjointData.SymmetricPoincareComplex n),
      ProjectiveLFunctor.projectiveSymmetricLMap (finiteProjectiveDuality d s) n
        ((finiteFullAdjoint d s).matrixAdjointData.symmetricLClass q)=d.matrixAdjointData.symmetricLClass p := by
  obtain ⟨l,r,hb⟩ := p.bounded
  obtain ⟨q,hq⟩ := finiteStageLClass_lift d p l r hb (projectiveChainObjectSupport p.chain l r) (fun _ h => h)
  exact ⟨_,q,hq⟩

theorem finiteStageL_lift (n : ℤ) (x : d.matrixAdjointData.ProjectiveSymmetricL n) :
    ∃ s : Finset C, ∀ t : Finset C, s ⊆ t → ∃ y : (finiteFullAdjoint d t).matrixAdjointData.ProjectiveSymmetricL n,
      ProjectiveLFunctor.projectiveSymmetricLMap (finiteProjectiveDuality d t) n y=x := by
  let q := QuotientAddGroup.mk' (d.matrixAdjointData.symmetricLRelations n)
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (d.matrixAdjointData.symmetricLRelations n) x
  change ∃ s : Finset C, ∀ t : Finset C, s ⊆ t → ∃ y,
      ProjectiveLFunctor.projectiveSymmetricLMap (finiteProjectiveDuality d t) n y=q z
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨∅,fun t _ => ⟨0,(map_zero _).trans (map_zero q).symm⟩⟩
  | of p =>
    obtain ⟨l,r,hb⟩ := p.bounded
    refine ⟨projectiveChainObjectSupport p.chain l r,fun t h => ?_⟩
    obtain ⟨P,hP⟩ := finiteStageLClass_lift d p l r hb t h
    exact ⟨_,hP⟩
  | neg x ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s,fun t ht => ?_⟩
    obtain ⟨y,hy⟩ := hs t ht
    exact ⟨-y,by rw [map_neg,hy,map_neg]⟩
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s∪t,fun u hu => ?_⟩
    obtain ⟨a,ha⟩ := hs u (Finset.subset_union_left.trans hu)
    obtain ⟨b,hb⟩ := ht u (Finset.subset_union_right.trans hu)
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩

end FiniteSupport

end Novikov
