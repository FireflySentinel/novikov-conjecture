module

public import Novikov.ComponentPoincareSplit
public import Novikov.FiniteCategoryRationalSupport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.ProjectiveLFunctor Novikov.AdditiveAdjoint
open scoped Classical TensorProduct DirectSum

namespace Novikov

universe u v

theorem symmetricLClass_zero_of_chain {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C) {n : ℤ} (p : d.SymmetricPoincareComplex n)
    (hobj : ∀ i, 𝟙 (p.chain.X i)=0) : d.symmetricLClass p=0 := by
  have hchain : 𝟙 p.chain=0 := HomologicalComplex.hom_ext _ _ hobj
  have hhom {i j : ℤ} (a b : d.projectiveDualObj (p.chain.X i) ⟶ p.chain.X j) : a=b := by
    have hz (f : d.projectiveDualObj (p.chain.X i) ⟶ p.chain.X j) : f=0 := by
      rw [← Category.comp_id f,hobj,comp_zero]
    exact (hz a).trans (hz b).symm
  have hs : p.orthogonalSum d p p := by
    refine ⟨0,0,0,0,by simp [hchain],by simp [hchain],by simp,by simp,by simp [hchain],?_⟩
    have he : d.addSymmetricStructures (d.pushSymmetricStructure 0 p.structureData)
      (d.pushSymmetricStructure 0 p.structureData)=p.structureData := by
      apply symmetricStructure_eq
      · funext t
        exact hhom _ _
      · funext k t
        exact hhom _ _
    rw [he]
    exact d.structureHomotopic_refl _
  have h := d.symmetricLClass_sum p p p hs
  exact add_left_cancel (show d.symmetricLClass p+d.symmetricLClass p=d.symmetricLClass p+0 by rw [← h,add_zero])

section Components

variable {C : Type} [Category.{0} C] [Preadditive C] {I : Type} (κ : C → I)
    (hzero : ∀ {X Y : C}, κ X≠κ Y → ∀ f : X ⟶ Y, f=0) (d : AdditiveAdjoint C)

def componentInclusionAdjointMap (c : I) :
    AdjointMap (componentAdjoint κ d c).matrixAdjointData d.matrixAdjointData :=
  adjointMapFromFunctor (componentInclusionFunctor κ c) (componentAdjoint κ d c) d (fun _=>rfl)

def componentInclusionLMap (c : I) (n : ℤ) :
    (componentAdjoint κ d c).matrixAdjointData.ProjectiveSymmetricL n →+ d.matrixAdjointData.ProjectiveSymmetricL n :=
  ProjectiveLFunctor.projectiveSymmetricLMap (componentInclusionAdjointMap κ d c).duality n

def componentProjectionLMap (c : I) (n : ℤ) :
    d.matrixAdjointData.ProjectiveSymmetricL n →+ (componentAdjoint κ d c).matrixAdjointData.ProjectiveSymmetricL n :=
  ProjectiveLFunctor.projectiveSymmetricLMap (componentMatAdjointMap κ hzero d c).duality n

theorem componentInclusionProjection_class (c : I) (n : ℤ) (a : d.matrixAdjointData.ProjectiveSymmetricL n) :
    componentInclusionLMap κ d c n (componentProjectionLMap κ hzero d c n a)=
      ProjectiveLFunctor.projectiveSymmetricLMap (componentFullProjection κ hzero d c).duality n a :=
  (DFunLike.congr_fun (AdjointMap.projectiveSymmetricLMap_comp
    (componentMatAdjointMap κ hzero d c) (componentInclusionAdjointMap κ d c) n) a).symm

theorem componentProjectionLMap_cross {c e : I} (h : c≠e) (n : ℤ) :
    (componentProjectionLMap κ hzero d e n).comp (componentInclusionLMap κ d c n)=0 := by
  change (ProjectiveLFunctor.projectiveSymmetricLMap (componentMatAdjointMap κ hzero d e).duality n).comp
    (ProjectiveLFunctor.projectiveSymmetricLMap (componentInclusionAdjointMap κ d c).duality n)=0
  rw [← AdjointMap.projectiveSymmetricLMap_comp]
  apply (componentAdjoint κ d c).matrixAdjointData.symmetricLClass_hom_ext
  intro p
  rw [ProjectiveLFunctor.projectiveSymmetricLMap_class,AddMonoidHom.zero_apply]
  apply symmetricLClass_zero_of_chain
  intro i
  apply Karoubi.hom_ext
  apply Mat_.hom_ext
  intro j k
  have hc : κ (((p.chain.X i).X.X j.val).obj) = c := ((p.chain.X i).X.X j.val).property
  have he : κ (((p.chain.X i).X.X j.val).obj) = e := j.property
  exact (h (hc.symm.trans he)).elim

end Components
end Novikov
