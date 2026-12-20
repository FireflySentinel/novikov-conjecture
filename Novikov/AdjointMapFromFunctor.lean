module

public import Novikov.ProjectiveAdjointMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive

namespace Novikov.ProjectiveLFunctor

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
  (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f)=d'.adj (F.obj X) (F.obj Y) (F.map f))

def adjointMapFromFunctor : AdjointMap d.matrixAdjointData d'.matrixAdjointData where
  obj := F.mapMat_.obj
  map := { toFun := F.mapMat_.map, map_zero' := F.mapMat_.map_zero _ _, map_add' := fun _ _ => F.mapMat_.map_add }
  map_comp := F.mapMat_.map_comp
  map_adj f := by
    apply Mat_.hom_ext
    intro i j
    exact h (f j i)

set_option backward.isDefEq.respectTransparency false in
theorem adjointMapFromFunctor_LMap (n : ℤ) :
    projectiveSymmetricLMap (adjointMapFromFunctor F d d' h).duality n=Novikov.projectiveSymmetricLMap F d d' h n := by
  apply d.matrixAdjointData.symmetricLClass_hom_ext
  intro p
  rw [projectiveSymmetricLMap_class,Novikov.projectiveSymmetricLMap_class]
  apply d'.matrixAdjointData.symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.refl _,?_⟩
  change d'.matrixAdjointData.structureHomotopic (d'.matrixAdjointData.pushSymmetricStructure (𝟙 _) _) _
  rw [pushSymmetricStructure_id]
  have hmap {P Q : Karoubi (Mat_ C)} (b : d.matrixAdjointData.projectiveDualObj P ⟶ Q) :
      mapProjectivePairing (adjointMapFromFunctor F d d' h).duality b=Novikov.mapProjectivePairing F d d' h b := by
    apply Karoubi.hom_ext
    rw [Novikov.mapProjectivePairing_f]
    change (((adjointMapFromFunctor F d d' h).projectiveDualIso _).inv ≫
      (adjointMapFromFunctor F d d' h).projectiveFunctor.map b).f=_
    rw [AdjointMap.projectiveDualIso_pairing_f]
    rfl
  have he : mapSymmetricStructure (adjointMapFromFunctor F d d' h).duality p.structureData =
      Novikov.mapSymmetricStructure F d d' h p.structureData := by
    apply symmetricStructure_eq
    · funext t
      exact hmap (p.structureData.leading t)
    · funext k t
      exact hmap (p.structureData.higher k t)
  change d'.matrixAdjointData.structureHomotopic
    (mapSymmetricStructure (adjointMapFromFunctor F d d' h).duality p.structureData)
    (Novikov.mapSymmetricStructure F d d' h p.structureData)
  rw [he]
  exact d'.matrixAdjointData.structureHomotopic_refl _

end Novikov.ProjectiveLFunctor
