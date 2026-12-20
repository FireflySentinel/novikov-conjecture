module

public import Novikov.BanachPuppeProjection

@[expose] public section

noncomputable section

open Set
open scoped Classical unitInterval Topology

namespace Novikov.Banach

open LTheory

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]
  (f : A →⋆ₙₐ[ℂ] B)

def rotationConeSection (hf : Continuous f) : PathSuspension A →⋆ₙₐ[ℂ] RotationCone f where
  toFun a := ⟨(pathBoundaryMap {0,1} f hf a,⟨⟨rotationConeSectionPath f hf a,rotationConeSectionPath_continuous f hf a⟩,
    fun s hs => by
      obtain rfl : s=1 := Set.mem_singleton_iff.mp hs
      apply Subtype.ext
      apply Prod.ext
      · exact pathSuspension_at_one a
      · apply Subtype.ext
        apply ContinuousMap.ext
        intro t
        change f (a.val (pathShift 1 t))=0
        rw [pathShift_one,pathSuspension_at_one,map_zero]⟩),by
    change suspensionConeInclusion f (pathBoundaryMap {0,1} f hf a)=rotationConeSectionPath f hf a 0
    apply Subtype.ext
    apply Prod.ext
    · exact (pathSuspension_at_zero a).symm
    · apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change f (a.val t)=f (a.val (pathShift 0 t))
      rw [pathShift_zero]⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_zero _
    · apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Subtype.ext (ContinuousMap.ext fun s => map_zero f)
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_add _ _ _
    · apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Subtype.ext (ContinuousMap.ext fun s => map_add f _ _)
  map_mul' a b := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_mul _ _ _
    · apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Subtype.ext (ContinuousMap.ext fun s => map_mul f _ _)
  map_smul' r a := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_smul _ _ _
    · apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Subtype.ext (ContinuousMap.ext fun s => map_smul f _ _)
  map_star' a := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_star _ _
    · apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Subtype.ext (ContinuousMap.ext fun s => map_star f _)

theorem rotationConeProjection_section (hf : Continuous f) (a : PathSuspension A) :
    rotationConeProjection f (rotationConeSection f hf a)=a := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  rfl

theorem rotationConeFirst_section (hf : Continuous f) (a : PathSuspension A) :
    mappingConeFirst (suspensionConeInclusion f) (rotationConeSection f hf a)=pathBoundaryMap {0,1} f hf a := rfl

end Novikov.Banach
