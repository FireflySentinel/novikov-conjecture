module

public import Novikov.BanachConeKernel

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

def suspensionConeInclusion : PathSuspension B →⋆ₙₐ[ℂ] MappingCone f where
  toFun b := ⟨(0,⟨b.val,fun t ht => b.property t (by obtain rfl : t=1 := Set.mem_singleton_iff.mp ht; simp)⟩),by
    change f 0=b.val 0
    rw [map_zero,pathSuspension_at_zero]⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext (zero_add 0).symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (zero_mul 0).symm rfl)
  map_smul' r _ := Subtype.ext (Prod.ext (smul_zero r).symm rfl)
  map_star' _ := Subtype.ext (Prod.ext (star_zero _).symm rfl)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem suspensionConeInclusion_continuous : Continuous (suspensionConeInclusion f) := by
  apply Continuous.subtype_mk
  exact continuous_const.prodMk (continuous_subtype_val.subtype_mk _)

def suspensionConeKernelEquiv : PathSuspension B ≃⋆ₐ[ℂ] nonUnitalKernel (mappingConeFirst f) where
  toFun a := ⟨suspensionConeInclusion f a,rfl⟩
  invFun a := ⟨a.val.val.2.val,fun t ht => by
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · have h := a.val.property
      change f a.val.val.1=a.val.val.2.val 0 at h
      have ha : a.val.val.1=0 := a.property
      rw [ha,map_zero] at h
      exact h.symm
    · obtain rfl : t=1 := Set.mem_singleton_iff.mp ht
      exact pathCone_at_one a.val.val.2⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (Subtype.ext (Prod.ext a.property.symm (Subtype.ext rfl)))
  map_add' a b := Subtype.ext (map_add (suspensionConeInclusion f) a b)
  map_mul' a b := Subtype.ext (map_mul (suspensionConeInclusion f) a b)
  map_smul' r a := Subtype.ext (map_smul (suspensionConeInclusion f) r a)
  map_star' a := Subtype.ext (map_star (suspensionConeInclusion f) a)

abbrev RotationCone : NonUnitalStarSubalgebra ℂ (PathSuspension B × PathCone (MappingCone f)) :=
  MappingCone (A:=↥(PathSuspension B)) (B:=↥(MappingCone f)) (suspensionConeInclusion f)

abbrev rotationConeProjection :=
  coneKernelProjection (suspensionConeInclusion f) (mappingConeFirst f) (mappingConeFirst_continuous f)
    (fun _ => rfl)

@[simp] theorem pathShift_at_zero (s : I) : pathShift s 0=s := by
  apply Subtype.ext
  change s.val+(1-s.val)*0=s.val
  ring

def rotationConeSectionPath (hf : Continuous f) (a : PathSuspension A) (s : I) : MappingCone f :=
  ⟨(a.val s,⟨⟨fun t => f (a.val (pathShift s t)),
    hf.comp (a.val.continuous.comp (pathShift_continuous.comp (continuous_const.prodMk continuous_id)))⟩,
    fun t ht => by obtain rfl : t=1 := Set.mem_singleton_iff.mp ht; change f (a.val (pathShift s 1))=0; rw [pathShift_at_one,pathSuspension_at_one,map_zero]⟩),by
      change f (a.val s)=f (a.val (pathShift s 0))
      rw [pathShift_at_zero]⟩

theorem rotationConeSectionPath_continuous (hf : Continuous f) (a : PathSuspension A) : Continuous (rotationConeSectionPath f hf a) := by
  apply Continuous.subtype_mk
  refine a.val.continuous.prodMk ?_
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp (a.val.continuous.comp pathShift_continuous)

end Novikov.Banach
