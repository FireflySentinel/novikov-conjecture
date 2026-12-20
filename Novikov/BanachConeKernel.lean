module

public import Novikov.BanachConePathLift

@[expose] public section

noncomputable section

open Set
open scoped Classical unitInterval

namespace Novikov.Banach

open LTheory

variable {K C D : Type*}
  [NonUnitalNormedRing K] [NormedSpace ℂ K] [IsScalarTower ℂ K K] [SMulCommClass ℂ K K] [StarRing K] [ContinuousStar K] [StarModule ℂ K]
  [NonUnitalNormedRing C] [NormedSpace ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarRing C] [ContinuousStar C] [StarModule ℂ C]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [ContinuousStar D] [StarModule ℂ D]
  (j : K →⋆ₙₐ[ℂ] C) (p : C →⋆ₙₐ[ℂ] D) (hp : Continuous p)
  (hz : ∀ k, p (j k)=0)

def coneKernelProjectionFunction (x : MappingCone j) : C(I,D) :=
  ⟨fun t => p (x.val.2.val t),hp.comp x.val.2.val.continuous⟩

omit [IsScalarTower ℂ K K] [SMulCommClass ℂ K K] [ContinuousStar K] [StarModule ℂ K]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [ContinuousStar D] [StarModule ℂ D] in
include hz in
theorem coneKernelProjectionFunction_at_zero (x : MappingCone j) : coneKernelProjectionFunction j p hp x 0=0 := by
  change p (x.val.2.val 0)=0
  exact (congrArg p x.property).symm.trans (hz x.val.1)

omit [IsScalarTower ℂ K K] [SMulCommClass ℂ K K] [ContinuousStar K] [StarModule ℂ K]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [ContinuousStar D] [StarModule ℂ D] in
theorem coneKernelProjectionFunction_at_one (x : MappingCone j) : coneKernelProjectionFunction j p hp x 1=0 := by
  change p (x.val.2.val 1)=0
  exact (congrArg p (pathCone_at_one x.val.2)).trans (map_zero p)

omit [IsScalarTower ℂ K K] [SMulCommClass ℂ K K] [ContinuousStar K] [StarModule ℂ K]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [ContinuousStar D] [StarModule ℂ D] in
include hz in
theorem coneKernelProjectionFunction_boundary (x : MappingCone j) (t : I) (ht : t∈({0,1}:Set I)) :
    coneKernelProjectionFunction j p hp x t=0 := by
  rcases Set.mem_insert_iff.mp ht with h|h
  · exact (congrArg (coneKernelProjectionFunction j p hp x) h).trans (coneKernelProjectionFunction_at_zero j p hp hz x)
  · exact (congrArg (coneKernelProjectionFunction j p hp x) (Set.mem_singleton_iff.mp h)).trans
      (coneKernelProjectionFunction_at_one j p hp x)

def coneKernelProjection : MappingCone j →⋆ₙₐ[ℂ] PathSuspension D where
  toFun a := ⟨coneKernelProjectionFunction j p hp a,coneKernelProjectionFunction_boundary j p hp hz a⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => map_zero p)
  map_add' a b := Subtype.ext (ContinuousMap.ext fun t => map_add p (a.val.2.val t) (b.val.2.val t))
  map_mul' a b := Subtype.ext (ContinuousMap.ext fun t => map_mul p (a.val.2.val t) (b.val.2.val t))
  map_smul' r a := Subtype.ext (ContinuousMap.ext fun t => map_smul p r (a.val.2.val t))
  map_star' a := Subtype.ext (ContinuousMap.ext fun t => map_star p (a.val.2.val t))

def coneKernelPathHom (hj : Continuous j) : PathCone K →⋆ₙₐ[ℂ] nonUnitalKernel (A:=MappingCone j) (D:=PathSuspension D) (coneKernelProjection j p hp hz) :=
  kernelLift (C:=PathCone K) (D:=MappingCone j) (E:=PathSuspension D) (coneKernelProjection j p hp hz) (mappingConePathLift j hj)
    (fun v => Subtype.ext (ContinuousMap.ext fun t => hz (v.val t)))

omit [IsScalarTower ℂ K K] [SMulCommClass ℂ K K] [ContinuousStar K] [StarModule ℂ K] in

theorem coneKernelPath_mem (x : nonUnitalKernel (A:=MappingCone j) (D:=PathSuspension D) (coneKernelProjection j p hp hz)) (t : I) :
    p (x.val.val.2.val t)=0 := congrArg (fun v : PathSuspension D => v.val t) x.property

variable (e : K ≃⋆ₐ[ℂ] nonUnitalKernel p) (he : ∀ x, (e x).val=j x) (hi : Continuous e.symm)

def coneKernelInverse (x : nonUnitalKernel (A:=MappingCone j) (D:=PathSuspension D) (coneKernelProjection j p hp hz)) : PathCone K :=
  ⟨⟨fun t => e.symm ⟨x.val.val.2.val t,coneKernelPath_mem j p hp hz x t⟩,
    hi.comp (x.val.val.2.val.continuous.subtype_mk _)⟩,fun t ht => by
      have hx : (⟨x.val.val.2.val t,coneKernelPath_mem j p hp hz x t⟩ : nonUnitalKernel p)=0 :=
        Subtype.ext ((congrArg x.val.val.2.val (Set.mem_singleton_iff.mp ht)).trans (pathCone_at_one x.val.val.2))
      exact (congrArg e.symm hx).trans (map_zero e.symm)⟩

include he hi in
theorem coneKernel_left_inv (hj : Continuous j) (v : PathCone K) :
    coneKernelInverse j p hp hz e hi (coneKernelPathHom j p hp hz hj v)=v := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change e.symm ⟨j (v.val t),hz (v.val t)⟩=v.val t
  have h : (⟨j (v.val t),hz (v.val t)⟩ : nonUnitalKernel p)=e (v.val t) := Subtype.ext (he _).symm
  rw [h,StarAlgEquiv.symm_apply_apply]

include he hi in
theorem coneKernel_right_inv (hj : Continuous j) (x : nonUnitalKernel (A:=MappingCone j) (D:=PathSuspension D) (coneKernelProjection j p hp hz)) :
    coneKernelPathHom j p hp hz hj (coneKernelInverse j p hp hz e hi x)=x := by
  let w (t : I) : nonUnitalKernel p := ⟨x.val.val.2.val t,coneKernelPath_mem j p hp hz x t⟩
  have hw (t : I) : j (e.symm (w t))=x.val.val.2.val t :=
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply (w t)))
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change e.symm (w 0)=x.val.val.1
    apply e.injective
    change e (e.symm (w 0))=e x.val.val.1
    rw [StarAlgEquiv.apply_symm_apply]
    apply Subtype.ext
    exact x.val.property.symm.trans (he _).symm
  · apply Subtype.ext
    apply ContinuousMap.ext
    exact hw

def coneKernelEquiv (hj : Continuous j) : PathCone K ≃⋆ₐ[ℂ] nonUnitalKernel (A:=MappingCone j) (D:=PathSuspension D) (coneKernelProjection j p hp hz) :=
  starAlgEquivOfInverse (coneKernelPathHom j p hp hz hj) (coneKernelInverse j p hp hz e hi)
    (coneKernel_left_inv j p hp hz e he hi hj) (coneKernel_right_inv j p hp hz e he hi hj)

end Novikov.Banach
