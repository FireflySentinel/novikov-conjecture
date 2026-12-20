module

public import Novikov.BanachPathCircle
public import Novikov.LFormationCircleSuspension
public import Novikov.C0Postcomposition

@[expose] public section

noncomputable section

open Set Topology
open scoped Classical ZeroAtInfty unitInterval

namespace Novikov.Banach

open Novikov.BottIndex

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]

def basedCircleOnePointEquiv : BasedCircle (A:=A) ≃⋆ₐ[ℂ] Novikov.Cut.onePointVanishing ℝ A where
  toFun a := ⟨a.val.comp ⟨realLoopCompactification,realLoopCompactification.continuous⟩,by
    intro x hx
    obtain rfl : x=OnePoint.infty := hx
    change a.val (realLoopCompactification OnePoint.infty)=0
    rw [realLoopCompactification_infty]
    exact a.property⟩
  invFun a := ⟨a.val.comp ⟨realLoopCompactification.symm,realLoopCompactification.symm.continuous⟩,by
    change a.val (realLoopCompactification.symm 0)=0
    rw [realLoopCompactification_symm_zero]
    exact a.property _ rfl⟩
  left_inv a := Subtype.ext (ContinuousMap.ext fun t => congrArg a.val (realLoopCompactification.apply_symm_apply t))
  right_inv a := Subtype.ext (ContinuousMap.ext fun t => congrArg a.val (realLoopCompactification.symm_apply_apply t))
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def pathSuspensionC0Equiv : PathSuspension A ≃⋆ₐ[ℂ] C₀(ℝ,A) :=
  pathSuspensionCircleEquiv.trans (basedCircleOnePointEquiv.trans Novikov.Cut.onePointVanishingEquivC0)

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]

theorem pathSuspensionC0Equiv_natural (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) (v : PathSuspension A) :
    pathSuspensionC0Equiv (pathBoundaryMap {0,1} f hf v)=Novikov.KK.postcomposeC0 f hf (pathSuspensionC0Equiv v) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  simp only [pathSuspensionC0Equiv, StarAlgEquiv.trans_apply]
  change pathSuspensionLiftCircle (pathBoundaryMap {0,1} f hf v)
      (realLoopCompactification (x:OnePoint ℝ))=
    f (pathSuspensionLiftCircle v (realLoopCompactification (x:OnePoint ℝ)))
  obtain ⟨t,ht⟩ := intervalToCircle_surjective (realLoopCompactification (x:OnePoint ℝ))
  rw [← ht,pathSuspensionLiftCircle_apply,pathSuspensionLiftCircle_apply]
  rfl

end Novikov.Banach
