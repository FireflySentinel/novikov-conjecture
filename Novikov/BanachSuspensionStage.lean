module

public import Novikov.BanachDensity
public import Novikov.C0Postcomposition

@[expose] public section

noncomputable section

open Set Filter
open scoped ZeroAtInfty Topology

namespace Novikov.Banach

open Novikov.KK

variable {Y E : Type*} [TopologicalSpace Y]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]

local instance stageContinuousStar (S : NonUnitalStarSubalgebra ℂ E) : ContinuousStar S :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

def suspensionStageInclusion (S : NonUnitalStarSubalgebra ℂ E) : S →⋆ₙₐ[ℂ] E :=
  NonUnitalStarSubalgebraClass.subtype S

def suspensionStageEquiv (S : NonUnitalStarSubalgebra ℂ E) : C₀(Y,S) ≃⋆ₐ[ℂ] suspensionStage (Y:=Y) S where
  toFun a := ⟨postcomposeC0 (suspensionStageInclusion S) continuous_subtype_val a,fun y => (a y).property⟩
  invFun a := {
    toFun := fun y => ⟨a.val y,a.property y⟩
    continuous_toFun := a.val.continuous.subtype_mk _
    zero_at_infty' := by
      apply tendsto_subtype_rng.mpr
      exact a.val.zero_at_infty' }
  left_inv _ := ZeroAtInftyContinuousMap.ext (fun _ => Subtype.ext rfl)
  right_inv _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_star' _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)

variable {I : Type*} (S : I → NonUnitalStarSubalgebra ℂ E)

omit [ContinuousStar E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] in
theorem nonUnitalStageTransition_continuous {i j : I} (h : S i≤S j) :
    Continuous (nonUnitalStageTransition S h) :=
  continuous_subtype_val.subtype_mk _

end Novikov.Banach
