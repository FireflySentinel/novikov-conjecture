module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Filter Topology
open scoped ZeroAtInfty

namespace Novikov.KK

section Postcomposition

variable {T E D : Type*} [TopologicalSpace T]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [StarRing D] [ContinuousStar D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]

def postcomposeC0 (f : E →⋆ₙₐ[ℂ] D) (hf : Continuous f) : C₀(T,E) →⋆ₙₐ[ℂ] C₀(T,D) where
  toFun a :=
    { toFun := fun x => f (a x)
      continuous_toFun := hf.comp a.continuous
      zero_at_infty' := (show Tendsto f (𝓝 0) (𝓝 0) by
        simpa only [map_zero] using hf.tendsto (0 : E)).comp a.zero_at_infty' }
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero f
  map_add' a b := ZeroAtInftyContinuousMap.ext fun x => map_add f (a x) (b x)
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun x => map_mul f (a x) (b x)
  map_smul' c a := ZeroAtInftyContinuousMap.ext fun x => map_smul f c (a x)
  map_star' a := ZeroAtInftyContinuousMap.ext fun x => map_star f (a x)

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] in
@[simp] theorem postcomposeC0_apply (f : E →⋆ₙₐ[ℂ] D) (hf : Continuous f)
    (a : C₀(T,E)) (x : T) : postcomposeC0 f hf a x = f (a x) := rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] in
theorem postcomposeC0_norm_le (f : E →⋆ₙₐ[ℂ] D) (hf : Continuous f)
    (hb : ∀ a, ‖f a‖ ≤ ‖a‖) (a : C₀(T,E)) : ‖postcomposeC0 f hf a‖ ≤ ‖a‖ :=
  (BoundedContinuousFunction.norm_le (f := (postcomposeC0 f hf a).toBCF) (norm_nonneg _)).mpr
    fun x => (hb (a x)).trans (a.toBCF.norm_coe_le_norm x)

omit [ContinuousStar E] [ContinuousStar D]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] in
theorem continuous_of_norm_le (f : E →⋆ₙₐ[ℂ] D) (hb : ∀ a, ‖f a‖ ≤ ‖a‖) : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 fun a => (hb a).trans_eq (one_mul _).symm

end Postcomposition

end Novikov.KK
