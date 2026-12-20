module

public import Novikov.VanishingSuspension
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Novikov.Cut

variable {Y E : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace E]
  [NonUnitalRing E] [IsTopologicalRing E] [StarRing E] [ContinuousStar E]
  [Module ℂ E] [ContinuousSMul ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]

def onePointVanishingToC0 (a : onePointVanishing Y E) : C₀(Y,E) :=
  { toFun := fun x=>a.val (x:OnePoint Y)
    continuous_toFun := a.val.continuous.comp OnePoint.continuous_coe
    zero_at_infty' := by
      have h := (OnePoint.continuous_iff a.val).mp a.val.continuous |>.1
      rwa [coclosedCompact_eq_cocompact,a.property OnePoint.infty rfl] at h }

def c0ToOnePointVanishing (a : C₀(Y,E)) : onePointVanishing Y E :=
  ⟨OnePoint.continuousMapMk a.toContinuousMap 0 (by rw [coclosedCompact_eq_cocompact]; exact a.zero_at_infty'),
    by intro x hx; have h : x=OnePoint.infty := hx; subst x; rfl⟩

def onePointVanishingEquivC0 : onePointVanishing Y E ≃⋆ₐ[ℂ] C₀(Y,E) where
  toFun := onePointVanishingToC0
  invFun := c0ToOnePointVanishing
  left_inv a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    cases x using OnePoint.rec
    · exact (a.property _ rfl).symm
    · rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

end Novikov.Cut
