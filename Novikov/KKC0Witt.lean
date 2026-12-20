module

public import Novikov.KKC0Inverse
public import Novikov.SpectralWitt
public import Novikov.ReducedWittContinuity

@[expose] public section

noncomputable section

open Bost Filter Topology Set WithLp Bost.Analytic
open scoped ZeroAtInfty Classical TensorProduct

namespace Novikov.KK

variable {G A Y : Type*} [Group G] [NonUnitalCStarAlgebra A]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

local notation "P" => CrossedProduct (c0Action (X:=Y) α)
local notation "F" => CrossedProduct α
local notation "Q" => C₀(Y,F)
local notation "U" => Bost.Analytic.BanachUnitization ℂ P
local notation "V" => Bost.Analytic.BanachUnitization ℂ Q

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem crossedC0Comparison_norm_le (a : P) : ‖crossedC0Comparison α a‖≤‖a‖ := by
  apply (BoundedContinuousFunction.norm_le (f:=(crossedC0Comparison α a).toBCF) (norm_nonneg a)).mpr
  intro t
  change ‖crossedC0Eval α t a‖≤‖a‖
  rw [CrossedProduct.norm_eq_tsum,CrossedProduct.norm_eq_tsum]
  exact (crossedC0Eval α t a).summable_norm.tsum_le_tsum
    (fun g=>c0Eval_norm_le t (a g)) a.summable_norm

def crossedC0Unitized : U →ₐ[ℂ] V :=
  unitizedComparison (crossedC0Comparison (X:=Y) α).toNonUnitalAlgHom

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem crossedC0Unitized_continuous : Continuous (crossedC0Unitized (Y:=Y) α) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun a=>
    (norm_unitizedComparison_le _ (crossedC0Comparison_norm_le α) a).trans_eq (one_mul _).symm

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem crossedC0Unitized_dense : DenseRange (crossedC0Unitized (Y:=Y) α) :=
  denseRange_unitizedComparison _ (crossedC0Comparison_dense α)

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem crossedC0Unitized_injective : Function.Injective (crossedC0Unitized (Y:=Y) α) := by
  intro a b h
  have he := congrArg ofLp h
  rw [crossedC0Unitized,unitizedComparison_apply,unitizedComparison_apply] at he
  apply ofLp_injective 1
  apply Unitization.ext
  · exact congrArg (fun z : Unitization ℂ Q=>z.fst) he
  · exact crossedC0Comparison_injective α (congrArg (fun z : Unitization ℂ Q=>z.snd) he)

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem crossedC0Unitized_star (a : U) : crossedC0Unitized α (star a)=star (crossedC0Unitized α a) := by
  apply ofLp_injective 1
  simp only [crossedC0Unitized,Cut.unitizationStar_apply,unitizedComparison_apply]
  apply Unitization.ext
  · rfl
  · exact map_star (crossedC0Comparison α) (ofLp a).snd

def crossedC0UnitizedRationalWittEquiv : RationalWitt U ≃+ RationalWitt V :=
  spectralRationalWittEquiv (crossedC0Unitized α)
    (crossedC0Unitized_continuous α) (crossedC0Unitized_dense α) (crossedC0Comparison_inverseClosed α)
    (crossedC0Unitized_injective α) (crossedC0Unitized_star α)

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem crossedC0OrdinaryUnitizationMap :
    unitizationStarMap (crossedC0Comparison (X:=Y) α) =
      (banachUnitizationEquiv (A:=Q)).toNonUnitalStarRingHom.comp
        ((spectralStarMap (crossedC0Unitized α) (crossedC0Unitized_star α)).comp
          (banachUnitizationEquiv (A:=P)).symm.toNonUnitalStarRingHom) := by
  apply NonUnitalStarRingHom.ext
  intro a
  change Unitization.starMap (crossedC0Comparison α) a=ofLp (crossedC0Unitized α (toLp 1 a))
  rw [crossedC0Unitized,unitizedComparison_apply]
  induction a using Unitization.ind with
  | inl_add_inr c a =>
    rw [map_add,Unitization.starMap_inl,Unitization.starMap_inr,Unitization.algebraMap_eq_inl]
    rfl

theorem crossedC0UnitizedRationalWitt_bijective :
    Function.Bijective (RationalWitt.map (spectralStarMap (crossedC0Unitized (Y:=Y) α)
      (crossedC0Unitized_star α))) := by
  let e := crossedC0UnitizedRationalWittEquiv (Y:=Y) α
  have he : (RationalWitt.map (spectralStarMap (crossedC0Unitized (Y:=Y) α) (crossedC0Unitized_star α)) :
      RationalWitt U→RationalWitt V)=e := by
    funext x
    exact (spectralRationalWittEquiv_apply (crossedC0Unitized α) (crossedC0Unitized_continuous α)
      (crossedC0Unitized_dense α) (crossedC0Comparison_inverseClosed α) (crossedC0Unitized_injective α)
      (crossedC0Unitized_star α) x).symm
  rw [he]
  exact e.bijective

theorem crossedC0OrdinaryRationalWitt_bijective :
    Function.Bijective (RationalWitt.map (unitizationStarMap (crossedC0Comparison (X:=Y) α))) := by
  rw [crossedC0OrdinaryUnitizationMap,RationalWitt.map_comp,RationalWitt.map_comp]
  have h := crossedC0UnitizedRationalWitt_bijective (Y:=Y) α
  exact (rationalWittEquiv (banachUnitizationEquiv (A:=Q))).bijective.comp
    (h.comp (rationalWittEquiv (banachUnitizationEquiv (A:=P)).symm).bijective)

def crossedC0ReducedWittEquiv : ReducedRationalWitt P ≃+ ReducedRationalWitt Q :=
  AddEquiv.ofBijective (reducedRationalWittMap (crossedC0Comparison α)) (by
    have hb := crossedC0OrdinaryRationalWitt_bijective (Y:=Y) α
    constructor
    · intro x y h
      apply Subtype.ext
      exact hb.injective (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := hb.surjective y.val
      have hzero : RationalWitt.map (augmentation P) x=0 := by
        rw [← augmentation_unitizationStarMap (crossedC0Comparison α),RationalWitt.map_comp,LinearMap.comp_apply,hx]
        exact LinearMap.mem_ker.mp y.property
      exact ⟨⟨x,LinearMap.mem_ker.mpr hzero⟩,Subtype.ext hx⟩)

end Novikov.KK
