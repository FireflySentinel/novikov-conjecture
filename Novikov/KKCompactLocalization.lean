module

public import Novikov.KKFunctionsDensity
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section

open Bost Filter Topology Set WithLp
open scoped ZeroAtInfty Classical

namespace Novikov.KK

variable {G A X : Type*} [Group G] [NonUnitalCStarAlgebra A]
  [TopologicalSpace X] [CompactSpace X]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

local notation "P" => CrossedProduct (c0Action (X:=X) α)
local notation "F" => CrossedProduct α

def compactConstC0 (a : A) : C₀(X,A) :=
  ⟨ContinuousMap.const _ a,by rw [cocompact_eq_bot]; exact tendsto_bot⟩

def compactConstC0Hom : A →⋆ₙₐ[ℂ] C₀(X,A) where
  toFun := compactConstC0
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

theorem compactConstC0_norm_le (a : A) : ‖compactConstC0 (X:=X) a‖ ≤ ‖a‖ := by
  apply (BoundedContinuousFunction.norm_le (f:=(compactConstC0 (X:=X) a).toBCF) (norm_nonneg a)).2
  intro x
  exact le_rfl

def compactConstCrossed : F →⋆ₙₐ[ℂ] P :=
  CrossedProduct.mapStarCoefficients compactConstC0Hom compactConstC0_norm_le (fun _ _=>by ext; rfl)

@[simp] theorem compactConstCrossed_apply (a : F) (g : G) (x : X) :
    compactConstCrossed α a g x=a g := rfl

@[simp] theorem crossedC0Eval_compactConst (a : F) (x : X) :
    crossedC0Eval α x (compactConstCrossed α a)=a := by
  ext g
  rfl

def compactCutoffCoefficient (φ : C(X,ℂ)) (a : C₀(X,A)) : C₀(X,A) :=
  ⟨⟨fun x=>φ x • a x,φ.continuous.smul a.continuous⟩,by rw [cocompact_eq_bot]; exact tendsto_bot⟩

@[simp] theorem compactCutoffCoefficient_apply (φ : C(X,ℂ)) (a : C₀(X,A)) (x : X) :
    compactCutoffCoefficient φ a x=φ x • a x := rfl

theorem compactCutoffCoefficient_norm_le (φ : C(X,ℂ)) (a : C₀(X,A)) :
    ‖compactCutoffCoefficient φ a‖ ≤ ‖φ‖*‖a‖ := by
  apply (BoundedContinuousFunction.norm_le (f:=(compactCutoffCoefficient φ a).toBCF) (by positivity)).2
  intro x
  rw [show (compactCutoffCoefficient φ a).toBCF x=φ x • a x from rfl,norm_smul]
  exact mul_le_mul (φ.norm_coe_le_norm x) (a.toBCF.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)

def compactCutoffCrossed (φ : C(X,ℂ)) : P →+ P where
  toFun a := CrossedProduct.mk (fun g=>compactCutoffCoefficient φ (a g))
    ((a.summable_norm.mul_left ‖φ‖).of_nonneg_of_le (fun _=>norm_nonneg _) (fun g=>compactCutoffCoefficient_norm_le φ (a g)))
  map_zero' := by
    apply CrossedProduct.ext
    intro g
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change φ x • (0:A)=0
    exact smul_zero _
  map_add' a b := by
    apply CrossedProduct.ext
    intro g
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change φ x • (a g x+b g x)=φ x • a g x+φ x • b g x
    exact smul_add _ _ _

omit [α.PreservesStar] in
@[simp] theorem compactCutoffCrossed_apply (φ : C(X,ℂ)) (a : P) (g : G) (x : X) :
    compactCutoffCrossed α φ a g x=φ x • a g x := rfl

omit [α.PreservesStar] in
theorem compactCutoffCrossed_norm_le (φ : C(X,ℂ)) (a : P) :
    ‖compactCutoffCrossed α φ a‖ ≤ ‖φ‖*‖a‖ := by
  rw [CrossedProduct.norm_eq_tsum,CrossedProduct.norm_eq_tsum,← tsum_mul_left]
  exact ((compactCutoffCrossed α φ a).summable_norm).tsum_le_tsum
    (fun g=>compactCutoffCoefficient_norm_le φ (a g)) (a.summable_norm.mul_left ‖φ‖)

@[simp] theorem crossedC0Eval_compactCutoff (φ : C(X,ℂ)) (a : P) (x : X) :
    crossedC0Eval α x (compactCutoffCrossed α φ a)=φ x • crossedC0Eval α x a := by
  ext g
  rfl

omit [α.PreservesStar] in
theorem compactCutoffCrossed_single (φ : C(X,ℂ)) (g : G) (a : C₀(X,A)) :
    compactCutoffCrossed α φ (CrossedProduct.single g a)=CrossedProduct.single g (compactCutoffCoefficient φ a) := by
  ext k x
  by_cases h : k=g
  · subst k; simp
  · simp [CrossedProduct.single_apply_of_ne h]

end Novikov.KK
