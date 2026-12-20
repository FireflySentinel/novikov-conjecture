module

public import Novikov.CrossedProduct.CoefficientMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section

open Bost Filter Topology
open scoped ZeroAtInfty

namespace Novikov.KK

variable {G A X : Type*} [Group G] [NonUnitalCStarAlgebra A]
  [TopologicalSpace X] (α : IsometricAction ℂ G A)

def coefficientC0 (g : G) (f : C₀(X,A)) : C₀(X,A) where
  toFun x := α g (f x)
  continuous_toFun := (α.continuous g).comp f.continuous
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hf : Tendsto (fun x=>‖f x‖) (cocompact X) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f)
    simpa only [α.norm_apply] using hf

@[simp] theorem coefficientC0_apply (g : G) (f : C₀(X,A)) (x : X) :
    coefficientC0 α g f x = α g (f x) := rfl

@[simp] theorem coefficientC0_one (f : C₀(X,A)) :
    coefficientC0 α 1 f = f := by ext x; simp

theorem coefficientC0_mul (g h : G) (f : C₀(X,A)) :
    coefficientC0 α (g*h) f = coefficientC0 α g (coefficientC0 α h f) := by
  ext x
  exact α.mul_apply _ _ _

def coefficientC0Equiv (g : G) : C₀(X,A) ≃+* C₀(X,A) where
  toFun := coefficientC0 α g
  invFun := coefficientC0 α g⁻¹
  left_inv f := by rw [← coefficientC0_mul,inv_mul_cancel,coefficientC0_one]
  right_inv f := by rw [← coefficientC0_mul,mul_inv_cancel,coefficientC0_one]
  map_add' f h := by ext x; exact map_add (α g) _ _
  map_mul' f h := by ext x; exact map_mul (α g) _ _

theorem coefficientC0_norm_le (g : G) (f : C₀(X,A)) : ‖coefficientC0 α g f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (f:=(coefficientC0 α g f).toBCF) (norm_nonneg _)).2
  intro x
  change ‖α g (f x)‖ ≤ ‖f‖
  rw [α.norm_apply]
  exact f.toBCF.norm_coe_le_norm _

theorem coefficientC0_norm (g : G) (f : C₀(X,A)) : ‖coefficientC0 α g f‖ = ‖f‖ := by
  apply le_antisymm (coefficientC0_norm_le α g f)
  have h := coefficientC0_norm_le α g⁻¹ (coefficientC0 α g f)
  rwa [← coefficientC0_mul,inv_mul_cancel,coefficientC0_one] at h

def c0Action : IsometricAction ℂ G C₀(X,A) where
  toMonoidHom :=
    { toFun := coefficientC0Equiv α
      map_one' := by ext f x; exact congrArg (fun f : C₀(X,A)=>f x) (coefficientC0_one α f)
      map_mul' g h := by ext f x; exact congrArg (fun f : C₀(X,A)=>f x) (coefficientC0_mul α g h f) }
  norm_toMonoidHom := coefficientC0_norm α
  smul_toMonoidHom g c f := by ext x; exact α.map_smul _ _ _

instance [α.PreservesStar] : (c0Action (X:=X) α).PreservesStar where
  map_star g f := by ext x; exact IsometricAction.PreservesStar.map_star (α:=α) _ _

def c0Eval (x : X) : C₀(X,A) →⋆ₙₐ[ℂ] A where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem c0Eval_norm_le (x : X) (f : C₀(X,A)) : ‖c0Eval x f‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm _

variable [α.PreservesStar]

def crossedC0Eval (x : X) : CrossedProduct (c0Action (X:=X) α) →⋆ₙₐ[ℂ] CrossedProduct α :=
  CrossedProduct.mapStarCoefficients (c0Eval x) (c0Eval_norm_le x) (fun _ _=>rfl)

@[simp] theorem crossedC0Eval_apply (x : X) (a : CrossedProduct (c0Action (X:=X) α)) (g : G) :
    crossedC0Eval α x a g = a g x := rfl

theorem crossedC0Eval_tsum (a : CrossedProduct (c0Action (X:=X) α)) (x : X) :
    (∑' g, CrossedProduct.single (α:=α) g (a g x)) = crossedC0Eval α x a :=
  (CrossedProduct.hasSum_single (crossedC0Eval α x a)).tsum_eq

theorem crossedC0Eval_continuous (a : CrossedProduct (c0Action (X:=X) α)) :
    Continuous (fun x=>crossedC0Eval α x a) := by
  simp only [← crossedC0Eval_tsum]
  apply continuous_tsum (fun g=>(CrossedProduct.singleₗ (α:=α) g).continuous.comp (a g).continuous)
    a.summable_norm
  intro g x
  change ‖CrossedProduct.single (α:=α) g (a g x)‖ ≤ ‖a g‖
  rw [CrossedProduct.norm_single]
  exact (a g).toBCF.norm_coe_le_norm _

theorem crossedC0Eval_vanishes (a : CrossedProduct (c0Action (X:=X) α)) :
    Tendsto (fun x=>crossedC0Eval α x a) (cocompact X) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (f:=fun x g=>CrossedProduct.single (α:=α) g (a g x))
    (g:=fun _=>0) a.summable_norm (fun g=>by
      have h := (CrossedProduct.singleₗ (α:=α) g).continuous.continuousAt.tendsto.comp (zero_at_infty (a g))
      simpa only [map_zero, Function.comp_def, CrossedProduct.singleₗ_apply] using h)
    (Eventually.of_forall fun x g=>by
      rw [CrossedProduct.norm_single]
      exact (a g).toBCF.norm_coe_le_norm _)
  simpa only [tsum_zero,crossedC0Eval_tsum] using h

def crossedC0Comparison : CrossedProduct (c0Action (X:=X) α) →⋆ₙₐ[ℂ] C₀(X,CrossedProduct α) where
  toFun a :=
    { toFun := fun x=>crossedC0Eval α x a
      continuous_toFun := crossedC0Eval_continuous α a
      zero_at_infty' := crossedC0Eval_vanishes α a }
  map_zero' := by apply ZeroAtInftyContinuousMap.ext; intro x; exact map_zero (crossedC0Eval α x)
  map_add' a b := by apply ZeroAtInftyContinuousMap.ext; intro x; exact map_add (crossedC0Eval α x) _ _
  map_mul' a b := by apply ZeroAtInftyContinuousMap.ext; intro x; exact map_mul (crossedC0Eval α x) _ _
  map_smul' c a := by apply ZeroAtInftyContinuousMap.ext; intro x; exact map_smul (crossedC0Eval α x) _ _
  map_star' a := by apply ZeroAtInftyContinuousMap.ext; intro x; exact map_star (crossedC0Eval α x) _

@[simp] theorem crossedC0Comparison_apply (a : CrossedProduct (c0Action (X:=X) α)) (x : X) (g : G) :
    crossedC0Comparison α a x g = a g x := rfl

end Novikov.KK
