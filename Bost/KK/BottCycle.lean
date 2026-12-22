module

public import Bost.KK.BottCycleOperator

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Set Filter
open scoped ZeroAtInfty unitInterval BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace

namespace Bost.KK.BottCycle

open Analytic Statement Criterion Criterion.Universal BottTensor Suspension
open Factorization.Kernel

universe u v

set_option Elab.async false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} 𝕜 G)

local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 (Fin 2 × Fin 8)
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)

local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local notation "J₀" => (openCube 8)
local notation "U" => scalarModule (𝕜 := 𝕜) H

local instance : (selfEquivariantModule X.alg.action).StronglyContinuous :=
  ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) x⟩

local instance : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

local notation "Q" => c0Module (And.left (And.right X.admissible)) L J₀

local instance : StarRing (Q).adjointable := Suspension.c0Module_starRing _ _ _

def defectScalar (𝕜 : Type) [RCLike 𝕜] : C₀(openCube 8,𝕜) :=
  ofBound (fun t => -(BottRadial.cubeDefect t : 𝕜))
    ((RCLike.continuous_ofReal.comp BottRadial.cubeDefect.continuous).neg)
    BottRadial.cubeDefect 1
    (fun t => by rw [norm_neg,RCLike.norm_ofReal,Real.norm_eq_abs,one_mul])

def defectField (a : A) : C₀(J₀, (L).V →L[𝕜] (L).V) :=
  weighted (defectScalar 𝕜) (repBase X a).val

theorem defectScalar_value (t : openCube 8) :
    defectScalar 𝕜 t = -(BottRadial.cubeDefect t : 𝕜) := rfl

theorem opPoint_defect (t : openCube 8) (w : (L).V) :
    (opPoint X t).val ((opPoint X t).val w) - w = defectScalar 𝕜 t • w := by
  have h := congrArg (fun T : (L).adjointable => T.val w) (opPoint_square X t)
  change (opPoint X t).val ((opPoint X t).val w) =
    ((1-BottRadial.cubeDefect t:ℝ):𝕜) • w at h
  rw [h,defectScalar_value,RCLike.ofReal_sub,RCLike.ofReal_one,sub_smul,one_smul,neg_smul]
  abel

theorem compact_square (a : A) :
    (((operator X).val * (operator X).val - 1) * representation X a) ∈ (Q).compactOperators := by
  have he : (((operator X).val * (operator X).val - 1) * representation X a) =
      field (toBCFCLM (𝕜 := 𝕜) (defectField X a)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change (opPoint X t).val ((opPoint X t).val ((repBase X a).val (v t))) -
      (repBase X a).val (v t) = defectScalar 𝕜 t • (repBase X a).val (v t)
    exact opPoint_defect X t ((repBase X a).val (v t))
  rw [he]
  refine field_mem_compact X.admissible.2.1 (defectField X a) (fun t => ?_)
  change defectScalar 𝕜 t • (repBase X a).val ∈ (L).compactOperators
  exact Submodule.smul_mem _ _ (repBase_compact X a)

theorem representation_adjoint (a : A) :
    (Q).IsAdjoint (representation X a) (representation X (star a)) := by
  apply isAdjoint_field X.admissible.2.1
  intro t
  change (L).IsAdjoint (repBase X a).val ((repBase X (star a)).val)
  rw [map_star]
  exact (L).isAdjoint_star (repBase X a)

theorem operator_compact_adjoint (a : A) :
    ((operator X).val - (star (operator X)).val) * representation X a ∈ (Q).compactOperators := by
  rw [operator_star,sub_self,zero_mul]
  exact Submodule.zero_mem _

theorem operator_equivariance_defect_continuous (a : A) :
    Continuous (fun g : G => ((moduleE X).translateMap g (operator X).val - (operator X).val) * representation X a) := by
  have he : (fun g : G => ((moduleE X).translateMap g (operator X).val - (operator X).val) * representation X a) =
      (fun _ : G => (0 : (Q).V →L[𝕜] (Q).V)) := by
    funext g
    rw [operator_equivariant,sub_self,zero_mul]
  rw [he]
  exact continuous_const

def bottCycle : X.Cycle (X.suspN 8) where
  E := moduleE X
  countablyGenerated := Suspension.countablyGenerated X.admissible.2.1 (tensor_countablyGenerated X)
  grading := grading X
  grading_star := grading_star X
  grading_square := grading_square X
  grading_equivariant := grading_equivariant X
  representation := representation X
  representation_star := representation_adjoint X
  representation_bound := representation_bound X
  representation_even := representation_even X
  representation_equivariant := representation_equivariant X
  operator := operator X
  operator_odd := operator_odd X
  compact_commutator a := by rw [operator_commute,sub_self]; exact Submodule.zero_mem _
  compact_square := compact_square X
  compact_adjoint := operator_compact_adjoint X
  compact_equivariance g a := by rw [operator_equivariant,sub_self,zero_mul]; exact Submodule.zero_mem _
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := inferInstance
  continuous_equivariance_defect := operator_equivariance_defect_continuous X

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def bottClass : X ⟶ X.suspN 8 := cls (bottCycle X)

end Bost.KK.BottCycle
