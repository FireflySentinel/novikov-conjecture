module

public import Bost.KK.BottCycleRepresentation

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

abbrev moduleE : EquivariantHilbertModule (X.suspN 8).alg.action :=
  c0Equivariant X.admissible.2.1 (tensorModule X) J₀ (X.suspN 8).alg.action (fun _ _ _ => rfl)

local notation "Q" => c0Module (And.left (And.right X.admissible)) L J₀

local instance : StarRing (Q).adjointable := Suspension.c0Module_starRing _ _ _

instance : (moduleE X).StronglyContinuous := c0Equivariant_stronglyContinuous
  X.admissible.2.1 (tensorModule X) J₀ (X.suspN 8).alg.action (fun _ _ _ => rfl)

def opPoint (t : openCube 8) : (L).adjointable :=
  matrixAmp X (BottRadial.cubeBounded 𝕜 t)

theorem opPoint_star (t : openCube 8) : star (opPoint X t) = opPoint X t := by
  rw [opPoint, ← map_star, BottRadial.cubeBounded_star]

theorem opPoint_square (t : openCube 8) :
    opPoint X t * opPoint X t = ((1-BottRadial.cubeDefect t:ℝ):𝕜) • 1 := by
  rw [opPoint, ← map_mul, BottRadial.cubeBounded_square, map_smul, map_one]

theorem opPoint_parity (t : openCube 8) :
    matrixAmp X (BottMatrix.parity 𝕜) * opPoint X t =
      -(opPoint X t * matrixAmp X (BottMatrix.parity 𝕜)) := by
  rw [opPoint, ← map_mul, ← map_mul, ← map_neg, BottRadial.cubeBounded_parity]

theorem opPoint_continuous : Continuous (opPoint X) :=
  (matrixAmp_continuous X).comp (BottRadial.cubeBounded_continuous 𝕜)

def opFamily : J₀ →ᵇ ((L).V →L[𝕜] (L).V) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => (opPoint X t).val,continuous_subtype_val.comp (opPoint_continuous X)⟩ 2
    (fun t u => by
      change dist (opPoint X t).val (opPoint X u).val ≤ 2
      rw [dist_eq_norm]
      have ht : ‖(opPoint X t).val‖ ≤ 1 := (matrixAmp_norm_le X _).trans (BottRadial.cubeBounded_norm_le 𝕜 t)
      have hu : ‖(opPoint X u).val‖ ≤ 1 := (matrixAmp_norm_le X _).trans (BottRadial.cubeBounded_norm_le 𝕜 u)
      exact (norm_sub_le _ _).trans (by linarith))

theorem opFamily_isAdjoint (t : openCube 8) : (L).IsAdjoint (opFamily X t) (opFamily X t) := by
  change (L).IsAdjoint (opPoint X t).val (opPoint X t).val
  have h := (L).isAdjoint_star (opPoint X t)
  rw [opPoint_star] at h
  exact h

def operator : (Q).adjointable :=
  ⟨field (opFamily X),field (opFamily X),
    isAdjoint_field X.admissible.2.1 (opFamily_isAdjoint X)⟩

theorem operator_star : star (operator X) = operator X := by
  apply Subtype.ext
  exact ((Q).isAdjoint_star (operator X)).unique
    (isAdjoint_field X.admissible.2.1 (opFamily_isAdjoint X))

def grading : (Q).adjointable :=
  constHom X.admissible.2.1 L J₀ (matrixAmp X (BottMatrix.parity 𝕜))

theorem grading_star : star (grading X) = grading X := by
  rw [grading,← map_star,← map_star,BottMatrix.parity_star]

theorem grading_square : grading X * grading X = 1 := by
  rw [grading,← map_mul,← map_mul,BottMatrix.parity_square,map_one,map_one]

def repAdj : A →⋆ₙₐ[𝕜] (Q).adjointable :=
  (constHom X.admissible.2.1 L J₀).toNonUnitalStarAlgHom.comp (repBase X)

def representation : A →ₙₐ[𝕜] ((Q).V →L[𝕜] (Q).V) where
  toFun a := constField (Y := J₀) (repBase X a).val
  map_zero' := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change (repBase X 0).val (v t) = 0
    rw [map_zero]
    rfl
  map_add' a b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change (repBase X (a+b)).val (v t) = (repBase X a).val (v t) + (repBase X b).val (v t)
    rw [map_add]
    rfl
  map_smul' c a := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change (repBase X (c • a)).val (v t) = c • (repBase X a).val (v t)
    rw [map_smul]
    rfl
  map_mul' a b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change (repBase X (a*b)).val (v t) = (repBase X a).val ((repBase X b).val (v t))
    rw [map_mul]
    rfl

theorem representation_bound (a : A) : ‖representation X a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro v
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg a) (norm_nonneg v))).mpr
  intro t
  change ‖(repBase X a).val (v t)‖ ≤ ‖a‖ * ‖v‖
  exact ((repBase X a).val.le_opNorm (v t)).trans
    (mul_le_mul (repBase_norm_le X a) (norm_apply_le v t) (norm_nonneg _) (norm_nonneg _))

theorem representation_even (a : A) :
    (grading X).val * representation X a = representation X a * (grading X).val := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact congrArg (fun T : (L).adjointable => T.val (v t))
    (matrixAmp_commute_repBase X (BottMatrix.parity 𝕜) a).eq

theorem representation_equivariant (g : G) (a : A) :
    (moduleE X).translateMap g (representation X a) = representation X (X.alg.action g a) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (tensorModule X).act g ((repBase X a).val ((tensorModule X).act g⁻¹ (v t))) =
    (repBase X (X.alg.action g a)).val (v t)
  rw [repBase_act,← (tensorModule X).act_mul,mul_inv_cancel,(tensorModule X).act_one]

theorem operator_equivariant (g : G) :
    (moduleE X).translateMap g (operator X).val = (operator X).val := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (tensorModule X).act g ((matrixAmp X (BottRadial.cubeBounded 𝕜 t)).val
    ((tensorModule X).act g⁻¹ (v t))) = (matrixAmp X (BottRadial.cubeBounded 𝕜 t)).val (v t)
  rw [matrixAmp_act,← (tensorModule X).act_mul,mul_inv_cancel,(tensorModule X).act_one]

theorem grading_equivariant (g : G) : (moduleE X).translate g (grading X) = grading X := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (tensorModule X).act g ((matrixAmp X (BottMatrix.parity 𝕜)).val
    ((tensorModule X).act g⁻¹ (v t))) = (matrixAmp X (BottMatrix.parity 𝕜)).val (v t)
  rw [matrixAmp_act,← (tensorModule X).act_mul,mul_inv_cancel,(tensorModule X).act_one]

theorem operator_odd : grading X * operator X = -(operator X * grading X) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact congrArg (fun T : (L).adjointable => T.val (v t)) (opPoint_parity X t)

theorem operator_commute (a : A) :
    (operator X).val * representation X a = representation X a * (operator X).val := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact congrArg (fun T : (L).adjointable => T.val (v t))
    (matrixAmp_commute_repBase X (BottRadial.cubeBounded 𝕜 t) a).eq

end Bost.KK.BottCycle
