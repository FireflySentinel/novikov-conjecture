module

public import Bost.KK.BottCycleBase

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

def matrixAmp : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜 →⋆ₐ[𝕜] (L).adjointable :=
  (scalarAmpCLM' H A M).comp (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2 × Fin 8)).toStarAlgHom

theorem matrixAmp_norm_le (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) :
    ‖matrixAmp X T‖ ≤ ‖T‖ :=
  (scalarAmpCLM'_norm_le H A M ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2 × Fin 8)).toStarAlgHom T)).trans_eq rfl

theorem matrixAmp_continuous : Continuous (matrixAmp X) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun T => by rw [one_mul]; exact matrixAmp_norm_le X T)

def repBase : A →⋆ₙₐ[𝕜] (L).adjointable :=
  ((coeffAmp H A M).toNonUnitalStarAlgHom).comp (fullLeftHom X)

theorem repBase_norm_le (a : A) : ‖repBase X a‖ ≤ ‖a‖ :=
  (coeffAmp_norm_le H A M (fullLeftHom X a)).trans (fullLeft_norm (X := X) a)

def repBaseCLM : A →L[𝕜] ((L).V →L[𝕜] (L).V) :=
  ({toFun a := (repBase X a).val
    map_add' a b := by rw [map_add]; rfl
    map_smul' c a := by rw [map_smul]; rfl} : A →ₗ[𝕜] _).mkContinuous 1
      (fun a => by rw [one_mul]; exact repBase_norm_le X a)

theorem repBase_compact (a : A) : (repBase X a).val ∈ (L).compactOperators := by
  let K := (L).compactOperators
  let F := repBaseCLM X
  have hspan : Submodule.span 𝕜 (range fun p : A × A => p.1 * star p.2) ≤ K.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change (coeffAmp H A M (fullLeftHom X (x*star y))).val ∈ K
    have he : fullLeftHom X (x*star y) = (M).adjointableRankOne x y :=
      Subtype.ext (self_rankOne x y).symm
    rw [he]
    exact coeffAmp_rankOne_compact H A M x y
  exact closure_minimal (fun b hb => hspan hb) ((L).isClosed_compactOperators.preimage F.continuous)
    (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)

theorem matrixAmp_tmul (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) (v : H) (a : A) :
    (matrixAmp X T).val (HilbertTensor.tmul M H v a) =
      HilbertTensor.tmul M H ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2 × Fin 8)).toStarAlgHom T v) a := by
  rw [matrixAmp]
  apply scalarAmpCLM'_tmul

theorem repBase_tmul (a n : A) (v : H) :
    (repBase X a).val (HilbertTensor.tmul M H v n) = HilbertTensor.tmul M H v (a*n) := by
  rw [repBase]
  apply coeffAmp_tmul

theorem matrixAmp_commute_repBase (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) (a : A) :
    Commute (matrixAmp X T) (repBase X a) :=
by
  apply Subtype.ext
  apply HilbertTensor.ext_tmul M H
  intro v n
  change (matrixAmp X T).val ((repBase X a).val (HilbertTensor.tmul M H v n)) =
    (repBase X a).val ((matrixAmp X T).val (HilbertTensor.tmul M H v n))
  rw [repBase_tmul,matrixAmp_tmul,matrixAmp_tmul,repBase_tmul]

theorem tensor_act_tmul (g : G) (v : H) (n : A) :
    (tensorModule X).act g (HilbertTensor.tmul M H v n) =
      HilbertTensor.tmul M H v (X.alg.action g n) := by
  exact HilbertTensor.act_tmul (spinorSpace 𝕜 G) (selfEquivariantModule X.alg.action) g v n

theorem matrixAmp_act (g : G) (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) (w : (L).V) :
    (tensorModule X).act g ((matrixAmp X T).val w) =
      (matrixAmp X T).val ((tensorModule X).act g w) := by
  let actMap := ((tensorModule X).act g).toLinearIsometry.toContinuousLinearMap
  have he : actMap.comp (matrixAmp X T).val = (matrixAmp X T).val.comp actMap := by
    apply HilbertTensor.ext_tmul M H
    intro v n
    change (tensorModule X).act g ((matrixAmp X T).val (HilbertTensor.tmul M H v n)) =
      (matrixAmp X T).val ((tensorModule X).act g (HilbertTensor.tmul M H v n))
    rw [matrixAmp_tmul,tensor_act_tmul,tensor_act_tmul,matrixAmp_tmul]
  exact DFunLike.congr_fun he w

theorem repBase_act (g : G) (a : A) (w : (L).V) :
    (tensorModule X).act g ((repBase X a).val w) =
      (repBase X (X.alg.action g a)).val ((tensorModule X).act g w) := by
  let actMap := ((tensorModule X).act g).toLinearIsometry.toContinuousLinearMap
  have he : actMap.comp (repBase X a).val = (repBase X (X.alg.action g a)).val.comp actMap := by
    apply HilbertTensor.ext_tmul M H
    intro v n
    change (tensorModule X).act g ((repBase X a).val (HilbertTensor.tmul M H v n)) =
      (repBase X (X.alg.action g a)).val ((tensorModule X).act g (HilbertTensor.tmul M H v n))
    rw [repBase_tmul,tensor_act_tmul,tensor_act_tmul,repBase_tmul,map_mul]
  exact DFunLike.congr_fun he w

end Bost.KK.BottCycle
