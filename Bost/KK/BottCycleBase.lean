module

public import Bost.KK.BottRadial
public import Bost.KK.BottTensorAmp
public import Bost.KK.Suspension
public import Bost.KK.Descent.Factorization.SplitCycle
public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.Analytic.HilbertModuleCountableGeneration

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Set Filter
open scoped ZeroAtInfty unitInterval BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace

namespace Bost.KK.BottCycle

open Analytic Statement Criterion Criterion.Universal BottTensor Suspension
open Factorization.Kernel

universe u v

set_option Elab.async false

variable (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G]

abbrev spinorSpace : GHilbertSpace 𝕜 G where
  H := EuclideanSpace 𝕜 (Fin 2 × Fin 8)
  U := 1
  isUnitary _ := by simp
  continuous _ := continuous_const
  unit := EuclideanSpace.basisFun (Fin 2 × Fin 8) 𝕜 (0,0)
  norm_unit := (EuclideanSpace.basisFun (Fin 2 × Fin 8) 𝕜).orthonormal.1 (0,0)

variable {𝕜 G} (X : Obj.{u} 𝕜 G)

local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 (Fin 2 × Fin 8)
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)

local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

abbrev tensorModule : EquivariantHilbertModule X.alg.action :=
  HilbertTensor.equivariant (spinorSpace 𝕜 G) (selfEquivariantModule X.alg.action)

local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local notation "J₀" => (openCube 8)
local notation "U" => scalarModule (𝕜 := 𝕜) H

local instance : (selfEquivariantModule X.alg.action).StronglyContinuous :=
  ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) x⟩

instance : (tensorModule X).StronglyContinuous := HilbertTensor.moduleContinuous _ _

instance : SeparableSpace (L).V := HilbertTensor.separableSpace M H

local instance : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

theorem tensor_right_mem_closure (b : A) (v : (L).V) :
    (L).right b v ∈ (Submodule.span 𝕜
      {z : (L).V | ∃ (n : ℕ) (b : A), (L).right b (denseSeq ((L).V) n) = z}).topologicalClosure := by
  set x := denseSeq ((L).V) with hx
  set S := Submodule.span 𝕜 {z : (L).V | ∃ (n : ℕ) (b : A), (L).right b (x n) = z} with hS
  change (L).right b v ∈ (S.topologicalClosure : Set (L).V)
  rw [Submodule.topologicalClosure_coe]
  exact map_mem_closure (f := (L).right b) ((L).right b).continuous (denseRange_denseSeq _ v)
    (fun _ h => by
      rcases h with ⟨n,rfl⟩
      exact Submodule.subset_span ⟨n,b,rfl⟩)

theorem tensor_tmul_mem_closure (v : H) (b : A) :
    HilbertTensor.tmul M H v b ∈ (Submodule.span 𝕜
      {z : (L).V | ∃ (n : ℕ) (b : A), (L).right b (denseSeq ((L).V) n) = z}).topologicalClosure := by
  set x := denseSeq ((L).V) with hx
  set S := Submodule.span 𝕜 {z : (L).V | ∃ (n : ℕ) (b : A), (L).right b (x n) = z} with hS
  have hr (b : A) (v : (L).V) : (L).right b v ∈ S.topologicalClosure := tensor_right_mem_closure X b v
  let F := HilbertTensor.tmul M H v
  have hspan : Submodule.span 𝕜 (range fun p : A × A => p.1 * star p.2) ≤
      S.topologicalClosure.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,c⟩,rfl⟩
    change F (a * star c) ∈ S.topologicalClosure
    rw [show F (a * star c) = (L).right (star c) (F a) from
      (HilbertTensor.right_tmul_eq M H (star c) v a).symm]
    exact hr _ _
  exact closure_minimal (fun a ha => hspan ha)
    ((Submodule.isClosed_topologicalClosure S).preimage F.continuous)
    (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)

theorem tensor_countablyGenerated : (L).CountablyGenerated := by
  let x := denseSeq ((L).V)
  let S := Submodule.span 𝕜 {z : (L).V | ∃ (n : ℕ) (b : A), (L).right b (x n) = z}
  have ht (v : H) (b : A) : HilbertTensor.tmul M H v b ∈ S.topologicalClosure :=
    tensor_tmul_mem_closure X v b
  refine ⟨x,fun v => ?_⟩
  change v ∈ closure (S : Set (L).V)
  rw [← Submodule.topologicalClosure_coe]
  apply closure_minimal (t := (S.topologicalClosure : Set (L).V))
    (s := ((Submodule.span 𝕜 (range fun p : H × A => HilbertTensor.tmul M H p.1 p.2) : Submodule 𝕜 (L).V) : Set (L).V))
    _ (Submodule.isClosed_topologicalClosure S) ((HilbertTensor.dense_span_tmul M H) v)
  exact Submodule.span_le.mpr (by rintro _ ⟨⟨v,b⟩,rfl⟩; exact ht v b)

end Bost.KK.BottCycle
