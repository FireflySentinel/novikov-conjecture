module

public import Novikov.BanachConeBasic
public import Novikov.C0Postcomposition
public import Novikov.SplitKernelWitt

@[expose] public section

noncomputable section

open scoped ZeroAtInfty

namespace Novikov

open LTheory

section SuspendedKernel

open Banach KK

variable {A D : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  [StarRing D] [StarModule ℂ D] [ContinuousStar D]
  (f : A →⋆ₙₐ[ℂ] D) (hf : Continuous f)

def formationSuspensionKernelEquiv : C₀(ℝ,nonUnitalKernel f) ≃⋆ₐ[ℂ]
    nonUnitalKernel (postcomposeC0 (T:=ℝ) f hf) where
  toFun a := ⟨postcomposeC0 (nonUnitalKernelInclusion f) continuous_subtype_val a,
    ZeroAtInftyContinuousMap.ext fun t => (a t).property⟩
  invFun a :=
    { toFun := fun t => ⟨a.val t,congrArg (fun v : C₀(ℝ,D) => v t) a.property⟩
      continuous_toFun := a.val.continuous.subtype_mk _
      zero_at_infty' := by
        apply tendsto_subtype_rng.mpr
        exact a.val.zero_at_infty' }
  left_inv _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext rfl
  right_inv _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_star' _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D] in
theorem formationSuspensionKernelMap_factor :
    (nonUnitalKernelInclusion (postcomposeC0 (T:=ℝ) f hf)).comp
      (NonUnitalStarAlgHom.ofClass (formationSuspensionKernelEquiv f hf))=
        postcomposeC0 (nonUnitalKernelInclusion f) continuous_subtype_val := rfl

include hf in
theorem formationSuspensionKernelWitt_injective (s : D →⋆ₙₐ[ℂ] A) (hs : f.comp s=NonUnitalStarAlgHom.id ℂ D)
    (hc : Continuous s) :
    Function.Injective (reducedRationalWittMap
      (postcomposeC0 (T:=ℝ) (nonUnitalKernelInclusion f) continuous_subtype_val)) := by
  let F := postcomposeC0 (T:=ℝ) f hf
  let S := postcomposeC0 (T:=ℝ) s hc
  have h : F.comp S=NonUnitalStarAlgHom.id ℂ C₀(ℝ,D) := by
    apply NonUnitalStarAlgHom.ext
    intro a
    apply ZeroAtInftyContinuousMap.ext
    intro t
    exact DFunLike.congr_fun hs (a t)
  have hinc := SplitWitt.reduced_split_kernel_injective F S h
  let e := reducedRationalWittEquiv (formationSuspensionKernelEquiv f hf)
  let j : nonUnitalKernel F →⋆ₙₐ[ℂ] C₀(ℝ,A) := nonUnitalKernelInclusion F
  let k : C₀(ℝ,nonUnitalKernel f) →⋆ₙₐ[ℂ] nonUnitalKernel F :=
    NonUnitalStarAlgHom.ofClass (formationSuspensionKernelEquiv f hf)
  intro x y hxy
  apply e.injective
  apply hinc
  have hmap : (reducedRationalWittMap j).comp (reducedRationalWittMap k)=
      reducedRationalWittMap (postcomposeC0 (T:=ℝ) (nonUnitalKernelInclusion f) continuous_subtype_val) := by
    rw [← reducedRationalWittMap_comp]
    exact congrArg (fun m : C₀(ℝ,nonUnitalKernel f) →⋆ₙₐ[ℂ] C₀(ℝ,A) => reducedRationalWittMap m)
      (formationSuspensionKernelMap_factor f hf)
  exact (DFunLike.congr_fun hmap x).trans (hxy.trans (DFunLike.congr_fun hmap y).symm)

end SuspendedKernel

end Novikov
