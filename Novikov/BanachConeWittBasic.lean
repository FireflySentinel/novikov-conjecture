module

public import Novikov.BanachConeBasic
public import Novikov.ReducedWittHomotopy
public import Novikov.KKPullbackWitt
public import Novikov.ReducedProductEquiv

@[expose] public section

noncomputable section

open scoped Classical unitInterval

namespace Novikov.Banach

open Novikov.LTheory Novikov.KK

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A] [CompleteSpace A]

theorem reducedWitt_subsingleton_of_contraction (H : I → A →⋆ₙₐ[ℂ] A)
    (hc : ∀ a, Continuous fun t => H t a)
    (h₀ : H 0=NonUnitalStarAlgHom.id ℂ A) (h₁ : H 1=0) : Subsingleton (ReducedRationalWitt A) := by
  have h := reducedRationalWittMap_eq_of_homotopy H hc 0 1
  rw [h₀,h₁,reducedRationalWittMap_id,reducedRationalWittMap_zero] at h
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩

theorem pathConeWitt_subsingleton : Subsingleton (ReducedRationalWitt (PathCone A)) :=
  reducedWitt_subsingleton_of_contraction (A:=PathCone A) (pathConeContraction (A:=A))
    (fun _ => pathConeContraction_continuous.comp (continuous_id.prodMk continuous_const))
    pathConeContraction_zero pathConeContraction_one

theorem pathConeSuspensionWitt_subsingleton : Subsingleton (ReducedRationalWitt (PathSuspension (PathCone A))) :=
  reducedWitt_subsingleton_of_contraction (A:=PathSuspension (PathCone A)) (pathConeSuspensionContraction (A:=A))
    (fun _ => pathConeSuspensionContraction_continuous.comp (continuous_id.prodMk continuous_const))
    pathConeSuspensionContraction_zero pathConeSuspensionContraction_one

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B] [CompleteSpace B]
  (f : A →⋆ₙₐ[ℂ] B)

omit [ContinuousStar A] [CompleteSpace A] in
theorem mappingConeWitt_exact (x : ReducedRationalWitt A) : reducedRationalWittMap f x=0 ↔
    ∃ y : ReducedRationalWitt (MappingCone f), reducedRationalWittMap (mappingConeFirst f) y=x := by
  let : Subsingleton (ReducedRationalWitt (PathCone B)) := pathConeWitt_subsingleton
  exact reduced_pullback_exact f (pathBoundaryEvaluation {1} 0) pathConeEvaluation_surjective x

omit [ContinuousStar A] [CompleteSpace A] in
theorem mappingConeWittMap_injective_of_cone_zero (h : Subsingleton (ReducedRationalWitt (MappingCone f))) :
    Function.Injective (reducedRationalWittMap f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,hy⟩ := (mappingConeWitt_exact f x).mp hx
  have hz : y=0 := h.elim y 0
  rw [hz,map_zero] at hy
  exact hy.symm

end Novikov.Banach
