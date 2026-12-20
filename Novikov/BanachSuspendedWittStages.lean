module

public import Novikov.BanachSuspensionStage
public import Novikov.BanachDoubleSuspension

@[expose] public section

noncomputable section

open Set
open scoped Classical ZeroAtInfty

namespace Novikov.Banach

open Novikov.KK

section MapAlgebra

variable {U V W : Type*}
  [NonUnitalRing U] [Module ℂ U] [StarRing U] [StarModule ℂ U] [IsScalarTower ℂ U U] [SMulCommClass ℂ U U]
  [NonUnitalRing V] [Module ℂ V] [StarRing V] [StarModule ℂ V] [IsScalarTower ℂ V V] [SMulCommClass ℂ V V]
  [NonUnitalRing W] [Module ℂ W] [StarRing W] [StarModule ℂ W] [IsScalarTower ℂ W W] [SMulCommClass ℂ W W]

theorem reducedWittMap_equiv_factor (f : V →⋆ₙₐ[ℂ] W) (e : U ≃⋆ₐ[ℂ] V) (g : U →⋆ₙₐ[ℂ] W)
    (h : f.comp (NonUnitalStarAlgHom.ofClass e)=g) (x : ReducedRationalWitt U) :
    reducedRationalWittMap f (reducedRationalWittEquiv e x)=reducedRationalWittMap g x := by
  rw [reducedRationalWittEquiv_apply,← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,h]

theorem reducedWittMap_factor_zero (f : U →⋆ₙₐ[ℂ] W) (p : U →⋆ₙₐ[ℂ] V) (g : V →⋆ₙₐ[ℂ] W)
    (h : f=g.comp p) (x : ReducedRationalWitt U) (hx : reducedRationalWittMap p x=0) : reducedRationalWittMap f x=0 := by
  rw [h,reducedRationalWittMap_comp,AddMonoidHom.comp_apply,hx,map_zero]

end MapAlgebra

variable {E : Type} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
  [StarRing E] [ContinuousStar E] [StarModule ℂ E] [CompleteSpace E]
variable {I : Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I]
variable (S : I → NonUnitalStarSubalgebra ℂ E) (hM : Monotone S)

local instance suspendedStageC0ContinuousStar (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [ContinuousStar A] [StarModule ℂ A] :
    ContinuousStar C₀(ℝ,A) := suspensionContinuousStar

local instance suspendedStageCoefficientContinuousStar (T : NonUnitalStarSubalgebra ℂ E) : ContinuousStar T :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

abbrev suspendedStageFamily (i : I) := suspensionStage (Y:=ℝ) (S i)

def suspendedStageInclusion (i : I) : C₀(ℝ,S i) →⋆ₙₐ[ℂ] C₀(ℝ,E) :=
  postcomposeC0 (nonUnitalStageInclusion S i) continuous_subtype_val

def suspendedStageTransition {i j : I} (hij : S i≤S j) : C₀(ℝ,S i) →⋆ₙₐ[ℂ] C₀(ℝ,S j) :=
  postcomposeC0 (nonUnitalStageTransition S hij) (nonUnitalStageTransition_continuous S hij)

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] [CompleteSpace E] [Nonempty I] in
include hM in
theorem suspendedStageFamily_directed : Directed (· ≤ ·) (suspendedStageFamily S) := by
  intro i j
  obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
  exact ⟨k,suspensionStage_mono (hM hik),suspensionStage_mono (hM hjk)⟩

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] [CompleteSpace E] [Nonempty I] in
include hM in
theorem suspendedStageFamily_dense (hDense : Dense (⋃ i, (S i : Set E))) :
    Dense (⋃ i, (suspendedStageFamily S i : Set C₀(ℝ,E))) :=
  suspensionStage_dense S (fun i j => by
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    exact ⟨k,hM hik,hM hjk⟩) hDense

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] [CompleteSpace E] [Preorder I] [Nonempty I] [IsDirectedOrder I] in
theorem suspendedStageFamily_closed (hClosed : ∀ i, IsClosed (S i : Set E)) (i : I) : IsClosed (suspendedStageFamily S i : Set C₀(ℝ,E)) :=
  suspensionStage_closed (S i) (hClosed i)

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] [CompleteSpace E] [Preorder I] [Nonempty I] [IsDirectedOrder I] in
theorem suspendedStageInclusion_factor (i : I) :
    (nonUnitalStageInclusion (suspendedStageFamily S) i).comp (NonUnitalStarAlgHom.ofClass (suspensionStageEquiv (S i)))=
      suspendedStageInclusion S i := rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] [CompleteSpace E] [Preorder I] [Nonempty I] [IsDirectedOrder I] in
theorem suspendedStageTransition_factor {i j : I} (hij : S i≤S j) :
    (nonUnitalStageTransition (suspendedStageFamily S) (suspensionStage_mono hij)).comp (NonUnitalStarAlgHom.ofClass (suspensionStageEquiv (S i)))=
      (NonUnitalStarAlgHom.ofClass (suspensionStageEquiv (S j))).comp (suspendedStageTransition S hij) := rfl

omit [CompleteSpace E] [Preorder I] [Nonempty I] [IsDirectedOrder I] in
theorem suspendedStageInclusionWitt_factor (i : I) (x : ReducedRationalWitt C₀(ℝ,S i)) :
    reducedRationalWittMap (nonUnitalStageInclusion (suspendedStageFamily S) i)
      (reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S i)) x)=reducedRationalWittMap (suspendedStageInclusion S i) x :=
  reducedWittMap_equiv_factor (nonUnitalStageInclusion (suspendedStageFamily S) i)
    (suspensionStageEquiv (Y:=ℝ) (S i)) (suspendedStageInclusion S i) (suspendedStageInclusion_factor S i) x

omit [CompleteSpace E] [Preorder I] [Nonempty I] [IsDirectedOrder I] in
theorem suspendedStageTransitionWitt_factor {i j : I} (hij : S i≤S j) (x : ReducedRationalWitt C₀(ℝ,S i)) :
    reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S j)) (reducedRationalWittMap (suspendedStageTransition S hij) x)=
      reducedRationalWittMap (nonUnitalStageTransition (suspendedStageFamily S) (suspensionStage_mono hij))
        (reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S i)) x) :=
  reducedWittEquiv_natural_of_commute (suspendedStageTransition S hij)
    (nonUnitalStageTransition (suspendedStageFamily S) (suspensionStage_mono hij))
    (suspensionStageEquiv (Y:=ℝ) (S i)) (suspensionStageEquiv (Y:=ℝ) (S j)) (suspendedStageTransition_factor S hij).symm x

include hM in
theorem suspendedWitt_exists_stage_lift (hDense : Dense (⋃ i, (S i : Set E))) (hClosed : ∀ i, IsClosed (S i : Set E))
    (x : ReducedRationalWitt C₀(ℝ,E)) :
    ∃ i, ∃ a : ReducedRationalWitt C₀(ℝ,S i), reducedRationalWittMap (suspendedStageInclusion S i) a=x := by
  obtain ⟨i,w,hw⟩ := ReducedRationalWitt.exists_stage_lift (suspendedStageFamily S) (suspendedStageFamily_directed S hM)
    (suspendedStageFamily_dense S hM hDense) (suspendedStageFamily_closed S hClosed) x
  let a := (reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S i))).symm w
  have ha := (reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S i))).apply_symm_apply w
  exact ⟨i,a,(suspendedStageInclusionWitt_factor S i a).symm.trans
    ((congrArg (reducedRationalWittMap (nonUnitalStageInclusion (suspendedStageFamily S) i)) ha).trans hw)⟩

section Advance

variable {V : Type*} [NonUnitalNormedRing V] [NormedSpace ℂ V] [StarRing V] [StarModule ℂ V]
  [IsScalarTower ℂ V V] [SMulCommClass ℂ V V]

omit [Nonempty I] in
theorem stage_zero_advance (T : I → NonUnitalStarSubalgebra ℂ V) (hT : Monotone T)
    (i j : I) (z : ReducedRationalWitt (T i)) (hij : T i ≤ T j)
    (hz : reducedRationalWittMap (nonUnitalStageTransition T hij) z=0) :
    ∃ k, ∃ hik : i≤k, reducedRationalWittMap (nonUnitalStageTransition T (hT hik)) z=0 := by
  obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
  exact ⟨k,hik,reducedWittMap_factor_zero (nonUnitalStageTransition T (hT hik))
    (nonUnitalStageTransition T hij) (nonUnitalStageTransition T (hT hjk)) rfl z hz⟩

end Advance

omit [CompleteSpace E] [Preorder I] [Nonempty I] [IsDirectedOrder I] in
theorem suspendedWitt_stage_zero_of_embedded_zero {i k : I} (hik : S i≤S k)
    (x : ReducedRationalWitt C₀(ℝ,S i))
    (hk : reducedRationalWittMap (nonUnitalStageTransition (suspendedStageFamily S) (suspensionStage_mono hik))
      (reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S i)) x)=0) :
    reducedRationalWittMap (suspendedStageTransition S hik) x=0 :=
  let e := reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S k))
  e.injective ((suspendedStageTransitionWitt_factor S hik x).trans (hk.trans (map_zero e).symm))

omit [CompleteSpace E] [Nonempty I] in
include hM in
theorem suspendedWitt_stage_zero_transfer (i j : I) (x : ReducedRationalWitt C₀(ℝ,S i))
    (hij : suspendedStageFamily S i ≤ suspendedStageFamily S j)
    (hj : reducedRationalWittMap (nonUnitalStageTransition (suspendedStageFamily S) hij)
      (reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S i)) x)=0) :
    ∃ k, ∃ hik : i≤k, reducedRationalWittMap (suspendedStageTransition S (hM hik)) x=0 := by
  obtain ⟨k,hik,hk⟩ := stage_zero_advance (suspendedStageFamily S)
    (fun _ _ h => suspensionStage_mono (hM h)) i j
    (reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S i)) x) hij hj
  exact ⟨k,hik,suspendedWitt_stage_zero_of_embedded_zero S (hM hik) x hk⟩

include hM in
set_option backward.isDefEq.respectTransparency false in
theorem suspendedWitt_exists_stage_zero (hDense : Dense (⋃ i, (S i : Set E))) (hClosed : ∀ i, IsClosed (S i : Set E))
    (i : I) (x : ReducedRationalWitt C₀(ℝ,S i)) (hx : reducedRationalWittMap (suspendedStageInclusion S i) x=0) :
    ∃ j, ∃ hij : i≤j, reducedRationalWittMap (suspendedStageTransition S (hM hij)) x=0 := by
  let z := reducedRationalWittEquiv (suspensionStageEquiv (Y:=ℝ) (S i)) x
  have hz : reducedRationalWittMap (nonUnitalStageInclusion (suspendedStageFamily S) i) z=0 :=
    (suspendedStageInclusionWitt_factor S i x).trans hx
  obtain ⟨j,hij,hj⟩ := ReducedRationalWitt.exists_stage_zero_of_map_zero (suspendedStageFamily S)
    (suspendedStageFamily_directed S hM) (suspendedStageFamily_dense S hM hDense) (suspendedStageFamily_closed S hClosed) i z hz
  exact suspendedWitt_stage_zero_transfer S hM i j x hij hj

end Novikov.Banach
