module

public import Novikov.BanachConeWitt
public import Novikov.BanachPuppeAlgebra

@[expose] public section

noncomputable section

open scoped Classical unitInterval

namespace Novikov.Banach

open LTheory

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B] [CompleteSpace B]
  (f : A →⋆ₙₐ[ℂ] B)

omit [CompleteSpace A] [CompleteSpace B] [ContinuousStar A] in
theorem mappingConeWitt_exact_at_cone (x : ReducedRationalWitt (MappingCone f)) :
    reducedRationalWittMap (mappingConeFirst f) x=0 ↔
      ∃ y : ReducedRationalWitt (PathSuspension B), reducedRationalWittMap (suspensionConeInclusion f) y=x :=
  reducedWitt_kernel_exact_equiv (mappingConeFirst f) (mappingConeFirst_surjective f)
    (suspensionConeKernelEquiv f) (suspensionConeInclusion f) rfl x

private abbrev rotationConeWittProjection_injective (hc : Continuous f) :=
  @reducedWittMap_injective_of_exact (RotationCone f) (PathSuspension A) (PathCone (PathSuspension B))
    (mappingConeRing (suspensionConeInclusion f)) (mappingConeModule (suspensionConeInclusion f))
    (mappingConeScalarTower (suspensionConeInclusion f)) (mappingConeSmulComm (suspensionConeInclusion f))
    (mappingConeStarRing (suspensionConeInclusion f)) (mappingConeStarModule (suspensionConeInclusion f))
    (pathBoundaryRing (A:=A) {0,1}) (pathBoundaryModule (A:=A) {0,1})
    (pathBoundaryScalarTower (A:=A) {0,1}) (pathBoundarySmulComm (A:=A) {0,1})
    (pathBoundaryStarRing (A:=A) {0,1}) (pathBoundaryStarModule (A:=A) {0,1})
    (pathBoundaryRing (A:=PathSuspension B) {1}) (pathBoundaryModule (A:=PathSuspension B) {1})
    (pathBoundaryScalarTower (A:=PathSuspension B) {1}) (pathBoundarySmulComm (A:=PathSuspension B) {1})
    (pathBoundaryStarRing (A:=PathSuspension B) {1}) (pathBoundaryStarModule (A:=PathSuspension B) {1})
    (rotationConeProjection f) (fun a => ⟨rotationConeSection f hc a,rotationConeProjection_section f hc a⟩)
    (rotationKernelEquiv f) (pathConeWitt_subsingleton (A:=PathSuspension B))

section Generic

variable {U V W : Type*}
  [NonUnitalRing U] [Module ℂ U] [IsScalarTower ℂ U U] [SMulCommClass ℂ U U] [StarRing U] [StarModule ℂ U]
  [NonUnitalRing V] [Module ℂ V] [IsScalarTower ℂ V V] [SMulCommClass ℂ V V] [StarRing V] [StarModule ℂ V]
  [NonUnitalRing W] [Module ℂ W] [IsScalarTower ℂ W W] [SMulCommClass ℂ W W] [StarRing W] [StarModule ℂ W]

private theorem reducedWittMap_comp_pointwise (j : U→⋆ₙₐ[ℂ] V) (k : V→⋆ₙₐ[ℂ] W) (g : U→⋆ₙₐ[ℂ] W)
    (h : ∀ x, k (j x)=g x) (x : ReducedRationalWitt U) :
    reducedRationalWittMap k (reducedRationalWittMap j x)=reducedRationalWittMap g x :=
  reducedWittMap_comp_apply_eq j k g (NonUnitalStarAlgHom.ext h) x

private theorem reducedWittMap_section_pointwise (j : U→⋆ₙₐ[ℂ] V) (k : V→⋆ₙₐ[ℂ] U)
    (h : ∀ x, k (j x)=x) (x : ReducedRationalWitt U) :
    reducedRationalWittMap k (reducedRationalWittMap j x)=x :=
  (reducedWittMap_comp_pointwise j k (NonUnitalStarAlgHom.id ℂ U) h x).trans (reducedWittMap_of_id _ rfl x)

variable {X : Type*}
  [NonUnitalRing X] [Module ℂ X] [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarRing X] [StarModule ℂ X]

private theorem reducedWittExactThroughSection
    (g : W →⋆ₙₐ[ℂ] X) (p : V →⋆ₙₐ[ℂ] W) (r : V →⋆ₙₐ[ℂ] U)
    (s : U →⋆ₙₐ[ℂ] V) (u : U →⋆ₙₐ[ℂ] W)
    (hr : Function.Injective (reducedRationalWittMap r))
    (hs : ∀ w, r (s w)=w) (hp : ∀ w, p (s w)=u w)
    (x : ReducedRationalWitt W)
    (hExact : reducedRationalWittMap g x=0 ↔
      ∃ z : ReducedRationalWitt V, reducedRationalWittMap p z=x) :
    reducedRationalWittMap g x=0 ↔ ∃ w : ReducedRationalWitt U, reducedRationalWittMap u w=x := by
  rw [hExact]
  constructor
  · rintro ⟨z,hz⟩
    let w := reducedRationalWittMap r z
    have hw : reducedRationalWittMap s w=z := hr (reducedWittMap_section_pointwise s r hs w)
    exact ⟨w,(reducedWittMap_comp_pointwise s p u hp w).symm.trans
      ((congrArg (reducedRationalWittMap p) hw).trans hz)⟩
  · rintro ⟨w,hw⟩
    exact ⟨reducedRationalWittMap s w,(reducedWittMap_comp_pointwise s p u hp w).trans hw⟩

end Generic

theorem mappingConeWitt_exact_at_suspension (hc : Continuous f) (x : ReducedRationalWitt (PathSuspension B)) :
    reducedRationalWittMap (suspensionConeInclusion f) x=0 ↔
      ∃ y : ReducedRationalWitt (PathSuspension A), reducedRationalWittMap (pathBoundaryMap {0,1} f hc) y=x := by
  let : CompleteSpace (MappingCone f) := mappingCone_complete f hc
  exact reducedWittExactThroughSection
    (suspensionConeInclusion f) (mappingConeFirst (suspensionConeInclusion f)) (rotationConeProjection f)
    (rotationConeSection f hc) (pathBoundaryMap {0,1} f hc)
    (rotationConeWittProjection_injective f hc) (rotationConeProjection_section f hc) (rotationConeFirst_section f hc)
    x (mappingConeWitt_exact (A:=PathSuspension B) (B:=MappingCone f) (suspensionConeInclusion f) x)

def reducedWittConnecting (hc : Continuous f) (hf : Function.Surjective f) :
    ReducedRationalWitt (PathSuspension B) →+ ReducedRationalWitt (nonUnitalKernel f) :=
  (mappingConeIdealWittEquiv f hc hf).symm.toAddMonoidHom.comp (reducedRationalWittMap (suspensionConeInclusion f))

theorem reducedWittConnecting_cone (hc : Continuous f) (hf : Function.Surjective f) (x : ReducedRationalWitt (PathSuspension B)) :
    reducedRationalWittMap (mappingConeIdealInclusion f) (reducedWittConnecting f hc hf x)=
      reducedRationalWittMap (suspensionConeInclusion f) x :=
  (mappingConeIdealWittEquiv f hc hf).apply_symm_apply _

theorem reducedWittConnecting_exact_at_ideal (hc : Continuous f) (hf : Function.Surjective f) (x : ReducedRationalWitt (nonUnitalKernel f)) :
    reducedRationalWittMap (nonUnitalKernelInclusion f) x=0 ↔
      ∃ y : ReducedRationalWitt (PathSuspension B), reducedWittConnecting f hc hf y=x := by
  have h : (mappingConeFirst f).comp (mappingConeIdealInclusion f)=nonUnitalKernelInclusion f := rfl
  rw [← h,reducedRationalWittMap_comp,AddMonoidHom.comp_apply,mappingConeWitt_exact_at_cone]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,(mappingConeIdealWitt_injective f hc hf) ((reducedWittConnecting_cone f hc hf y).trans hy)⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,(reducedWittConnecting_cone f hc hf y).symm.trans (congrArg (reducedRationalWittMap (mappingConeIdealInclusion f)) hy)⟩

theorem reducedWittConnecting_exact_at_suspension_aux {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (j : Y →+ Z) (k : X →+ Y) (g : X →+ Z) (hj : Function.Injective j)
    (h : ∀ x, j (k x)=g x) (x : X) : k x=0 ↔ g x=0 := by
  constructor
  · intro hx
    rw [← h,hx,map_zero]
  · intro hx
    apply hj
    rw [h,hx,map_zero]

theorem reducedWittConnecting_exact_at_suspension (hc : Continuous f) (hf : Function.Surjective f)
    (x : ReducedRationalWitt (PathSuspension B)) : reducedWittConnecting f hc hf x=0 ↔
      ∃ y : ReducedRationalWitt (PathSuspension A), reducedRationalWittMap (pathBoundaryMap {0,1} f hc) y=x :=
  (reducedWittConnecting_exact_at_suspension_aux (reducedRationalWittMap (mappingConeIdealInclusion f))
    (reducedWittConnecting f hc hf) (reducedRationalWittMap (suspensionConeInclusion f))
    (mappingConeIdealWitt_injective f hc hf) (reducedWittConnecting_cone f hc hf) x).trans
    (mappingConeWitt_exact_at_suspension f hc x)

end Novikov.Banach
