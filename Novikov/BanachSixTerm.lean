module

public import Novikov.BanachPuppeWitt
public import Novikov.BanachDoubleSuspension

@[expose] public section

noncomputable section

open scoped Classical unitInterval

namespace Novikov.Banach

open LTheory

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B] [CompleteSpace B]
  (f : A →⋆ₙₐ[ℂ] B) (hc : Continuous f)

abbrev suspensionIdealInclusion : PathSuspension (nonUnitalKernel f) →⋆ₙₐ[ℂ] PathSuspension A :=
  suspensionMap (nonUnitalKernelInclusion f) continuous_subtype_val

omit [CompleteSpace A] [CompleteSpace B] in
theorem suspensionIdealInclusion_factor :
    (nonUnitalKernelInclusion (suspensionMap f hc)).comp (NonUnitalStarAlgHom.ofClass (suspensionKernelEquiv f hc))=
      suspensionIdealInclusion f := rfl

theorem suspensionIdealWitt_exact (hf : Function.Surjective f) (x : ReducedRationalWitt (PathSuspension A)) :
    reducedRationalWittMap (suspensionMap f hc) x=0 ↔
      ∃ y : ReducedRationalWitt (PathSuspension (nonUnitalKernel f)), reducedRationalWittMap (suspensionIdealInclusion f) y=x :=
  reducedWitt_kernel_exact_equiv (suspensionMap f hc) (suspensionMap_surjective f hc hf)
    (suspensionKernelEquiv f hc) (suspensionIdealInclusion f) (suspensionIdealInclusion_factor f hc) x

def reducedWittConnectingSecond (hf : Function.Surjective f) :
    ReducedRationalWitt B →+ ReducedRationalWitt (PathSuspension (nonUnitalKernel f)) :=
  (reducedRationalWittEquiv (suspensionKernelEquiv f hc)).symm.toAddMonoidHom.comp
    ((reducedWittConnecting (suspensionMap f hc) (suspensionMap_continuous f hc) (suspensionMap_surjective f hc hf)).comp
      (pathBottEquiv (A:=B) (δ:=1) zero_lt_one).toAddMonoidHom)

theorem reducedWittConnectingSecond_suspension (hf : Function.Surjective f) (x : ReducedRationalWitt B) :
    reducedRationalWittEquiv (suspensionKernelEquiv f hc) (reducedWittConnectingSecond f hc hf x)=
      reducedWittConnecting (suspensionMap f hc) (suspensionMap_continuous f hc) (suspensionMap_surjective f hc hf)
        (pathBottEquiv (A:=B) (δ:=1) zero_lt_one x) :=
  (reducedRationalWittEquiv (suspensionKernelEquiv f hc)).apply_symm_apply _

theorem addEquiv_zero_iff {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (e : X≃+Y) (x : X) :
    x=0 ↔ e x=0 := by
  constructor
  · intro h; rw [h,e.map_zero]
  · intro h; exact e.injective (h.trans (e.map_zero).symm)

theorem addEquiv_range_transport {X Y X' Y' : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
    (e : X≃+X') (e' : Y≃+Y') (g : X'→+Y') (f : X→+Y) (h : ∀ x, g (e x)=e' (f x))
    (y : Y) : (∃ x',g x'=e' y) ↔ ∃ x,f x=y := by
  constructor
  · rintro ⟨x',hx'⟩
    obtain ⟨x,rfl⟩ := e.surjective x'
    exact ⟨x,e'.injective ((h x).symm.trans hx')⟩
  · rintro ⟨x,hx⟩
    exact ⟨e x,(h x).trans (congrArg e' hx)⟩

theorem reducedWittConnectingSecond_exact_at_quotient (hf : Function.Surjective f) (x : ReducedRationalWitt B) :
    reducedWittConnectingSecond f hc hf x=0 ↔
      ∃ y : ReducedRationalWitt A, reducedRationalWittMap f y=x := by
  let e := reducedRationalWittEquiv (suspensionKernelEquiv f hc)
  let bA := pathBottEquiv (A:=A) (δ:=1) zero_lt_one
  let bB := pathBottEquiv (A:=B) (δ:=1) zero_lt_one
  let δ₀ := reducedWittConnecting (suspensionMap f hc) (suspensionMap_continuous f hc)
    (suspensionMap_surjective f hc hf)
  have hδ : e (reducedWittConnectingSecond f hc hf x)=δ₀ (bB x) :=
    reducedWittConnectingSecond_suspension f hc hf x
  calc
    _ ↔ e (reducedWittConnectingSecond f hc hf x)=0 := addEquiv_zero_iff e _
    _ ↔ δ₀ (bB x)=0 := Iff.of_eq (congrArg (fun z => z=0) hδ)
    _ ↔ ∃ y, doubleSuspensionWittMap f hc y=bB x :=
      reducedWittConnecting_exact_at_suspension (suspensionMap f hc) (suspensionMap_continuous f hc)
        (suspensionMap_surjective f hc hf) (bB x)
    _ ↔ _ := addEquiv_range_transport bA bB (doubleSuspensionWittMap f hc) (reducedRationalWittMap f)
      (pathBottEquiv_natural f hc zero_lt_one) x

theorem reducedWittConnectingSecond_exact_at_suspended_ideal (hf : Function.Surjective f)
    (x : ReducedRationalWitt (PathSuspension (nonUnitalKernel f))) :
    reducedRationalWittMap (suspensionIdealInclusion f) x=0 ↔
      ∃ y : ReducedRationalWitt B, reducedWittConnectingSecond f hc hf y=x := by
  let e := reducedRationalWittEquiv (suspensionKernelEquiv f hc)
  let b := pathBottEquiv (A:=B) (δ:=1) zero_lt_one
  let g := suspensionMap f hc
  let i := nonUnitalKernelInclusion g
  let δ₀ := reducedWittConnecting g (suspensionMap_continuous f hc) (suspensionMap_surjective f hc hf)
  have hi : reducedRationalWittMap i (e x)=reducedRationalWittMap (suspensionIdealInclusion f) x :=
    reducedWittMap_comp_apply_eq (NonUnitalStarAlgHom.ofClass (suspensionKernelEquiv f hc))
      i (suspensionIdealInclusion f) (suspensionIdealInclusion_factor f hc) x
  calc
    _ ↔ reducedRationalWittMap i (e x)=0 := Iff.of_eq (congrArg (fun z => z=0) hi.symm)
    _ ↔ ∃ y, δ₀ y=e x := reducedWittConnecting_exact_at_ideal g
      (suspensionMap_continuous f hc) (suspensionMap_surjective f hc hf) (e x)
    _ ↔ _ := addEquiv_range_transport b e δ₀ (reducedWittConnectingSecond f hc hf)
      (fun y => (reducedWittConnectingSecond_suspension f hc hf y).symm) x

end Novikov.Banach
