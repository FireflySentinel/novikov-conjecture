module

public import Novikov.BanachExactTransport

@[expose] public section

noncomputable section

open scoped Classical ZeroAtInfty

namespace Novikov.Banach

open Novikov.KK LTheory

section OddComparison

variable {A B : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]

def oddPathWittEquiv (e : ReducedProjectiveRationalL A 1 ≃+ ReducedRationalWitt C₀(ℝ,A))
    (k : ℤ) : ReducedRationalWitt (PathSuspension A)≃+ReducedProjectiveRationalL A (1+2*k) :=
  (pathSuspensionWittEquiv (A:=A)).trans (e.symm.trans (reducedComplexProjectiveLOddEquiv A k).toAddEquiv)

def oddSuspensionMapNatural (f : A →⋆ₙₐ[ℂ] B) (hc : Continuous f)
    (e : ReducedProjectiveRationalL A 1 ≃+ ReducedRationalWitt C₀(ℝ,A))
    (e' : ReducedProjectiveRationalL B 1 ≃+ ReducedRationalWitt C₀(ℝ,B)) : Prop :=
  ∀ z, e' (reducedProjectiveRationalLMap f 1 z)=reducedRationalWittMap (postcomposeC0 f hc) (e z)

theorem oddPathWittEquiv_natural
    (e : ReducedProjectiveRationalL A 1 ≃+ ReducedRationalWitt C₀(ℝ,A))
    (e' : ReducedProjectiveRationalL B 1 ≃+ ReducedRationalWitt C₀(ℝ,B))
    (f : A→⋆ₙₐ[ℂ] B) (hc : Continuous f)
    (h : oddSuspensionMapNatural f hc e e')
    (k : ℤ) (x : ReducedRationalWitt (PathSuspension A)) :
    reducedProjectiveRationalLMap f (1+2*k) (oddPathWittEquiv e k x)=
      oddPathWittEquiv e' k (reducedRationalWittMap (suspensionMap f hc) x) := by
  let z := e.symm (pathSuspensionWittEquiv (A:=A) x)
  let q := reducedRationalWittMap (postcomposeC0 (T:=ℝ) f hc)
  have he : e z=pathSuspensionWittEquiv (A:=A) x := e.apply_symm_apply _
  have hz : reducedProjectiveRationalLMap f 1 z =
      e'.symm (pathSuspensionWittEquiv (A:=B) (reducedRationalWittMap (suspensionMap f hc) x)) := by
    apply e'.injective
    calc
      _ = q (e z) := h z
      _ = q (pathSuspensionWittEquiv (A:=A) x) := congrArg q he
      _ = _ := (pathSuspensionWittEquiv_natural f hc x).symm.trans (e'.apply_symm_apply _).symm
  change reducedProjectiveRationalLMap f (1+2*k) (reducedComplexProjectiveLOddEquiv A k z)=
    reducedComplexProjectiveLOddEquiv B k (e'.symm (pathSuspensionWittEquiv (A:=B)
      (reducedRationalWittMap (suspensionMap f hc) x)))
  exact (reducedComplexProjectiveLOddEquiv_natural f k z).trans
    (congrArg (reducedComplexProjectiveLOddEquiv B k) hz)

end OddComparison

private theorem transportedAddMaps_exact_congr {X Y Z X' Y' Z' : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
    (e : X ≃+ X') (e' : Y ≃+ Y') (e'' : Z ≃+ Z')
    (f : X →+ Y) (g : Y →+ Z) {f' : X' →+ Y'} {g' : Y' →+ Z'}
    (hf : transportedAddMap e e' f=f') (hg : transportedAddMap e' e'' g=g')
    (h : ∀ y, g y=0 ↔ ∃ x, f x=y) (y : Y') : g' y=0 ↔ ∃ x, f' x=y := by
  rw [← hf,← hg]
  exact transportedAddMaps_exact e e' e'' f g h y

section Extension

variable {A B : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B] [CompleteSpace B]
  (f : A→⋆ₙₐ[ℂ] B) (hc : Continuous f) (hf : Function.Surjective f)

variable
  (eI : ∀ k : ℤ, ReducedRationalWitt (PathSuspension (nonUnitalKernel f)) ≃+ ReducedProjectiveRationalL (nonUnitalKernel f) (1+2*k))
  (eA : ∀ k : ℤ, ReducedRationalWitt (PathSuspension A) ≃+ ReducedProjectiveRationalL A (1+2*k))
  (eB : ∀ k : ℤ, ReducedRationalWitt (PathSuspension B) ≃+ ReducedProjectiveRationalL B (1+2*k))

def reducedLConnectingEvenTransport (k : ℤ) :
    ReducedProjectiveRationalL B (2*k)→+ReducedProjectiveRationalL (nonUnitalKernel f) (1+2*(k-1)) :=
  transportedAddMap (reducedWittEvenEquiv B k).toAddEquiv (eI (k-1)) (reducedWittConnectingSecond f hc hf)

def reducedLConnectingOddTransport (k : ℤ) :
    ReducedProjectiveRationalL B (1+2*k)→+ReducedProjectiveRationalL (nonUnitalKernel f) (2*k) :=
  transportedAddMap (eB k) (reducedWittEvenEquiv (nonUnitalKernel f) k).toAddEquiv
    (reducedWittConnecting f hc hf)

variable
  (hI : ∀ k z, reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (1+2*k) (eI k z)=
    eA k (reducedRationalWittMap (suspensionIdealInclusion f) z))
  (hF : ∀ k z, reducedProjectiveRationalLMap f (1+2*k) (eA k z)=
    eB k (reducedRationalWittMap (suspensionMap f hc) z))

include hF in
theorem reducedLConnectingOddTransport_exact_at_quotient (k : ℤ)
    (x : ReducedProjectiveRationalL B (1+2*k)) :
    reducedLConnectingOddTransport f hc hf eB k x=0 ↔
      ∃ y : ReducedProjectiveRationalL A (1+2*k), reducedProjectiveRationalLMap f (1+2*k) y=x := by
  have he := transportedAddMap_eq_of_natural (eA k) (eB k)
    (reducedRationalWittMap (suspensionMap f hc))
    (reducedProjectiveRationalLMap f (1+2*k)).toAddMonoidHom
    (fun z => hF k z)
  exact transportedAddMaps_exact_congr (eA k) (eB k) (reducedWittEvenEquiv (nonUnitalKernel f) k).toAddEquiv
    (reducedRationalWittMap (suspensionMap f hc)) (reducedWittConnecting f hc hf) he rfl
    (reducedWittConnecting_exact_at_suspension f hc hf) x

theorem reducedLConnectingOddTransport_exact_at_ideal (k : ℤ)
    (x : ReducedProjectiveRationalL (nonUnitalKernel f) (2*k)) :
    reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (2*k) x=0 ↔
      ∃ y : ReducedProjectiveRationalL B (1+2*k), reducedLConnectingOddTransport f hc hf eB k y=x := by
  have he := transportedAddMap_eq_of_natural (reducedWittEvenEquiv (nonUnitalKernel f) k).toAddEquiv
    (reducedWittEvenEquiv A k).toAddEquiv
    (reducedRationalWittMap (nonUnitalKernelInclusion f))
    (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (2*k)).toAddMonoidHom
    (fun z => reducedWittEvenEquiv_natural (nonUnitalKernelInclusion f) k z)
  exact transportedAddMaps_exact_congr (eB k) (reducedWittEvenEquiv (nonUnitalKernel f) k).toAddEquiv
    (reducedWittEvenEquiv A k).toAddEquiv (reducedWittConnecting f hc hf)
    (reducedRationalWittMap (nonUnitalKernelInclusion f)) rfl he
    (reducedWittConnecting_exact_at_ideal f hc hf) x

theorem reducedLConnectingEvenTransport_exact_at_quotient (k : ℤ)
    (x : ReducedProjectiveRationalL B (2*k)) :
    reducedLConnectingEvenTransport f hc hf eI k x=0 ↔
      ∃ y : ReducedProjectiveRationalL A (2*k), reducedProjectiveRationalLMap f (2*k) y=x := by
  have he := transportedAddMap_eq_of_natural (reducedWittEvenEquiv A k).toAddEquiv
    (reducedWittEvenEquiv B k).toAddEquiv (reducedRationalWittMap f)
    (reducedProjectiveRationalLMap f (2*k)).toAddMonoidHom
    (fun z => reducedWittEvenEquiv_natural f k z)
  exact transportedAddMaps_exact_congr (reducedWittEvenEquiv A k).toAddEquiv
    (reducedWittEvenEquiv B k).toAddEquiv (eI (k-1))
    (reducedRationalWittMap f) (reducedWittConnectingSecond f hc hf) he rfl
    (reducedWittConnectingSecond_exact_at_quotient f hc hf) x

include hI in
theorem reducedLConnectingEvenTransport_exact_at_ideal (k : ℤ)
    (x : ReducedProjectiveRationalL (nonUnitalKernel f) (1+2*(k-1))) :
    reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (1+2*(k-1)) x=0 ↔
      ∃ y : ReducedProjectiveRationalL B (2*k), reducedLConnectingEvenTransport f hc hf eI k y=x := by
  have he := transportedAddMap_eq_of_natural (eI (k-1)) (eA (k-1))
    (reducedRationalWittMap (suspensionIdealInclusion f))
    (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (1+2*(k-1))).toAddMonoidHom
    (fun z => hI (k-1) z)
  exact transportedAddMaps_exact_congr (reducedWittEvenEquiv B k).toAddEquiv (eI (k-1))
    (eA (k-1)) (reducedWittConnectingSecond f hc hf)
    (reducedRationalWittMap (suspensionIdealInclusion f)) rfl he
    (reducedWittConnectingSecond_exact_at_suspended_ideal f hc hf) x

include hI hF hf in
theorem reducedProjectiveRationalL_odd_kernel_exact_transport (k : ℤ)
    (x : ReducedProjectiveRationalL A (1+2*k)) :
    reducedProjectiveRationalLMap f (1+2*k) x=0 ↔
      ∃ y : ReducedProjectiveRationalL (nonUnitalKernel f) (1+2*k),
        reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (1+2*k) y=x := by
  have he := transportedAddMap_eq_of_natural (eA k) (eB k)
    (reducedRationalWittMap (suspensionMap f hc))
    (reducedProjectiveRationalLMap f (1+2*k)).toAddMonoidHom
    (fun z => hF k z)
  have hi := transportedAddMap_eq_of_natural (eI k) (eA k)
    (reducedRationalWittMap (suspensionIdealInclusion f))
    (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (1+2*k)).toAddMonoidHom
    (fun z => hI k z)
  exact transportedAddMaps_exact_congr (eI k) (eA k) (eB k)
    (reducedRationalWittMap (suspensionIdealInclusion f)) (reducedRationalWittMap (suspensionMap f hc)) hi he
    (suspensionIdealWitt_exact f hc hf) x

end Extension

end Novikov.Banach
