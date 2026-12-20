module

public import Novikov.BanachSixTerm
public import Novikov.BanachEven
public import Novikov.BanachPeriodicityAll
public import Novikov.BanachSuspendedWittStages

@[expose] public section

noncomputable section

open scoped Classical ZeroAtInfty

namespace Novikov.Banach

section Additive

variable {X Y Z X' Y' Z' : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']

def transportedAddMap (e : X≃+X') (e' : Y≃+Y') (f : X→+Y) : X'→+Y' :=
  e'.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)

theorem transportedAddMap_apply (e : X≃+X') (e' : Y≃+Y') (f : X→+Y) (x : X) :
    transportedAddMap e e' f (e x)=e' (f x) := by
  change e' (f (e.symm (e x)))=_
  rw [AddEquiv.symm_apply_apply]

theorem transportedAddMap_eq_of_natural (e : X≃+X') (e' : Y≃+Y') (f : X→+Y) (g : X'→+Y')
    (h : ∀ x, g (e x)=e' (f x)) : transportedAddMap e e' f=g := by
  ext x'
  obtain ⟨x,rfl⟩ := e.surjective x'
  rw [transportedAddMap_apply,h]

theorem transportedAddMaps_exact (e : X≃+X') (e' : Y≃+Y') (e'' : Z≃+Z')
    (f : X→+Y) (g : Y→+Z) (h : ∀ y, g y=0 ↔ ∃ x, f x=y) (y' : Y') :
    transportedAddMap e' e'' g y'=0 ↔ ∃ x',transportedAddMap e e' f x'=y' := by
  obtain ⟨y,rfl⟩ := e'.surjective y'
  rw [transportedAddMap_apply,← addEquiv_zero_iff e'',h]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨e x,(transportedAddMap_apply e e' f x).trans (congrArg e' hx)⟩
  · rintro ⟨x',hx'⟩
    obtain ⟨x,rfl⟩ := e.surjective x'
    exact ⟨x,e'.injective ((transportedAddMap_apply e e' f x).symm.trans hx')⟩

end Additive

section DirectLimit

variable {I : Type*} [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]
  {V : I→Type*} [∀ i, AddCommGroup (V i)] {X : Type*} [AddCommGroup X]
  (t : ∀ i j, i≤j → V i→+V j) (a : ∀ i, V i→+X)
  (h : ∀ i j hij v, a j (t i j hij v)=a i v)

def directLimitMapFromStages : AddCommGroup.DirectLimit V t→+X :=
  AddCommGroup.DirectLimit.lift V t X a h

omit [Nonempty I] [IsDirectedOrder I] in
theorem directLimitMapFromStages_of (i : I) (v : V i) :
    directLimitMapFromStages t a h (AddCommGroup.DirectLimit.of V t i v)=a i v :=
  AddCommGroup.DirectLimit.lift_of (G:=V) (f:=t) X a h i v

def directLimitEquivFromStages
    (hLift : ∀ x, ∃ i, ∃ v : V i, a i v=x)
    (hZero : ∀ i (v : V i), a i v=0 → ∃ j, ∃ hij : i≤j, t i j hij v=0) :
    AddCommGroup.DirectLimit V t≃+X := by
  apply AddEquiv.ofBijective (directLimitMapFromStages t a h)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i v =>
      rw [directLimitMapFromStages_of] at hx
      obtain ⟨j,hij,hv⟩ := hZero i v hx
      rw [← AddCommGroup.DirectLimit.of_f (G:=V) (f:=t) hij v,hv,map_zero]
  · intro x
    obtain ⟨i,v,hv⟩ := hLift x
    exact ⟨AddCommGroup.DirectLimit.of V t i v,(directLimitMapFromStages_of t a h i v).trans hv⟩

theorem directLimitEquivFromStages_of
    (hLift : ∀ x, ∃ i, ∃ v : V i, a i v=x)
    (hZero : ∀ i (v : V i), a i v=0 → ∃ j, ∃ hij : i≤j, t i j hij v=0)
    (i : I) (v : V i) :
    directLimitEquivFromStages t a h hLift hZero (AddCommGroup.DirectLimit.of V t i v)=a i v :=
  directLimitMapFromStages_of t a h i v

end DirectLimit

section Suspension

open Novikov.KK

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]

def pathSuspensionWittEquiv : ReducedRationalWitt (PathSuspension A)≃+ReducedRationalWitt C₀(ℝ,A) :=
  reducedRationalWittEquiv (pathSuspensionC0Equiv (A:=A))

theorem pathSuspensionWittEquiv_natural (f : A→⋆ₙₐ[ℂ] B) (hc : Continuous f)
    (x : ReducedRationalWitt (PathSuspension A)) :
    pathSuspensionWittEquiv (A:=B) (reducedRationalWittMap (suspensionMap f hc) x)=
      reducedRationalWittMap (postcomposeC0 f hc) (pathSuspensionWittEquiv (A:=A) x) :=
  reducedWittEquiv_natural_of_commute (suspensionMap f hc) (postcomposeC0 f hc)
    (pathSuspensionC0Equiv (A:=A)) (pathSuspensionC0Equiv (A:=B))
    (NonUnitalStarAlgHom.ext (pathSuspensionC0Equiv_natural f hc)) x

end Suspension

end Novikov.Banach
