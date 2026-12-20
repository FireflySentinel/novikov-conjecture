module

public import Novikov.VanishingFromTransfer
public import Novikov.VanishingDirected
public import Novikov.BottInjectivity

@[expose] public section

noncomputable section

open Bost WithLp Matrix Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator Topology Pointwise

namespace Novikov.Cut

theorem betaIterationRational_injective {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [StarRing R] [StarModule ℂ R] [ContinuousStar R] [NormedStarGroup R]
    {δ : ℝ} (hδ : 0<δ) (n : ℕ) :
    Function.Injective (betaIterationRational (R:=R) hδ n) :=
  betaIterationRational_injective_of_steps hδ (fun _ => BottPeriodicity.betaRational_injective hδ) n

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]

theorem vanishing_degree_zero_from_transfer
    (hT : ∀ b : HermitianForm (CutAlgebra α), HermitianTransfer b)
    (hFinite : ∀ (n : ℕ) (H : Subgroup G), Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype))))) :
    Subsingleton (ReducedRationalWitt (CrossedProduct α)) := by
  apply reducedWitt_vanishes_of_scalar_forms α
  intro b
  obtain ⟨m,hm,hzero⟩ := hermitianTransfer_beta_zero b (hT b) hFinite
  have hi := betaIterationRational_injective (R:=CutAlgebra α) (show 0<delta m by unfold delta; positivity) m
  apply Eq.symm
  apply sub_eq_zero.mp
  apply hi
  simpa only [map_zero] using hzero

end Novikov.Cut

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]

def subgroupInclusionEquiv (K : Subgroup G) (H : Subgroup K) : H ≃* H.map K.subtype := by
  let f : H →* H.map K.subtype :=
    { toFun := fun h => ⟨h.val.val,⟨h.val,h.property,rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : H.map K.subtype => x.val) he
  · rintro ⟨g,hg⟩
    obtain ⟨k,hk,rfl⟩ := hg
    exact ⟨⟨k,hk⟩,rfl⟩

theorem finite_subgroup_suspensions_restrict
    (hFinite : ∀ (n : ℕ) (H : Subgroup G), Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype)))))
    (K : Subgroup G) (n : ℕ) (H : Subgroup K) (hH : Finite H) :
    Subsingleton (ReducedRationalWitt (onePointVanishing (Fin n→ℝ)
      (CrossedProduct ((α.restrict K.subtype).restrict H.subtype)))) := by
  let f := subgroupInclusionEquiv K H
  let : Finite H := hH
  let : Finite (H.map K.subtype) := Finite.of_surjective f f.surjective
  let β := α.restrict (H.map K.subtype).subtype
  let e := CrossedProduct.domainStarEquiv β f
  have hE : Isometry e := CrossedProduct.domainStarEquiv_isometry β f
  let : Subsingleton (ReducedRationalWitt (onePointVanishing (Fin n→ℝ) (CrossedProduct β))) :=
    hFinite n (H.map K.subtype) inferInstance
  have hE' : Isometry e.symm := by
    intro a b
    simpa only [e.apply_symm_apply] using (hE.edist_eq (e.symm a) (e.symm b)).symm
  exact (reducedRationalWittEquiv (suspensionMapEquiv (Y:=Fin n→ℝ) e hE.continuous
    hE'.continuous)).injective.subsingleton

theorem vanishing_degree_zero_from_fg_transfer
    (hT : ∀ (K : Subgroup G), K.FG → ∀ b : HermitianForm (CutAlgebra (α.restrict K.subtype)), HermitianTransfer b)
    (hFinite : ∀ (n : ℕ) (H : Subgroup G), Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype))))) :
    Subsingleton (ReducedRationalWitt (CrossedProduct α)) := by
  apply CrossedProduct.reducedRationalWitt_vanishes_of_fg_subgroups α
  intro K hK
  exact vanishing_degree_zero_from_transfer (hT K hK) (fun n H hH => finite_subgroup_suspensions_restrict hFinite K n H hH)

end Novikov.Cut
