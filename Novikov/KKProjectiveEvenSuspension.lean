module

public import Novikov.KKC0Witt
public import Novikov.KKProjective
public import Novikov.RationalWittLComparison

@[expose] public section

noncomputable section

open scoped ZeroAtInfty
open Bost Bost.Statement Bost.Analytic

namespace Novikov.KK

variable {G A Y : Type} [Group G] [NonUnitalCStarAlgebra A]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

local notation "P" => CrossedProduct (c0Action (X := Y) α)
local notation "Q" => C₀(Y,CrossedProduct α)

theorem crossedC0ProjectiveEven_bijective (k : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (crossedC0Comparison (X := Y) α) (2*k)) := by
  let f := crossedC0Comparison (X := Y) α
  let eP := reducedWittSymmetricLEquiv P
  let eQ := reducedWittSymmetricLEquiv Q
  have hn (x : ReducedRationalWitt P) :
      reducedProjectiveRationalLMap f 0 (eP x)=eQ (reducedRationalWittMap f x) :=
    reducedWittToSymmetricL_natural f x
  have hb₀ : Function.Bijective (reducedProjectiveRationalLMap f 0) := by
    have hb := eQ.bijective.comp (crossedC0ReducedWittEquiv (Y := Y) α).bijective
    have h : (reducedProjectiveRationalLMap f 0) ∘ eP = eQ ∘ crossedC0ReducedWittEquiv (Y := Y) α :=
      funext hn
    rw [← h] at hb
    refine ⟨?_,Function.Surjective.of_comp hb.surjective⟩
    intro x y hxy
    obtain ⟨a,rfl⟩ := eP.surjective x
    obtain ⟨b,rfl⟩ := eP.surjective y
    exact congrArg eP (hb.injective hxy)
  let T := reducedComplexProjectiveLPeriodicity P
  let U := reducedComplexProjectiveLPeriodicity Q
  have hnat (n : ℤ) : (reducedProjectiveRationalLMap f (n+2)) ∘ T n =
      U n ∘ reducedProjectiveRationalLMap f n :=
    funext fun x => DFunLike.congr_fun (reducedComplexProjectiveLPeriodicity_natural P f n) x
  have hstep (n : ℤ) :
      Function.Bijective (reducedProjectiveRationalLMap f (n+2)) ↔
        Function.Bijective (reducedProjectiveRationalLMap f n) := by
    have h₁ : Function.Bijective (reducedProjectiveRationalLMap f (n+2)) ↔
      Function.Bijective ((reducedProjectiveRationalLMap f (n+2)) ∘ T n) := by
      constructor
      · intro h
        exact h.comp (T n).bijective
      · intro h
        refine ⟨?_,Function.Surjective.of_comp h.surjective⟩
        intro a b he
        obtain ⟨a,rfl⟩ := (T n).surjective a
        obtain ⟨b,rfl⟩ := (T n).surjective b
        exact congrArg (T n) (h.injective he)
    have h₂ : Function.Bijective (reducedProjectiveRationalLMap f n) ↔
      Function.Bijective (U n ∘ reducedProjectiveRationalLMap f n) := by
      constructor
      · intro h
        exact (U n).bijective.comp h
      · intro h
        refine ⟨Function.Injective.of_comp h.injective,?_⟩
        intro a
        obtain ⟨b,hb⟩ := h.surjective (U n a)
        exact ⟨b,(U n).injective hb⟩
    exact h₁.trans ((Iff.of_eq (congrArg Function.Bijective (hnat n))).trans h₂.symm)
  have h (j : ℤ) : Function.Bijective (reducedProjectiveRationalLMap f (2*j)) ↔
      Function.Bijective (reducedProjectiveRationalLMap f (2*(j+1))) := by
    rw [show 2*(j+1)=2*j+2 by omega]
    exact (hstep (2*j)).symm
  induction k using Int.induction_on with
  | zero => exact hb₀
  | succ j ih => exact (h j).mp ih
  | pred j ih =>
    have hh := h (-(j : ℤ)-1)
    rw [sub_add_cancel] at hh
    exact hh.mpr ih

end Novikov.KK
