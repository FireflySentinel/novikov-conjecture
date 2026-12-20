module

public import Novikov.BanachPeriodicityAll
public import Novikov.BottReducedSuspension
public import Novikov.LFormationSuspensionUnitization
public import Novikov.VanishingTheorem

@[expose] public section

noncomputable section

open Bost TopologicalSpace Filter
open scoped ZeroAtInfty

namespace Novikov

open Cut BottPeriodicity

section WittSuspensions

variable (R : Type) [NonUnitalNormedRing R] [NormedSpace ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
  [StarRing R] [StarModule ℂ R] [ContinuousStar R] [CompleteSpace R]

private def reparametrizeSuspension {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : C₀(Y,R) ≃⋆ₐ[ℂ] C₀(X,R) where
  toFun a := a.comp h.toCocompactMap
  invFun a := a.comp h.symm.toCocompactMap
  left_inv a := ZeroAtInftyContinuousMap.ext fun x => congrArg a (h.apply_symm_apply x)
  right_inv a := ZeroAtInftyContinuousMap.ext fun x => congrArg a (h.symm_apply_apply x)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

private def zeroSuspensionEquiv : C₀(Fin 0 → ℝ,R) ≃⋆ₐ[ℂ] R where
  toFun a := a default
  invFun r := ⟨ContinuousMap.const _ r,by rw [cocompact_eq_bot]; exact tendsto_bot⟩
  left_inv a := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change a default=a x
    exact congrArg a (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

local notation "S₀" n => C₀(Fin n → ℝ,R)

private def euclideanWittBott (n : ℕ) :
    ReducedRationalWitt (S₀ n) ≃+ ReducedRationalWitt (S₀ (2+n)) := by
  letI : ContinuousStar (S₀ n) := Banach.suspensionContinuousStar
  let e : (Fin (2+n) → ℝ) ≃ₜ ((ℝ × ℝ) × (Fin n → ℝ)) :=
    (euclideanProductHomeomorph 2 n).trans
      ((Homeomorph.finTwoArrow (X:=ℝ)).prodCongr (Homeomorph.refl _))
  exact (reducedBottSuspensionEquiv (A:=S₀ n) (δ:=1) zero_lt_one).trans
    ((reducedRationalWittEquiv (c0ProductEquiv (X:=ℝ×ℝ) (Y:=Fin n→ℝ) (E:=R))).symm.trans
      (reducedRationalWittEquiv (reparametrizeSuspension R e)))

private theorem suspendedWitt_all
    (h₀ : Subsingleton (ReducedRationalWitt R))
    (h₁ : Subsingleton (ReducedRationalWitt C₀(ℝ,R))) (n : ℕ) :
    Subsingleton (ReducedRationalWitt (onePointVanishing (Fin n → ℝ) R)) := by
  have h (m : ℕ) : Subsingleton (ReducedRationalWitt (S₀ m)) := by
    induction m using Nat.twoStepInduction with
    | zero =>
      let : Subsingleton (ReducedRationalWitt R) := h₀
      exact (reducedRationalWittEquiv (zeroSuspensionEquiv R)).injective.subsingleton
    | one =>
      let : Subsingleton (ReducedRationalWitt C₀(ℝ,R)) := h₁
      exact (reducedRationalWittEquiv (reparametrizeSuspension R
        (Homeomorph.funUnique (Fin 1) ℝ))).symm.injective.subsingleton
    | more m hm _ =>
      let : Subsingleton (ReducedRationalWitt (S₀ m)) := hm
      rw [Nat.add_comm m 2]
      exact (euclideanWittBott R m).symm.injective.subsingleton
  let : Subsingleton (ReducedRationalWitt (S₀ n)) := h n
  exact (reducedRationalWittEquiv (onePointVanishingEquivC0 (Y:=Fin n→ℝ) (E:=R))).injective.subsingleton

end WittSuspensions

section Parity

variable (R : Type) [NonUnitalRing R] [StarRing R] [Module ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R]

private theorem reducedProjectiveVanishing_iff :
    (∀ n : ℤ, Subsingleton (ReducedProjectiveRationalL R n)) ↔
      Subsingleton (ReducedRationalWitt R) ∧ Subsingleton (ReducedProjectiveRationalL R 1) := by
  constructor
  · intro h
    exact ⟨(reducedWittSymmetricLEquiv R).toEquiv.subsingleton_congr.mpr (h 0),h 1⟩
  · rintro ⟨h₀,h₁⟩ n
    by_cases hn : n % 2 = 0
    · rw [show n=2*(n/2) by omega]
      exact ((reducedWittSymmetricLEquiv R).trans
        (reducedComplexProjectiveLEvenEquiv R (n/2))).toEquiv.subsingleton_congr.mp h₀
    · rw [show n=1+2*(n/2) by omega]
      exact (Banach.reducedComplexProjectiveLOddEquiv R (n/2)).toEquiv.subsingleton_congr.mp h₁

end Parity

theorem vanishing
    (G : Type) [Group G] [Countable G]
    (A : Type) [NonUnitalCStarAlgebra A] [SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] :
    (∀ H : Subgroup G, Finite H →
      ∀ j : ℤ, Subsingleton (ReducedProjectiveRationalL (CrossedProduct (α.restrict H.subtype)) j)) →
    ∀ j : ℤ, Subsingleton (ReducedProjectiveRationalL (CrossedProduct α) j) := by
  intro h
  have hFinite (n : ℕ) (H : Subgroup G) (hH : Finite H) :
      Subsingleton (ReducedRationalWitt
        (onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype)))) := by
    let R := CrossedProduct (α.restrict H.subtype)
    have hH' := (reducedProjectiveVanishing_iff R).mp (h H hH)
    let : Subsingleton (ReducedProjectiveRationalL R 1) := hH'.2
    exact suspendedWitt_all R hH'.1 (reducedOddSuspensionEquiv R).symm.injective.subsingleton n
  apply (reducedProjectiveVanishing_iff (CrossedProduct α)).mpr
  refine ⟨vanishing_degree_zero α hFinite,?_⟩
  let R := CrossedProduct α
  let : Subsingleton (ReducedRationalWitt (onePointVanishing (Fin 1→ℝ) R)) :=
    vanishing_euclidean_suspensions α hFinite 1
  let e : ReducedRationalWitt (onePointVanishing (Fin 1→ℝ) R) ≃+ ReducedRationalWitt C₀(ℝ,R) :=
    (reducedRationalWittEquiv (onePointVanishingEquivC0 (Y:=Fin 1→ℝ) (E:=R))).trans
      (reducedRationalWittEquiv (reparametrizeSuspension R (Homeomorph.funUnique (Fin 1) ℝ).symm))
  exact ((reducedOddSuspensionEquiv R).trans e.symm).injective.subsingleton

end Novikov
