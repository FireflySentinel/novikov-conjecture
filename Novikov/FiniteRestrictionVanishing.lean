module

public import Novikov.FiniteRestriction
public import Novikov.KK
public import Novikov.VanishingTheorem

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost Bost.KK Bost.Criterion
open scoped ZeroAtInfty

namespace Novikov.KK

universe u

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

theorem F0Lift_zero {X : Obj.{u} ℂ G} (h : IsZero X) :
    Subsingleton ((F0Lift (G:=G)).obj X) := by
  let L := F0Lift.{u,0} (G:=G)
  have he := congrArg L.map ((IsZero.iff_id_eq_zero _).mp h)
  rw [L.map_id,L.map_zero] at he
  refine ⟨fun x y => ?_⟩
  have hx := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom he) x
  have hy := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom he) y
  exact hx.trans hy.symm

theorem suspN_zero {X : Obj.{u} ℂ G} (h : IsZero X) (n : ℕ) : IsZero (X.suspN n) := by
  let F : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G := suspensionN n
  have he := congrArg F.map ((IsZero.iff_id_eq_zero _).mp h)
  rw [F.map_id,F.map_zero] at he
  exact (IsZero.iff_id_eq_zero _).mpr he

def suspendedWittEquiv (X : Obj.{u} ℂ G) (n : ℕ) :
    ((F0Lift (G:=G)).obj (X.suspN n)) ≃+
      ReducedRationalWitt (Cut.onePointVanishing (Fin n → ℝ) (CrossedProduct X.alg.action)) :=
  (F0EuclideanSuspensionEquiv n X).trans
    (reducedRationalWittEquiv Cut.onePointVanishingEquivC0).symm

theorem TrivialOnFinite.suspendedWitt {X : Obj.{u} ℂ G} (h : TrivialOnFinite X)
    (n : ℕ) (K : Subgroup G) (hK : Finite K) :
    Subsingleton (ReducedRationalWitt
      (Cut.onePointVanishing (Fin n → ℝ) (CrossedProduct (X.alg.action.restrict K.subtype)))) := by
  have hz : IsZero (X.res K) := h ⟨K,hK⟩
  have hs := F0Lift_zero (suspN_zero hz n)
  exact (suspendedWittEquiv (X.res K) n).symm.injective.subsingleton

theorem TrivialOnFinite.suspendedF0Lift {X : Obj.{u} ℂ G} (h : TrivialOnFinite X)
    (n : ℕ) : Subsingleton ((F0Lift (G:=G)).obj (X.suspN n)) := by
  have := vanishing_euclidean_suspensions X.alg.action h.suspendedWitt n
  exact (suspendedWittEquiv X n).injective.subsingleton

theorem TrivialOnFinite.F0Lift {X : Obj.{u} ℂ G} (h : TrivialOnFinite X) :
    Subsingleton ((F0Lift (G:=G)).obj X) :=
  vanishing_degree_zero X.alg.action h.suspendedWitt

end Novikov.KK
