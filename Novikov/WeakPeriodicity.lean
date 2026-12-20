module

public import Novikov.KKBott
public import Bost.KK.SuspensionIteration
public import Novikov.WeakDescent

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.MeyerNest

namespace Novikov.KK

universe u

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    {X Y : Obj.{u} ℂ G}

local notation "L" => (F0Lift (G:=G))
local notation "S" => (suspension (𝕜:=ℂ) (G:=G))

theorem weak_iterated_suspension {f : X ⟶ Y} (h : WeakMap f) (n : ℕ) :
    WeakMap ((functorIterate (S) n).map f) := by
  induction n generalizing X Y with
  | zero => exact h
  | succ n ih => exact ih (weak_suspension h)

theorem F0Lift_inverts {f : X ⟶ Y} (h : WeakMap f) : IsIso ((L).map f) := by
  let e := F0LiftBottIso.{0,u} (G:=G) (δ := 1) zero_lt_one
  apply (NatIso.isIso_map_iff e f).mpr
  apply (NatIso.isIso_map_iff (Functor.isoWhiskerRight (suspensionNCurryIso 1) (L)) f).mpr
  exact suspendedF0Lift_inverts (weak_suspension h)

theorem F0Lift_inverts_suspensions {f : X ⟶ Y} (h : WeakMap f) (n : ℕ) :
    IsIso ((L).map ((suspensionN n).map f)) := by
  apply (NatIso.isIso_map_iff (Functor.isoWhiskerRight (suspensionIterateIso n) (L)) f).mpr
  exact F0Lift_inverts (weak_iterated_suspension h n)

end Novikov.KK
