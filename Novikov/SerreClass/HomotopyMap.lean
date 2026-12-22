module

public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

noncomputable section

open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def genLoopMap {N : Type*} (f : C(X, Y)) (x : X) (p : GenLoop N X x) : GenLoop N Y (f x) :=
  ⟨f.comp p.1, fun t ht => congrArg f (p.2 t ht)⟩

def homotopyGroupMapFun {N : Type*} (f : C(X, Y)) (x : X) :
    HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (genLoopMap f x) fun _ _ h => h.map fun H => H.compContinuousMap f

theorem genLoopMap_transAt {N : Type*} [DecidableEq N] (f : C(X, Y)) (x : X) (i : N)
    (p q : GenLoop N X x) :
    genLoopMap f x (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopMap f x p) (genLoopMap f x q) := by
  apply GenLoop.ext
  intro t
  change f (ite _ _ _) = ite _ _ _
  exact apply_ite f _ _ _

def homotopyGroupMap (f : C(X, Y)) (x : X) (n : ℕ) : π_ (n + 1) X x →* π_ (n + 1) Y (f x) :=
  MonoidHom.mk' (homotopyGroupMapFun f x) fun a b => Quotient.inductionOn₂ a b fun p q => by
    simp only [HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))]
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
      (p := genLoopMap f x p) (q := genLoopMap f x q)).symm
    exact congrArg (fun r => (⟦r⟧ : HomotopyGroup (Fin (n + 1)) Y (f x)))
      (genLoopMap_transAt f x 0 q p)

end Novikov.Serre
