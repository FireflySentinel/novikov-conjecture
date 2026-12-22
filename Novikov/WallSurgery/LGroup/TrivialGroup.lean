module

public import Novikov.WallSurgery.LGroup.Simple
public import Novikov.WhiteheadGroup.BassHellerSwan

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix MonoidAlgebra
open scoped Matrix

variable {π : Type*} [Group π] [Subsingleton π] {w : π →* ℤˣ}

theorem whiteheadGroup_eq_zero_of_subsingleton (x : WhiteheadGroup π) : x = 0 := by
  set f : π →* Multiplicative (Fin 0 → ℤ) := 1
  set g : Multiplicative (Fin 0 → ℤ) →* π := 1
  have h : WhiteheadGroup.map g (WhiteheadGroup.map f x) = x := by
    rw [WhiteheadGroup.map_map, show g.comp f = MonoidHom.id π from
      MonoidHom.ext fun _ => Subsingleton.elim _ _, WhiteheadGroup.map_id]
  rw [← h, WhiteheadGroup.freeAbelian_eq_zero 0 (WhiteheadGroup.map f x), map_zero]

theorem mem_simpleGL_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : GL ι (OrientedGroupRing w)) : A ∈ simpleGL ι :=
  (mem_simpleGL_iff_mk (Fintype.equivFin ι) A).2 (whiteheadGroup_eq_zero_of_subsingleton _)

def trivialRingEquiv (w : π →* ℤˣ) : OrientedGroupRing w ≃+* ℤ :=
  (OrientedGroupRing.toGroupRing (w := w)).trans (MonoidAlgebra.uniqueRingEquiv π)

theorem star_eq_self_of_subsingleton (x : OrientedGroupRing w) : star x = x := by
  change (OrientedGroupRing.bar w (OrientedGroupRing.toGroupRing x)).unop =
    OrientedGroupRing.toGroupRing x
  set y : MonoidAlgebra ℤ π := OrientedGroupRing.toGroupRing x
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, MulOpposite.unop_add, ha, hb]
  | single g n =>
    rw [OrientedGroupRing.bar_single, MulOpposite.unop_op, Subsingleton.elim g⁻¹ g,
      Subsingleton.elim g 1, map_one, Units.val_one, one_mul]

end Novikov.Wall
