module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section

namespace Novikov

open scoped Matrix.Norms.Operator NNReal

variable {X A : Type*} [Fintype X] [NormedAddCommGroup A]

structure Majorant (T : Matrix (X × X) (X × X) A) where
  ι : Type
  [finite : Fintype ι]
  left : ι → Matrix X X ℝ
  right : ι → Matrix X X ℝ
  left_nonneg : ∀ i x u, 0 ≤ left i x u
  right_nonneg : ∀ i y v, 0 ≤ right i y v
  bound : ∀ x u y v, ‖T (x, v) (u, y)‖ ≤ ∑ i, left i x u * right i y v

attribute [instance] Majorant.finite

def Majorant.cost {T : Matrix (X × X) (X × X) A} (M : Majorant T) : ℝ :=
  ∑ i, ‖M.left i‖ * ‖M.right i‖

def domNorm (T : Matrix (X × X) (X × X) A) : ℝ :=
  ⨅ M : Majorant T, M.cost

end Novikov
