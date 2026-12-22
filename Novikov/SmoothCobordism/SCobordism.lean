module

public import Novikov.SmoothCobordism.Basic
public import Novikov.WhiteheadGroup.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Novikov.SmoothCobordism.Slide.Existence

@[expose] public section

namespace Novikov.SmoothCobordism

universe u

theorem sCobordism {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (hk : 4 ≤ k) (c : RelativeCobordism V V' B)
    [ConnectedSpace c.total] (hc : c.IsHCobordism) (x : c.total)
    (h : Subsingleton (WhiteheadGroup (FundamentalGroup c.total x))) : c.IsProduct := by
  obtain ⟨n, A, hA⟩ := Slide.exists_isPresented hk hc x
  obtain ⟨U, rfl⟩ := hA.isUnit hc
  have hU : WhiteheadGroup.mk U =
      WhiteheadGroup.mk (1 : GL (Fin 0) (MonoidAlgebra ℤ (FundamentalGroup c.total x))) :=
    h.elim _ _
  have hchain := Quot.eqvGen_exact hU
  exact Slide.isProduct_of_isPresented_zero
    ((Slide.isPresented_iff_of_eqvGen hc hchain).mp hA)

end Novikov.SmoothCobordism
