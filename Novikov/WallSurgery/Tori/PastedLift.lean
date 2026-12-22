module

public import Novikov.WallSurgery.Odd.Relations

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall (OrientedGroupRing)
open _root_.Novikov.WallSurgery.Even (UniversalCover Cover)
open _root_.Novikov.WallSurgery.Odd (offMap)

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}
  {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {φ : C(M, Y)} {ψ : C(N, Y)}

def coverOffOf (l : C(Cover U φ, Cover U ψ)) (K : Set M) (L : Set N)
    (h : ∀ x : Cover U φ, x.1.1 ∉ K → (l x).1.1 ∉ L) :
    C(Cover U (offMap φ K), Cover U (offMap ψ L)) where
  toFun x := Subtype.mk
    ((Subtype.mk (l ⟨(x.1.1.1, x.1.2), x.2⟩).1.1 (h _ x.1.1.2) : ↥Lᶜ),
      (l ⟨(x.1.1.1, x.1.2), x.2⟩).1.2) (l ⟨(x.1.1.1, x.1.2), x.2⟩).2
  continuous_toFun := by
    have hc : Continuous fun x : Cover U (offMap φ K) =>
        (l ⟨(x.1.1.1, x.1.2), x.2⟩ : Cover U ψ) :=
      l.continuous.comp (Continuous.subtype_mk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _)
    exact Continuous.subtype_mk (((continuous_fst.comp (continuous_subtype_val.comp
      hc)).subtype_mk _).prodMk (continuous_snd.comp (continuous_subtype_val.comp hc))) _

theorem coverOffOf_smul (l : C(Cover U φ, Cover U ψ)) (hl : ∀ (g : π) x, l (g • x) = g • l x)
    (K : Set M) (L : Set N) (h : ∀ x : Cover U φ, x.1.1 ∉ K → (l x).1.1 ∉ L) (g : π)
    (x : Cover U (offMap φ K)) : coverOffOf l K L h (g • x) = g • coverOffOf l K L h x := by
  have e := hl g ⟨(x.1.1.1, x.1.2), x.2⟩
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun q => q.1.1) e))
    (congrArg (fun q => q.1.2) e))

end Novikov.WallSurgery.Tori
