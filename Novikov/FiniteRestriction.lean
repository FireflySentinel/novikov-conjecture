module

public import NovikovDefinitions.FiniteSubgroup
public import Bost.MeyerNest.WeakMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.MeyerNest

namespace Novikov.KK

universe u

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

abbrev restricted (H : FiniteSubgroup G) : Obj.{u} ℂ G ⥤ Obj.{u} ℂ H.1 := res H.1

def TrivialOnFinite (A : Obj.{u} ℂ G) : Prop :=
  ∀ H : FiniteSubgroup G, IsZero ((restricted H).obj A)

theorem cone_trivialOnFinite {A B : Obj.{u} ℂ G} (f : EquivHom A B)
    (h : ∀ H : FiniteSubgroup G, IsIso ((restricted H).map (ofHom f))) :
    TrivialOnFinite (KKCone.obj f) := by
  have hw : WeakMap (ofHom f) := by
    intro K hK
    exact h ⟨K,hK.finite_of_discrete.to_subtype⟩
  intro H
  have : Finite H.1 := H.2
  exact hw.cone.isZero H.1 (Set.toFinite (H.1 : Set G)).isCompact

end Novikov.KK
