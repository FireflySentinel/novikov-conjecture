module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Subgroup.Actions

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Novikov

universe u

variable {G : Type u} [Group G]

structure Orbit (G : Type u) [Group G] where
  subgroup : Subgroup G

namespace Orbit

@[reducible] instance : Category (Orbit G) where
  Hom a b := (G ⧸ a.subgroup) →[G] (G ⧸ b.subgroup)
  id _ := MulActionHom.id G
  comp f g := g.comp f
  id_comp _ := MulActionHom.ext fun _ => rfl
  comp_id _ := MulActionHom.ext fun _ => rfl
  assoc _ _ _ := MulActionHom.ext fun _ => rfl

def FiniteOrbits (G : Type u) [Group G] : ObjectProperty (Orbit G) :=
  fun K => Finite K.subgroup

abbrev terminal (G : Type u) [Group G] : Orbit G := ⟨⊤⟩

def terminalIsTerminal : IsTerminal (terminal G) := by
  haveI : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun x y => Quotient.inductionOn₂' x y (fun g h => QuotientGroup.eq.mpr (Subgroup.mem_top (g⁻¹ * h)))⟩
  exact IsTerminal.ofUniqueHom
    (fun _ => ⟨fun _ => ((1 : G) : G ⧸ (⊤ : Subgroup G)), fun _ _ => Subsingleton.elim _ _⟩)
    (fun _ _ => MulActionHom.ext fun _ => Subsingleton.elim _ _)

end Orbit

end Novikov
