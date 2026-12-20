module

public import Novikov.FiniteRestrictionVanishing
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public section

noncomputable section

open CategoryTheory Bost.KK Bost.MeyerNest

namespace Novikov.KK

universe u

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    {X Y : Obj.{u} ℂ G}

local notation "L" => (F0Lift (G:=G))
local notation "S" => (suspension (𝕜:=ℂ) (G:=G))

theorem weak_suspension_hom (f : EquivHom X Y) (h : WeakMap (ofHom f)) :
    WeakMap (ofHom f.susp) := by
  intro K hK
  let g := f.pullback K.subtype continuous_subtype_val
  have hi := h.restrict K hK
  have he : (res K).map (ofHom f) = ofHom g :=
    pullback_map_ofHom K.subtype continuous_subtype_val f
  rw [he] at hi
  have : IsIso (ofHom g) := hi
  have hs := (suspension (𝕜:=ℂ) (G:=K)).map_isIso (ofHom g)
  rw [suspension_map_ofHom] at hs
  have he' : (res K).map (ofHom f.susp) =
      ofHom (f.susp.pullback K.subtype continuous_subtype_val) :=
    pullback_map_ofHom K.subtype continuous_subtype_val f.susp
  change IsIso ((res K).map (ofHom f.susp))
  rw [he']
  exact hs

theorem F0Lift_weak_injective (f : EquivHom X Y) (h : WeakMap (ofHom f)) :
    Function.Injective ((L).map (ofHom f)) := by
  have hz := cone_trivialOnFinite f (fun H => by
    have : Finite H.1 := H.2
    exact h.restrict H.1 (Set.toFinite (H.1 : Set G)).isCompact)
  have := hz.F0Lift
  apply (injective_iff_map_eq_zero ((L).map (ofHom f)).hom).mpr
  intro a ha
  obtain ⟨b,rfl⟩ := (F0Lift_cone_exact f a).mp ha
  rw [Subsingleton.elim b 0]
  exact map_zero _

theorem suspendedF0Lift_weak_iso (f : EquivHom X Y) (h : WeakMap (ofHom f)) :
    IsIso (((S) ⋙ (L)).map (ofHom f)) := by
  have hz := cone_trivialOnFinite f (fun H => by
    have : Finite H.1 := H.2
    exact h.restrict H.1 (Set.toFinite (H.1 : Set G)).isCompact)
  have := hz.F0Lift
  change IsIso ((L).map ((S).map (ofHom f)))
  rw [suspension_map_ofHom]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨F0Lift_weak_injective f.susp (weak_suspension_hom f h),?_⟩
  intro a
  exact (F0Lift_susp_exact f a).mp (Subsingleton.elim _ _)

theorem weak_suspension {f : X ⟶ Y} (h : WeakMap f) : WeakMap ((S).map f) := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization f
  have : IsIso r.inv := ⟨⟨ofHom r.θ,r.inv_hom,r.hom_inv⟩⟩
  have he : f = r.inv ≫ ofHom r.η := by rw [← r.fac,← Category.assoc,r.inv_hom,Category.id_comp]
  have hη := weak_suspension_hom _ (h.factor r)
  rw [he,CategoryTheory.Functor.map_comp,suspension_map_ofHom]
  exact (WeakMap.of_iso _).comp hη

theorem suspendedF0Lift_inverts {f : X ⟶ Y} (h : WeakMap f) :
    IsIso ((L).map ((S).map f)) :=
  map_weak_of_hom ((S) ⋙ (L)) (fun g hg => suspendedF0Lift_weak_iso g hg) h

end Novikov.KK
