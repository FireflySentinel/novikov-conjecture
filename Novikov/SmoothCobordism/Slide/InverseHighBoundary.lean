module

public import Novikov.SmoothCobordism.Slide.InverseHighCoreStep

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

def boundaryMap {X E : Type u} [TopologicalSpace X] [TopologicalSpace E] (p : C(E, X))
    {A U S Y : Set X} (hAU : A ⊆ U) (hUY : U ⊆ Y) (hSY : S ⊆ Y) (q : ℕ)
    (w : Relative.Homology ℤ (sublevelPair p U S) (q + 3)) :
    Relative.Homology ℤ (sublevelPair p A U) (q + 2) :=
  connectingDeg (shortExact_triple p hAU hUY) (q + 2) (q + 3) rfl
    ((tripleIn p (A := U) hSY).homologyMap (q + 3) w)

theorem boundaryMap_add {X E : Type u} [TopologicalSpace X] [TopologicalSpace E] (p : C(E, X))
    {A U S Y : Set X} (hAU : A ⊆ U) (hUY : U ⊆ Y) (hSY : S ⊆ Y) (q : ℕ)
    (v w : Relative.Homology ℤ (sublevelPair p U S) (q + 3)) :
    boundaryMap p hAU hUY hSY q (v + w) =
      boundaryMap p hAU hUY hSY q v + boundaryMap p hAU hUY hSY q w := by
  unfold boundaryMap
  rw [map_add, map_add]

theorem boundaryMap_translate {X E π : Type u} [TopologicalSpace X] [TopologicalSpace E] [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, X)) (hπ : ∀ (g : π) x, p (g • x) = p x)
    {A U S Y : Set X} (hAU : A ⊆ U) (hUY : U ⊆ Y) (hSY : S ⊆ Y) (q : ℕ) (g : π)
    (w : Relative.Homology ℤ (sublevelPair p U S) (q + 3)) :
    boundaryMap p hAU hUY hSY q (translateHom p hπ U S (q + 3) g w) =
      translateHom p hπ A U (q + 2) g (boundaryMap p hAU hUY hSY q w) := by
  have h : (tripleIn p (A := U) hSY).homologyMap (q + 3) (translateHom p hπ U S (q + 3) g w) =
      translateHom p hπ U Y (q + 3) g ((tripleIn p (A := U) hSY).homologyMap (q + 3) w) :=
    translate_natural p hπ (stepMap p hSY) (mapsTo_stepMap p hSY) (fun _ _ => rfl) g (q + 3) w
  refine (congrArg (connectingDeg (shortExact_triple p hAU hUY) (q + 2) (q + 3) rfl) h).trans ?_
  exact connecting_translate p hπ hAU hUY (q + 2) g _

theorem range_of_basis_boundary {π H₁ H α : Type*} [Group π] [AddCommGroup H₁] [AddCommGroup H]
    (T₁ : π →* Module.End ℤ H₁) (T : π →* Module.End ℤ H) (β : α → H₁)
    (hβ : Bijective (Finsupp.linearCombination ℤ fun w : π × α => T₁ w.1 (β w.2)))
    (D : H₁ →+ H) (hD : ∀ g v, D (T₁ g v) = T g (D v)) (s : α → H) (a : α → π)
    (n : α → ℤˣ) (h : ∀ i, D (β i) = (n i : ℤ) • T (a i) (s i)) :
    (∀ t, (∃ v, Finsupp.linearCombination ℤ (fun w : π × α => T w.1 (s w.2)) v = t) ↔
        ∃ v, D v = t) ∧
      (Injective D → Injective (Finsupp.linearCombination ℤ fun w : π × α => T w.1 (s w.2))) := by
  obtain ⟨e, he⟩ := exists_rescale T s (fun i => D (β i)) a n h
  have hLC : ∀ w, Finsupp.linearCombination ℤ (fun w : π × α => T w.1 (D (β w.2))) w =
      D (Finsupp.linearCombination ℤ (fun w : π × α => T₁ w.1 (β w.2)) w) := by
    intro w
    refine Eq.trans ?_ (Finsupp.apply_linearCombination ℤ D.toIntLinearMap _ w).symm
    exact congrArg (fun F => Finsupp.linearCombination ℤ F w) (funext fun y => (hD _ _).symm)
  have hs : ∀ w, Finsupp.linearCombination ℤ (fun w : π × α => T w.1 (s w.2)) w =
      D (Finsupp.linearCombination ℤ (fun w : π × α => T₁ w.1 (β w.2)) (e.symm w)) := by
    intro w
    rw [← hLC, he, e.apply_symm_apply]
  refine ⟨fun t => ⟨?_, ?_⟩, fun hDi a b hab => ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, (hs w).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hβ.2 v
    refine ⟨e w, ?_⟩
    rw [hs, e.symm_apply_apply]
  · rw [hs, hs] at hab
    exact e.symm.injective (hβ.1 (hDi hab))

end Novikov.SmoothCobordism.Slide.Inverse
