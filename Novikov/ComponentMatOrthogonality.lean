module

public import Novikov.ComponentMatInclusion

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type w} (κ : C → I) (d : AdditiveAdjoint C)

set_option backward.isDefEq.respectTransparency false in
theorem componentRowDistinct {c e : I} (h : c≠e) (X : Mat_ C) :
    componentRowInclusion κ c X≫d.matrixAdjoint (componentRowInclusion κ e X)=0 := by
  rw [componentRowInclusion_adjoint]
  apply Mat_.hom_ext
  intro i j
  change ∑ k : X.ι, componentRowInclusion κ c X i k≫
    (if h : k=j.val then eqToHom (congrArg X.X h) else 0)=0
  rw [Finset.sum_eq_single i.val]
  · have hn : i.val≠j.val := by
      intro he
      exact h (i.property.symm.trans ((congrArg (κ ∘ X.X) he).trans j.property))
    simp [componentRowInclusion,hn]
  · intro k _ hk
    simp [componentRowInclusion,Ne.symm hk]
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem componentRowProjection_entry (c : I) (X : Mat_ C) (i j : X.ι) :
    (d.matrixAdjoint (componentRowInclusion κ c X)≫componentRowInclusion κ c X) i j=
      if he : i=j then (if κ (X.X i)=c then eqToHom (congrArg X.X he) else 0) else 0 := by
  rw [componentRowInclusion_adjoint]
  change ∑ k : {i : X.ι // κ (X.X i)=c}, (if h : i=k.val then eqToHom (congrArg X.X h) else 0)≫
    componentRowInclusion κ c X k j=_
  by_cases hi : κ (X.X i)=c
  · let k : {i : X.ι // κ (X.X i)=c} := ⟨i,hi⟩
    rw [Finset.sum_eq_single k]
    · by_cases hj : i=j
      · subst j
        simp [componentRowInclusion,k,hi]
      · simp [componentRowInclusion,k,hj]
    · intro y _ hy
      have hn : i≠y.val := fun h => hy (Subtype.ext h.symm)
      simp [hn]
    · simp
  · apply Eq.trans (Finset.sum_eq_zero ?_)
    · by_cases h : i=j
      · subst j
        simp [hi]
      · simp [h]
    · intro k _
      have hk : i≠k.val := fun h => hi (h.symm ▸ k.property)
      simp [hk]

set_option backward.isDefEq.respectTransparency false in
theorem componentRowProjection_total [Fintype I] (X : Mat_ C) :
    ∑ c : I, d.matrixAdjoint (componentRowInclusion κ c X)≫componentRowInclusion κ c X = 𝟙 X := by
  apply Mat_.hom_ext
  intro i j
  let m : (X ⟶ X) →+ (X.X i ⟶ X.X j) := {toFun := fun f => f i j,map_zero' := rfl,map_add' := fun _ _ => rfl}
  change m (∑ c : I, d.matrixAdjoint (componentRowInclusion κ c X)≫componentRowInclusion κ c X)=(𝟙 X) i j
  rw [map_sum]
  by_cases h : i=j
  · subst j
    rw [Mat_.id_apply_self,Finset.sum_eq_single (κ (X.X i))]
    · change (d.matrixAdjoint (componentRowInclusion κ (κ (X.X i)) X)≫componentRowInclusion κ (κ (X.X i)) X) i i=_
      rw [componentRowProjection_entry]
      simp
    · intro b _ hb
      change (d.matrixAdjoint (componentRowInclusion κ b X)≫componentRowInclusion κ b X) i i=0
      rw [componentRowProjection_entry]
      simp [Ne.symm hb]
    · simp
  · rw [Mat_.id_apply_of_ne X i j h]
    apply Finset.sum_eq_zero
    intro c _
    change (d.matrixAdjoint (componentRowInclusion κ c X)≫componentRowInclusion κ c X) i j=0
    rw [componentRowProjection_entry]
    simp [h]

end Novikov
