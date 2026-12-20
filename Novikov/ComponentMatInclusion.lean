module

public import Novikov.ComponentMatProjection
public import Novikov.AdjointMapFromFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.ProjectiveLFunctor
open scoped Classical

namespace Novikov

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type w} (κ : C → I)
    (hzero : ∀ {X Y : C}, κ X≠κ Y → ∀ f : X ⟶ Y, f=0) (d : AdditiveAdjoint C)

abbrev componentInclusionFunctor (c : I) : ComponentCategory κ c ⥤ C := (componentProperty κ c).ι

def componentFullProjection (c : I) : AdjointMap d.matrixAdjointData d.matrixAdjointData :=
  (componentMatAdjointMap κ hzero d c).comp
    (adjointMapFromFunctor (componentInclusionFunctor κ c) (componentAdjoint κ d c) d (fun _=>rfl))

abbrev componentSubobject (c : I) (X : Mat_ C) : Mat_ C := ⟨{i : X.ι // κ (X.X i)=c},fun i => X.X i.val⟩

def componentRowInclusion (c : I) (X : Mat_ C) : componentSubobject κ c X ⟶ X :=
  fun i j => if h : i.val=j then eqToHom (congrArg X.X h) else 0

theorem componentRowInclusion_adjoint (c : I) (X : Mat_ C) :
    d.matrixAdjoint (componentRowInclusion κ c X) =
      (fun (j : X.ι) (i : {i : X.ι // κ (X.X i)=c}) => if h : j=i.val then eqToHom (congrArg X.X h) else 0) := by
  apply Mat_.hom_ext
  intro j i
  change d.adj (X.X i.val) (X.X j) (if h : i.val=j then eqToHom (congrArg X.X h) else 0)=
    (if h : j=i.val then eqToHom (congrArg X.X h) else 0)
  by_cases he : i.val=j
  · subst j
    simp only [dite_eq_left rfl,eqToHom_refl,d.adj_id]
  · rw [dite_eq_right he,dite_eq_right (Ne.symm he),map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem componentRowInclusion_isometric (c : I) (X : Mat_ C) :
    componentRowInclusion κ c X≫d.matrixAdjoint (componentRowInclusion κ c X)=𝟙 _ := by
  rw [componentRowInclusion_adjoint]
  apply Mat_.hom_ext
  intro i j
  change ∑ k : X.ι, componentRowInclusion κ c X i k≫
    (if h : k=j.val then eqToHom (congrArg X.X h) else 0)=_
  rw [Finset.sum_eq_single i.val]
  · by_cases h : i=j
    · subst j
      rw [Mat_.id_apply_self]
      simp [componentRowInclusion]
    · rw [Mat_.id_apply_of_ne _ _ _ h]
      have hn : i.val≠j.val := fun h' => h (Subtype.ext h')
      simp [componentRowInclusion,hn]
  · intro b _ hb
    simp [componentRowInclusion,Ne.symm hb]
  · simp


set_option backward.isDefEq.respectTransparency false in
theorem componentRowInclusion_natural (c : I) {X Y : Mat_ C} (f : X ⟶ Y) :
    (componentFullProjection κ hzero d c).map f≫componentRowInclusion κ c Y=
      componentRowInclusion κ c X≫f := by
  apply Mat_.hom_ext
  intro i j
  change (∑ k : {k : Y.ι // κ (Y.X k)=c}, f i.val k.val≫componentRowInclusion κ c Y k j)=
    ∑ k : X.ι, componentRowInclusion κ c X i k≫f k j
  rw [Finset.sum_eq_single i.val]
  · by_cases hj : κ (Y.X j)=c
    · let k : {k : Y.ι // κ (Y.X k)=c} := ⟨j,hj⟩
      rw [Finset.sum_eq_single k]
      · simp [componentRowInclusion,k]
      · intro b _ hb
        have hn : b.val≠j := fun h' => hb (Subtype.ext h')
        simp [componentRowInclusion,hn]
      · simp
    · have hn : κ (X.X i.val)≠κ (Y.X j) := by rw [i.property]; exact Ne.symm hj
      rw [hzero hn (f i.val j)]
      simp only [comp_zero]
      apply Finset.sum_eq_zero
      intro k _
      have hkj : k.val≠j := fun h' => hj (h' ▸ k.property)
      simp [componentRowInclusion,hkj]
  · intro k _ hk
    simp [componentRowInclusion,Ne.symm hk]
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem componentRowProjection_natural (c : I) {X Y : Mat_ C} (f : X ⟶ Y) :
    f≫d.matrixAdjoint (componentRowInclusion κ c Y)=
      d.matrixAdjoint (componentRowInclusion κ c X)≫(componentFullProjection κ hzero d c).map f := by
  have h := congrArg (fun g => d.matrixAdjoint g) (componentRowInclusion_natural κ hzero d c (d.matrixAdjoint f))
  rw [AdditiveAdjoint.matrixAdjoint_comp,AdditiveAdjoint.matrixAdjoint_comp,
    AdditiveAdjoint.matrixAdjoint_adj] at h
  have hmap := ((componentFullProjection κ hzero d c).map_adj (d.matrixAdjoint f)).symm
  change d.matrixAdjoint ((componentFullProjection κ hzero d c).map (d.matrixAdjoint f)) =
    (componentFullProjection κ hzero d c).map (d.matrixAdjoint (d.matrixAdjoint f)) at hmap
  rw [AdditiveAdjoint.matrixAdjoint_adj] at hmap
  rw [hmap] at h
  exact h.symm

end Novikov
