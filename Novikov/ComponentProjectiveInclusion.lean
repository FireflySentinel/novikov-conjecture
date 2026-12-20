module

public import Novikov.ComponentMatInclusion

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.ProjectiveLFunctor Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type w} (κ : C → I)
    (hzero : ∀ {X Y : C}, κ X≠κ Y → ∀ f : X ⟶ Y, f=0) (d : AdditiveAdjoint C)

set_option backward.isDefEq.respectTransparency false in
def componentProjectiveInclusion (c : I) (P : Karoubi (Mat_ C)) :
    (componentFullProjection κ hzero d c).projectiveObj P ⟶ P := by
  let M := componentFullProjection κ hzero d c
  let i : M.obj P.X ⟶ P.X := componentRowInclusion κ c P.X
  refine ⟨M.map P.p≫i,?_⟩
  change M.map P.p≫(M.map P.p≫i)≫P.p=M.map P.p≫i
  have h : M.map P.p≫i=i≫P.p := componentRowInclusion_natural κ hzero d c P.p
  have e : M.map P.p≫M.map P.p=M.map P.p := by rw [← M.map_comp,P.idem]
  simp only [Category.assoc]
  rw [← h]
  simp only [← Category.assoc,e]

set_option backward.isDefEq.respectTransparency false in
def componentProjectiveProjection (c : I) (P : Karoubi (Mat_ C)) :
    P ⟶ (componentFullProjection κ hzero d c).projectiveObj P := by
  let M := componentFullProjection κ hzero d c
  let j : P.X ⟶ M.obj P.X := d.matrixAdjoint (componentRowInclusion κ c P.X)
  refine ⟨P.p≫j,?_⟩
  change P.p≫(P.p≫j)≫M.map P.p=P.p≫j
  have h : P.p≫j=j≫M.map P.p := componentRowProjection_natural κ hzero d c P.p
  simp only [Category.assoc]
  rw [← h]
  simp only [← Category.assoc,P.idem]

set_option backward.isDefEq.respectTransparency false in
theorem componentProjectiveInclusion_projection (c : I) (P : Karoubi (Mat_ C)) :
    componentProjectiveInclusion κ hzero d c P≫componentProjectiveProjection κ hzero d c P=𝟙 _ := by
  apply Karoubi.hom_ext
  let M := componentFullProjection κ hzero d c
  let i : M.obj P.X ⟶ P.X := componentRowInclusion κ c P.X
  let j : P.X ⟶ M.obj P.X := d.matrixAdjoint i
  change (M.map P.p≫i)≫(P.p≫j)=M.map P.p
  have h : M.map P.p≫i=i≫P.p := componentRowInclusion_natural κ hzero d c P.p
  have hi : i≫j=𝟙 _ := componentRowInclusion_isometric κ d c P.X
  rw [Category.assoc,← Category.assoc i P.p,← h,Category.assoc,hi,Category.comp_id,← M.map_comp,P.idem]

set_option backward.isDefEq.respectTransparency false in
theorem componentProjectiveInclusion_natural (c : I) {P Q : Karoubi (Mat_ C)} (f : P ⟶ Q) :
    (componentFullProjection κ hzero d c).projectiveFunctor.map f≫componentProjectiveInclusion κ hzero d c Q =
      componentProjectiveInclusion κ hzero d c P≫f := by
  apply Karoubi.hom_ext
  let M := componentFullProjection κ hzero d c
  let i := componentRowInclusion κ c P.X
  let j := componentRowInclusion κ c Q.X
  change M.map f.f≫M.map Q.p≫j=(M.map P.p≫i)≫f.f
  rw [← Category.assoc,← M.map_comp,Karoubi.comp_p f,Category.assoc,← componentRowInclusion_natural κ hzero d c,
    ← Category.assoc,← M.map_comp,Karoubi.p_comp f]

set_option backward.isDefEq.respectTransparency false in
theorem componentProjectiveProjection_natural (c : I) {P Q : Karoubi (Mat_ C)} (f : P ⟶ Q) :
    f≫componentProjectiveProjection κ hzero d c Q=
      componentProjectiveProjection κ hzero d c P≫(componentFullProjection κ hzero d c).projectiveFunctor.map f := by
  apply Karoubi.hom_ext
  let M := componentFullProjection κ hzero d c
  let i := d.matrixAdjoint (componentRowInclusion κ c P.X)
  let j := d.matrixAdjoint (componentRowInclusion κ c Q.X)
  change f.f≫Q.p≫j=(P.p≫i)≫M.map f.f
  rw [← Category.assoc,Karoubi.comp_p f,Category.assoc,← componentRowProjection_natural κ hzero d c,
    ← Category.assoc,Karoubi.p_comp f]

end Novikov
