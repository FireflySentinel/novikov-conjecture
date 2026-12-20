module

public import Novikov.ComponentProjectiveInclusion
public import Novikov.ComponentMatOrthogonality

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
theorem componentProjectiveDistinct {c e : I} (h : c≠e) (P : Karoubi (Mat_ C)) :
    componentProjectiveInclusion κ hzero d c P≫componentProjectiveProjection κ hzero d e P=0 := by
  apply Karoubi.hom_ext
  let M := componentFullProjection κ hzero d c
  let N := componentFullProjection κ hzero d e
  let i : M.obj P.X ⟶ P.X := componentRowInclusion κ c P.X
  let j : P.X ⟶ N.obj P.X := d.matrixAdjoint (componentRowInclusion κ e P.X)
  change (M.map P.p≫i)≫(P.p≫j)=0
  have hi : M.map P.p≫i=i≫P.p := componentRowInclusion_natural κ hzero d c P.p
  have hz : i≫j=0 := componentRowDistinct κ d h P.X
  rw [Category.assoc,← Category.assoc i P.p,← hi,Category.assoc,hz,comp_zero,comp_zero]

set_option backward.isDefEq.respectTransparency false in
theorem componentProjectiveProjection_total [Fintype I] (P : Karoubi (Mat_ C)) :
    ∑ c : I, componentProjectiveProjection κ hzero d c P≫componentProjectiveInclusion κ hzero d c P=𝟙 _ := by
  apply Karoubi.hom_ext
  let m : (P ⟶ P) →+ (P.X ⟶ P.X) := {toFun := Karoubi.Hom.f,map_zero' := rfl,map_add' := fun _ _=>rfl}
  change m (∑ c : I, componentProjectiveProjection κ hzero d c P≫componentProjectiveInclusion κ hzero d c P)=P.p
  rw [map_sum]
  have h (c : I) : m (componentProjectiveProjection κ hzero d c P≫componentProjectiveInclusion κ hzero d c P)=
      P.p≫(d.matrixAdjoint (componentRowInclusion κ c P.X)≫componentRowInclusion κ c P.X) := by
    let M := componentFullProjection κ hzero d c
    let i := componentRowInclusion κ c P.X
    let j := d.matrixAdjoint i
    change (P.p≫j)≫(M.map P.p≫i)=P.p≫(j≫i)
    simp only [Category.assoc]
    rw [← Category.assoc j (M.map P.p),← componentRowProjection_natural κ hzero d c P.p,
      Category.assoc,← Category.assoc P.p P.p,P.idem]
  simp_rw [h]
  rw [← comp_sum,componentRowProjection_total,Category.comp_id]

end Novikov
