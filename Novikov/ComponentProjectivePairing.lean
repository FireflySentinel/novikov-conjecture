module

public import Novikov.ComponentProjectiveOrthogonality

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
theorem componentProjectivePairing_push (c : I) {P Q : Karoubi (Mat_ C)}
    (b : d.matrixAdjointData.projectiveDualObj P ⟶ Q) :
    d.matrixAdjointData.projectiveAdjoint (componentProjectiveInclusion κ hzero d c P)≫
      ProjectiveLFunctor.mapProjectivePairing (componentFullProjection κ hzero d c).duality b≫
      componentProjectiveInclusion κ hzero d c Q =
    b≫componentProjectiveProjection κ hzero d c Q≫componentProjectiveInclusion κ hzero d c Q := by
  let M := componentFullProjection κ hzero d c
  let iP : M.obj P.X ⟶ P.X := componentRowInclusion κ c P.X
  let iQ : M.obj Q.X ⟶ Q.X := componentRowInclusion κ c Q.X
  let jP := d.matrixAdjoint iP
  let jQ := d.matrixAdjoint iQ
  apply Karoubi.hom_ext
  change d.matrixAdjoint (M.map P.p≫iP)≫((M.projectiveDualIso _).inv≫M.projectiveFunctor.map b).f≫
      (M.map Q.p≫iQ)= b.f≫(Q.p≫jQ)≫(M.map Q.p≫iQ)
  rw [AdjointMap.projectiveDualIso_pairing_f,matrixAdjoint_comp]
  have hM : d.matrixAdjoint (M.map P.p)=M.map (d.matrixAdjoint P.p) :=
    (M.map_adj P.p).symm
  rw [hM]
  have hb : d.matrixAdjoint P.p≫b.f≫Q.p=b.f := by
    change (d.matrixAdjointData.projectiveDualObj P).p≫b.f≫Q.p=b.f
    rw [Karoubi.comp_p b,Karoubi.p_comp b]
  have hQ : b.f≫Q.p=b.f := Karoubi.comp_p b
  have hnat : b.f≫jQ=jP≫M.map b.f := componentRowProjection_natural κ hzero d c b.f
  have hnatQ : Q.p≫jQ=jQ≫M.map Q.p := componentRowProjection_natural κ hzero d c Q.p
  calc
    _=jP≫(M.map (d.matrixAdjoint P.p)≫M.map b.f≫M.map Q.p)≫iQ := by simp only [Category.assoc]; rfl
    _=jP≫M.map b.f≫iQ := by rw [← M.map_comp,← M.map_comp,hb]
    _=b.f≫jQ≫iQ := by
      rw [← Category.assoc,← hnat,Category.assoc]
    _=_ := by
      simp only [Category.assoc]
      rw [← Category.assoc b.f Q.p,hQ,← Category.assoc jQ (M.map Q.p),
        ← hnatQ]
      simp only [Category.assoc]
      rw [← Category.assoc b.f Q.p,hQ]

end Novikov
