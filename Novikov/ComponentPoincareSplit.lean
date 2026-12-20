module

public import Novikov.ComponentChainInclusion
public import Novikov.ComponentProjectivePairing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.ProjectiveLFunctor Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

variable {C : Type} [Category.{0} C] [Preadditive C] (κ : C → Bool)
    (hzero : ∀ {X Y : C}, κ X≠κ Y → ∀ f : X ⟶ Y, f=0) (d : AdditiveAdjoint C)

def componentPoincareComplex (c : Bool) {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    d.matrixAdjointData.SymmetricPoincareComplex n :=
  ProjectiveLFunctor.mapSymmetricPoincareComplex (componentFullProjection κ hzero d c).duality p

set_option backward.isDefEq.respectTransparency false in
theorem componentPoincareComplex_split {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    (componentPoincareComplex κ hzero d true p).orthogonalSum d.matrixAdjointData
      (componentPoincareComplex κ hzero d false p) p := by
  let i := componentChainInclusion κ hzero d true p.chain
  let j := componentChainInclusion κ hzero d false p.chain
  let X := componentChainProjection κ hzero d true p.chain
  let Y := componentChainProjection κ hzero d false p.chain
  refine ⟨i,j,X,Y,componentChainInclusion_projection κ hzero d true p.chain,
    componentChainInclusion_projection κ hzero d false p.chain,
    componentChainDistinct κ hzero d (by decide : true≠false) p.chain,
    componentChainDistinct κ hzero d (by decide : false≠true) p.chain,?_,?_⟩
  · exact (Fintype.sum_bool (fun c => componentChainProjection κ hzero d c p.chain≫componentChainInclusion κ hzero d c p.chain)).symm.trans
      (componentChainProjection_total κ hzero d p.chain)
  have hp (r : ℤ) (b : d.matrixAdjointData.GradedPairing p.chain r) :
      pushPairing d.matrixAdjointData i r (ProjectiveLFunctor.mapGradedPairing (componentFullProjection κ hzero d true).duality p.chain r b) +
      pushPairing d.matrixAdjointData j r (ProjectiveLFunctor.mapGradedPairing (componentFullProjection κ hzero d false).duality p.chain r b)=b := by
    funext t
    change (d.matrixAdjointData.projectiveAdjoint (i.f t.val.1)≫ProjectiveLFunctor.mapProjectivePairing
      (componentFullProjection κ hzero d true).duality (b t)≫i.f t.val.2)+
      (d.matrixAdjointData.projectiveAdjoint (j.f t.val.1)≫ProjectiveLFunctor.mapProjectivePairing
      (componentFullProjection κ hzero d false).duality (b t)≫j.f t.val.2)=b t
    have hT := componentProjectivePairing_push κ hzero d true (b t)
    have hF := componentProjectivePairing_push κ hzero d false (b t)
    exact (congrArg₂ (· + ·) hT hF).trans (by
      have htotal := (Fintype.sum_bool (fun c => componentProjectiveProjection κ hzero d c
        (p.chain.X t.val.2) ≫ componentProjectiveInclusion κ hzero d c
        (p.chain.X t.val.2))).symm.trans
        (componentProjectiveProjection_total κ hzero d (p.chain.X t.val.2))
      rw [← comp_add, htotal, Category.comp_id])
  have hs : addSymmetricStructures d.matrixAdjointData
      (pushSymmetricStructure d.matrixAdjointData i (componentPoincareComplex κ hzero d true p).structureData)
      (pushSymmetricStructure d.matrixAdjointData j (componentPoincareComplex κ hzero d false p).structureData)=p.structureData := by
    apply symmetricStructure_eq
    · exact hp n p.structureData.leading
    · funext k
      exact hp _ (p.structureData.higher k)
  rw [hs]
  exact structureHomotopic_refl _ _

theorem componentPoincareLClass_split {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    symmetricLClass d.matrixAdjointData p=
      symmetricLClass d.matrixAdjointData (componentPoincareComplex κ hzero d true p)+
      symmetricLClass d.matrixAdjointData (componentPoincareComplex κ hzero d false p) :=
  symmetricLClass_sum _ _ _ _ (componentPoincareComplex_split κ hzero d p)

end Novikov
