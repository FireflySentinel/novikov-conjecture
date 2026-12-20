module

public import Novikov.ComponentProjectiveOrthogonality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.ProjectiveLFunctor Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

variable {C : Type} [Category.{0} C] [Preadditive C] {I : Type} (κ : C → I)
    (hzero : ∀ {X Y : C}, κ X≠κ Y → ∀ f : X ⟶ Y, f=0) (d : AdditiveAdjoint C)

abbrev componentChain (c : I) (X : ProjectiveChain (C:=Mat_ C)) :=
  (ProjectiveLFunctor.projectiveChainMapFunctor (componentFullProjection κ hzero d c).projectiveFunctor).obj X

def componentChainInclusion (c : I) (X : ProjectiveChain (C:=Mat_ C)) :
    componentChain κ hzero d c X ⟶ X where
  f i := componentProjectiveInclusion κ hzero d c (X.X i)
  comm' i j _ := (componentProjectiveInclusion_natural κ hzero d c (X.d i j)).symm

def componentChainProjection (c : I) (X : ProjectiveChain (C:=Mat_ C)) :
    X ⟶ componentChain κ hzero d c X where
  f i := componentProjectiveProjection κ hzero d c (X.X i)
  comm' i j _ := (componentProjectiveProjection_natural κ hzero d c (X.d i j)).symm

theorem componentChainInclusion_projection (c : I) (X : ProjectiveChain (C:=Mat_ C)) :
    componentChainInclusion κ hzero d c X≫componentChainProjection κ hzero d c X=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact componentProjectiveInclusion_projection κ hzero d c (X.X i)

theorem componentChainDistinct {c e : I} (h : c≠e) (X : ProjectiveChain (C:=Mat_ C)) :
    componentChainInclusion κ hzero d c X≫componentChainProjection κ hzero d e X=0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact componentProjectiveDistinct κ hzero d h (X.X i)

theorem componentChainProjection_total [Fintype I] (X : ProjectiveChain (C:=Mat_ C)) :
    ∑ c : I, componentChainProjection κ hzero d c X≫componentChainInclusion κ hzero d c X=𝟙 X := by
  apply HomologicalComplex.Hom.ext
  funext i
  let m : (X ⟶ X) →+ (X.X i ⟶ X.X i) := {toFun := fun f => f.f i,map_zero' := rfl,map_add' := fun _ _ => rfl}
  change m (∑ c : I, componentChainProjection κ hzero d c X≫componentChainInclusion κ hzero d c X)=𝟙 _
  rw [map_sum]
  exact componentProjectiveProjection_total κ hzero d (X.X i)

end Novikov
