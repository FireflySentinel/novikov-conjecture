module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.InjectiveHomotopyRestriction
public import OAI.AlgebraicGeometry.CycleClass.Geometric.SmallSubdivision
public import OAI.AlgebraicGeometry.CycleClass.Geometric.SubdivisionHomotopy
public import OAI.AlgebraicTopology.Cohomology.Singular.NaturalSmallChains

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.SmallSubdivisionHomotopy.Cycles

noncomputable section

open _root_.CategoryTheory

variable (X : TopCat.{0}) {J : Type} (U : J → Set X)

theorem subdivisionHomotopy_preserves_smallChainImage (a b : ℕ)
    {c : (LocalHomology.Cycles.integralSingularChains X).X a}
    (hc : c ∈ LinearMap.range ((SmallChainImage.Cycles.smallIntegralChainInclusion X U).f a).hom) :
    (SubdivisionHomotopy.Cycles.subdivisionHomotopy X).hom a b c ∈
      LinearMap.range ((SmallChainImage.Cycles.smallIntegralChainInclusion X U).f b).hom :=
  AlgebraicTopology.Cohomology.Singular.NaturalSmallChains.naturalSingularOperation_preserves_smallChainImage
    (SubdivisionHomotopy.Cycles.naturalSubdivisionHomotopy.hom a b) X U hc

def smallSubdivisionHomotopy :
    Homotopy (SmallSubdivision.Cycles.smallSubdivisionChainMap X U) (𝟙 (SmallChainImage.Cycles.integralSmallSingularChains X U)) :=
  InjectiveHomotopyRestriction.Cycles.restrictHomotopy (SmallChainImage.Cycles.smallIntegralChainInclusion X U)
    (SmallChainImage.Cycles.smallIntegralChainInclusion_injective X U)
    (SmallSubdivision.Cycles.smallSubdivisionChainMap_intertwining X U) (by simp)
    (SubdivisionHomotopy.Cycles.subdivisionHomotopy X)
    (fun a b c => subdivisionHomotopy_preserves_smallChainImage X U a b
      (LinearMap.mem_range_self _ c))

@[reassoc]
theorem smallSubdivisionHomotopy_inclusion (a b : ℕ) :
    (smallSubdivisionHomotopy X U).hom a b ≫
        (SmallChainImage.Cycles.smallIntegralChainInclusion X U).f b =
      (SmallChainImage.Cycles.smallIntegralChainInclusion X U).f a ≫ (SubdivisionHomotopy.Cycles.subdivisionHomotopy X).hom a b :=
  InjectiveHomotopyRestriction.Cycles.restrictedHomotopyComponent_comp _ _ _ _ a b

@[simp]
theorem smallSubdivisionHomotopy_apply_inclusion (a b : ℕ)
    (c : (SmallChainImage.Cycles.integralSmallSingularChains X U).X a) :
    (SmallChainImage.Cycles.smallIntegralChainInclusion X U).f b ((smallSubdivisionHomotopy X U).hom a b c) =
      (SubdivisionHomotopy.Cycles.subdivisionHomotopy X).hom a b ((SmallChainImage.Cycles.smallIntegralChainInclusion X U).f a c) :=
  InjectiveHomotopyRestriction.Cycles.restrictedHomotopyComponent_apply _ _ _ _ a b c

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.SmallSubdivisionHomotopy.Cycles
