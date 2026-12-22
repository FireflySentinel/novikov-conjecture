module

public import Novikov.TopologicalBordism.BordismFilling
public import Novikov.CollaredSymmetricSignature
public import Novikov.SignatureOrientation

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains

namespace Novikov

theorem chainClass_push_fundamentalFreeCycleData {n : ℕ} (Z : ClosedOrientedManifold.{0} n)
    {Y : TopCat.{0}} (c : Z.space ⟶ Y) :
    chainClass (freeSimplicialComplex (TopCat.toSSet.obj Y)) n
        (shortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map
          (freeSimplicialComplexMap (TopCat.toSSet.map c))) Z.fundamentalFreeCycleData) =
      homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj Y)).hom n
        (rationalHomologyMap c n Z.rationalFundamentalClass) := by
  have h₁ := chainClass_natural (freeSimplicialComplexMap (TopCat.toSSet.map c)) n
    Z.fundamentalFreeCycleData
  rw [Z.fundamentalFreeCycle_class] at h₁
  have hnat : (simpChainFreeComplexIso (TopCat.toSSet.obj Z.space)).hom ≫
        freeSimplicialComplexMap (TopCat.toSSet.map c) =
      SSet.chainComplexMap (TopCat.toSSet.map c) rationalCoefficient.{0} ≫
        (simpChainFreeComplexIso (TopCat.toSSet.obj Y)).hom :=
    (simpChainFreeComplexIso_natural _).symm
  have h₂ := ((ConcreteCategory.congr_hom (homologyMap_comp _ _ n)
      Z.rationalFundamentalClass).symm.trans
    (ConcreteCategory.congr_hom (congrArg (fun φ => homologyMap φ n) hnat)
      Z.rationalFundamentalClass)).trans
    (ConcreteCategory.congr_hom (homologyMap_comp _ _ n) Z.rationalFundamentalClass)
  exact h₁.symm.trans h₂

namespace TopologicalFilling

variable {d : ℕ} {Y : TopCat.{0}} {ι : Type} [Fintype ι]
  {M : ι → ClosedOrientedManifold.{0} d} {ε : ι → ℤ} {f : ∀ i, (M i).space ⟶ Y}

def inclusion (W : TopologicalFilling M ε f) (i : ι) : (M i).space ⟶ W.total :=
  TopCat.ofHom ⟨fun x => (W.boundaryIso ⟨i, x⟩).val,
    continuous_subtype_val.comp (W.boundaryIso.continuous.comp continuous_sigmaMk)⟩

theorem sum_fundamentalClass_eq_zero (W : TopologicalFilling M ε f) :
    ∑ i, (ε i : ℚ) • rationalHomologyMap (W.inclusion i) d (M i).rationalFundamentalClass = 0 := by
  let S := TopCat.toSSet.obj W.total
  let j : TopCat.of W.boundary ⟶ W.total := TopCat.ofHom (Chains.inclusion W.boundary)
  let z (i : ι) : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) d).g.hom :=
    shortComplexCycleMap ((shortComplexFunctor' _ _ (d+1) d (d-1)).map
      (freeSimplicialComplexMap (TopCat.toSSet.map (W.inclusion i)))) (M i).fundamentalFreeCycleData
  have hz (i : ι) : homologyMap (simpChainFreeComplexIso S).hom d
      (rationalHomologyMap (W.inclusion i) d (M i).rationalFundamentalClass) =
        chainClass (freeSimplicialComplex S) d (z i) :=
    (chainClass_push_fundamentalFreeCycleData (M i) (W.inclusion i)).symm
  have hsum : ∑ i, (ε i : ℚ) • chainClass (freeSimplicialComplex S) d (z i) = 0 := by
    simp_rw [← map_smul]
    rw [← map_sum, chainClass_zero_iff_boundary]
    refine ⟨oaiIntegralChainToRationalFree W.total (d+1) W.cycle.chain +
      freeSimplicialMap (TopCat.toSSet.map j) (d+1) W.edgeChain, ?_⟩
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary S d (oaiIntegralChainToRationalFree W.total (d+1) W.cycle.chain +
      freeSimplicialMap (TopCat.toSSet.map j) (d+1) W.edgeChain) = _
    have he := congrArg (freeSimplicialMap (TopCat.toSSet.map j) d) W.edge_fundamental
    rw [map_sum, map_add, ← oaiIntegralChainToRationalFree_map] at he
    have hb : Chains.push ℤ j.hom d W.cycle.edge = Chains.boundary ℤ d W.cycle.chain :=
      W.cycle.edge_eq.symm
    rw [hb, ← oaiIntegralChainToRationalFree_boundary, ← freeSimplicialMap_boundary,
      ← map_add] at he
    rw [← he, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
    refine congrArg (ε i • ·) ?_
    rw [← freeSimplicialMap_comp, ← Functor.map_comp]
    rfl
  have hinj : Function.Injective (homologyMap (simpChainFreeComplexIso S).hom d) :=
    ((homologyFunctor _ _ d).mapIso (simpChainFreeComplexIso S)).toLinearEquiv.injective
  apply hinj
  refine Eq.trans ?_ (map_zero _).symm
  refine (map_sum (homologyMap (simpChainFreeComplexIso S).hom d).hom _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
  exact (map_smul (homologyMap (simpChainFreeComplexIso S).hom d).hom _ _).trans
    (congrArg _ (hz i))

end TopologicalFilling

end Novikov
