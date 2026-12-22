module

public import Novikov.TopologicalBordism.BoundaryClass
public import Novikov.ClosedManifoldSumSignature

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains

namespace Novikov

def unitOrientation {d : ℕ} (M : ClosedOrientedManifold.{0} d) (e : ℤ) (he : IsUnit e) :
    ClosedOrientedManifold.{0} d :=
  { M with
    fundamentalClass := e • M.fundamentalClass
    localOrientation := fun x => by
      obtain ⟨φ, hφ⟩ := M.localOrientation x
      refine ⟨φ.trans (LinearEquiv.smulOfUnit he.unit), ?_⟩
      rw [map_zsmul, LinearEquiv.trans_apply, map_zsmul, hφ]
      change e • e • (1 : ℤ) = 1
      rcases Int.isUnit_iff.mp he with rfl | rfl <;> rfl }

theorem unitOrientation_rationalFundamentalClass {d : ℕ} (M : ClosedOrientedManifold.{0} d) (e : ℤ)
    (he : IsUnit e) :
    (unitOrientation M e he).rationalFundamentalClass = e • M.rationalFundamentalClass := by
  change integralToRationalHomology M.space d (e • M.fundamentalClass) =
    e • integralToRationalHomology M.space d M.fundamentalClass
  exact map_zsmul _ _ _

namespace TopologicalFilling

variable {d : ℕ} {G : Type} [Group G] {ι : Type} [Fintype ι] [Nonempty ι]
  {M : ι → ClosedOrientedManifold.{0} d} {ε : ι → ℤ}
  {f : ∀ i, (M i).space ⟶ classifyingSpace G}

theorem sum_complexSymmetricSignature_eq_zero
    (W : TopologicalFilling (Y := classifyingSpace G) M ε f) (hε : ∀ i, IsUnit (ε i)) :
    ∑ i, complexSymmetricSignature (unitOrientation (M i) (ε i) (hε i)) (f i) = 0 := by
  let X : ι → ClosedOrientedManifold.{0} d := fun i => unitOrientation (M i) (ε i) (hε i)
  obtain ⟨P, h, gP, hg, hfund, hsig⟩ := exists_disjointUnion X f
  let e : P.space ≃ₜ W.boundary := h.symm.trans W.boundaryIso
  let hb : P.space ≅ TopCat.of W.boundary := TopCat.isoOfHomeo e
  let : T2Space P.space := P.hausdorff
  let : ChartedSpace (Fin d → ℝ) P.space := P.charts
  let : ChartedSpace P.space W.boundary := e.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let : ChartedSpace (Fin d → ℝ) W.boundary := ChartedSpace.comp (Fin d → ℝ) P.space W.boundary
  let b (i : ι) : (M i).space ⟶ TopCat.of W.boundary :=
    TopCat.ofHom ⟨fun x => W.boundaryIso ⟨i, x⟩,
      W.boundaryIso.continuous.comp continuous_sigmaMk⟩
  let c (i : ι) : (X i).space ⟶ P.space :=
    TopCat.ofHom ⟨fun x => h ⟨i, x⟩, h.continuous.comp continuous_sigmaMk⟩
  let S := TopCat.toSSet.obj (TopCat.of W.boundary)
  let ce : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) d).g.hom :=
    ⟨oaiIntegralChainToRationalFree (TopCat.of W.boundary) d W.cycle.edge,
      collaredEdge_rational_cycle W.cycle⟩
  let zb (i : ι) : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) d).g.hom :=
    shortComplexCycleMap ((shortComplexFunctor' _ _ (d+1) d (d-1)).map
      (freeSimplicialComplexMap (TopCat.toSSet.map (b i)))) (M i).fundamentalFreeCycleData
  have hce : chainClass (freeSimplicialComplex S) d ce =
      ∑ i, (ε i : ℚ) • chainClass (freeSimplicialComplex S) d (zb i) := by
    simp_rw [← map_smul]
    rw [← map_sum, chainClass_eq_iff_boundary]
    refine ⟨-W.edgeChain, ?_⟩
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary S d (-W.edgeChain) = _
    rw [AddSubmonoidClass.coe_finsetSum, map_neg]
    have he : ∑ i, ((ε i : ℚ) • zb i).1 =
        oaiIntegralChainToRationalFree (TopCat.of W.boundary) d W.cycle.edge +
          freeSimplicialBoundary S d W.edgeChain := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) W.edge_fundamental
      rw [Submodule.coe_smul, Int.cast_smul_eq_zsmul]
      rfl
    rw [he]
    change _ = oaiIntegralChainToRationalFree (TopCat.of W.boundary) d W.cycle.edge - _
    abel
  have hterm (i : ι) : rationalHomologyMap (c i ≫ hb.hom) d (X i).rationalFundamentalClass =
      (ε i : ℚ) • rationalHomologyMap (b i) d (M i).rationalFundamentalClass := by
    have hcb : c i ≫ hb.hom = b i := by
      ext x
      exact congrArg (fun y => (W.boundaryIso y).val) (h.symm_apply_apply ⟨i, x⟩)
    rw [hcb, Int.cast_smul_eq_zsmul]
    change rationalHomologyMap (b i) d (unitOrientation (M i) (ε i) (hε i)).rationalFundamentalClass =
      _
    rw [unitOrientation_rationalFundamentalClass]
    exact map_zsmul _ _ _
  have hedge : homologyMap (simpChainFreeComplexIso S).inv d
      (chainClass (freeSimplicialComplex S) d ce) =
        rationalHomologyMap hb.hom d P.rationalFundamentalClass := by
    have hP : rationalHomologyMap hb.hom d P.rationalFundamentalClass =
        ∑ i, (ε i : ℚ) • rationalHomologyMap (b i) d (M i).rationalFundamentalClass := by
      rw [hfund, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hterm]
      exact (LinearMap.congr_fun (rationalHomologyMap_comp (c i) hb.hom d) _).symm
    have hi : homologyMap (simpChainFreeComplexIso S).hom d ≫
        homologyMap (simpChainFreeComplexIso S).inv d = 𝟙 _ := by
      rw [← homologyMap_comp, Iso.hom_inv_id, homologyMap_id]
    have hz : chainClass (freeSimplicialComplex S) d ce =
        homologyMap (simpChainFreeComplexIso S).hom d
          (rationalHomologyMap hb.hom d P.rationalFundamentalClass) := by
      rw [hce, hP]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        (map_sum (homologyMap (simpChainFreeComplexIso S).hom d).hom _ _).symm
      exact (congrArg ((ε i : ℚ) • ·)
        (chainClass_push_fundamentalFreeCycleData (M i) (b i))).trans
        (map_smul (homologyMap (simpChainFreeComplexIso S).hom d).hom _ _).symm
    rw [hz]
    exact ConcreteCategory.congr_hom hi _
  have : ChartedSpace (Fin (d+1) → ℝ) (↥(W.boundaryᶜ)) := W.charts
  obtain ⟨w, hw⟩ := exists_collaredEdgeChain (M := P) (h := hb) W.cycle hedge
  have h0 := complexSymmetricSignature_eq_zero_of_collared W.collar W.cycle W.map P hb w hw
  have hmap : (hb.hom ≫ singularSubspaceIncl W.boundary) ≫ W.map = gP := by
    ext p
    obtain ⟨⟨i, x⟩, rfl⟩ := h.surjective p
    change W.map (W.boundaryIso (h.symm (h ⟨i, x⟩))).val = gP (h ⟨i, x⟩)
    rw [h.symm_apply_apply, hg]
    exact W.map_boundary i x
  rw [hmap, hsig] at h0
  exact h0

end TopologicalFilling

end Novikov
