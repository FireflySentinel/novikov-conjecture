module

public import Novikov.CollapseOrientation
public import Novikov.ZeroSimplexSignature
public import Novikov.TransverseAdSimplexQuasiIso
public import Novikov.PointSignatureNonzero

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis Set
open scoped Simplicial Classical Manifold ContDiff

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem map_zeroSimplex {q k m : ℕ} {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    (g : C(Y, Y')) :
    (TransverseAdSimplex.zeroSimplex q k Y m).map g =
      TransverseAdSimplex.zeroSimplex q k Y' m :=
  TransverseAdSimplex.eq_zeroSimplex _ (ContinuousMap.ext fun _ => rfl)
    (Subtype.ext (mapZeroProjectiveAdDataAt (pathLinearMap g)
      (pathLinearAdjoint Y) (pathLinearAdjoint Y') (fun a => pathLinearMap_adj g a) (k:ℤ) ⦋m⦌ₛ))

theorem exists_pointSignatureData (r m : ℕ) (F : FiberClass r) : ∃ t : ℚ, t ≠ 0 ∧
    ∀ (H : Type) [Group H] [Countable H] (M : ClosedOrientedManifold.{0} (m+1)),
      IsSmoothAtlas M → Nonempty M.space →
      ∀ T : TubularEmbedding M.space (m+1) (r+2+m+1),
      ∃ (γ : C(M.space, OrientedPlane (r+2+m+1) (r+2)))
        (x : (transverseAdChains (r+2+m+2) (r+2) PUnit).cycles ((m+1 : ℕ):ℤ))
        (w : (shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × PUnit)).cycles ((m+1 : ℕ):ℤ))
        (c : Chains ℚ (OrientedPlane (r+2+m+2) (r+2) × PUnit) (m+1))
        (hc : c ∈ (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × PUnit)).cycles (m+1))
        (hw : ((m+1 : ℕ):ℤ) - 0 = ((m+1 : ℕ):ℤ)),
        (∀ y, (γ y).projection = T.normalProjection (T.embed y)) ∧
        singularShiftedEquiv 0 (OrientedPlane (r+2+m+2) (r+2) × PUnit) (m+1) _ hw
          ((shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × PUnit)).iCycles _ w) = c ∧
        (singularComplex ℚ _).cycleClass c hc =
          t • rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × PUnit)) (m+1)
            (rationalHomologyMap (TopCat.ofHom ((planeInclusion.comp γ).prodMk
                (ContinuousMap.const M.space PUnit.unit)) :
              M.space ⟶ TopCat.of (OrientedPlane (r+2+m+2) (r+2) × PUnit)) (m+1)
              M.rationalFundamentalClass) ∧
        homologyMap (ThomSpace.thomChain F) ((m+1 : ℕ):ℤ)
            ((shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × PUnit)).homologyπ _ w) =
          homologyMap (shiftedSetChainMap (transverseAdSimplexMap (r+2+m+2) (r+2) PUnit)
              ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) ((m+1 : ℕ):ℤ)
            ((transverseAdChains (r+2+m+2) (r+2) PUnit).homologyπ _ x) ∧
        homologyMap (shiftedSetChainMap
              (TransverseAdSimplex.levelMap (r+2+m+2) (r+2) (pointClassifyingPoint H))
              ((r+2 : ℕ):ℤ) ≫
            transverseAdTotalComparison H (r+2+m+2) (r+2) ≫
              (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport H).hom)
            ((m+1 : ℕ):ℤ) ((transverseAdChains (r+2+m+2) (r+2) PUnit).homologyπ _ x) =
          complexSymmetricSignatureStableClass M (TopCat.ofHom
            (ContinuousMap.const M.space (pointClassifyingPoint.{0} H PUnit.unit)) :
              M.space ⟶ classifyingSpace H) := by
  obtain ⟨t₀, ht₀, hcol⟩ := exists_collapseTransverseClass (m := m) F
  obtain ⟨u, hu⟩ := isUnit_orientationSign (m+1)
  have huu : orientationSign (m+1) * orientationSign (m+1) = 1 := by
    rw [← hu]
    exact congrArg Units.val (Int.units_mul_self u)
  refine ⟨(orientationSign (m+1) : ℚ) * t₀, mul_ne_zero ?_ ht₀, ?_⟩
  · refine Int.cast_ne_zero.mpr fun h => ?_
    rw [h, mul_zero] at huu
    exact zero_ne_one huu
  intro H _ _ M hM hne T
  have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space := hM
  have : Nonempty M.space := hne
  have hY := exists_classifyingRetract_of_contractible PUnit
  let f : C(M.space, PUnit) := ContinuousMap.const M.space PUnit.unit
  obtain ⟨γ, X, ψ, x, w, z, hz, hx, hw, hγ, ⟨cc, s, hcs, hc, hs, hsign, hγc⟩, -, hlab,
      hcoord, hXf, hxa, ez, hwz, heq, ε, O, hε, hO, hOsub, hOemb, hXO⟩ :=
    hcol M PUnit T f (exists_projectiveCoverModel hY) (boundaryNondegeneracy hY)
  obtain ⟨c, hcc, hfund, hcycle⟩ := collapse_orientation M T f γ hγ cc s hcs hc hs hsign
    (fun y w hw A hA => ((hγc y w hw A).mp hA).2) X ψ hcoord ε hε O hO hOsub hOemb hXO
  let g := pointClassifyingPoint H
  let X' := X.map g
  have hz' : zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ) = zeroSet X'.simplex (𝟙 ⦋r+2+m+1⦌ₛ) :=
    (zeroSet_map g X.simplex _).symm
  let ψ' : M.space ≃ₜ zeroSet X'.simplex (𝟙 ⦋r+2+m+1⦌ₛ) := ψ.trans (Homeomorph.setCongr hz')
  have hX : AdditiveAdjoint.projectiveSphericalSimplexAt
      (pathMatrixAdjoint (classifyingSpace H)) (canonicalZeroProjectiveChain _)
      (canonicalZeroProjectiveChain_isZero _) ((r+2 : ℕ):ℤ) (r+2+m+1) X'.ad := fun i =>
    congrArg TransverseAdSimplex.ad
      ((TransverseAdSimplex.map_restrict g (semiSimplexFace i) X).symm.trans
        ((congrArg (TransverseAdSimplex.map g) (hXf (semiSimplexFace i))).trans
          (map_zeroSimplex g)))
  have hf : (zeroLabel X'.simplex (𝟙 ⦋r+2+m+1⦌ₛ)).comp
        (ψ' : C(M.space, zeroSet X'.simplex (𝟙 ⦋r+2+m+1⦌ₛ))) =
      ContinuousMap.const M.space (g PUnit.unit) := by
    refine ContinuousMap.ext fun y => ?_
    refine (zeroLabel_map g X.simplex _ (ψ' y)).trans ?_
    rfl
  have hcycle' : X'.cycle (𝟙 ⦋r+2+m+1⦌ₛ) (m+1) =
      push ℤ (ψ' : C(M.space, zeroSet X'.simplex (𝟙 ⦋r+2+m+1⦌ₛ))) (m+1) ((u:ℤ) • c) := by
    rw [hu]
    refine (congrArg (push ℤ (zeroMapBackward g X.simplex (𝟙 ⦋r+2+m+1⦌ₛ)) (m+1)) hcycle).trans ?_
    rw [push_comp]
    rfl
  let L := shiftedSetChainMap (TransverseAdSimplex.levelMap (r+2+m+2) (r+2) g) ((r+2 : ℕ):ℤ)
  let x' := cyclesMap L ((m+1 : ℕ):ℤ) x
  have hmap (Z : TransverseAdSimplex (r+2+m+2) (r+2) PUnit (r+2+m+1)) :
      L.f ((m+1 : ℕ):ℤ) (transverseBasis (r+2+m+2) (r+2) PUnit (r+2+m+1) _ hx Z) =
        transverseBasis (r+2+m+2) (r+2) (classifyingSpace H) (r+2+m+1) _ hx (Z.map g) :=
    shiftedSetChainMap_single ((r+2 : ℕ):ℤ) (TransverseAdSimplex.levelMap (r+2+m+2) (r+2) g)
      (r+2+m+1) _ hx Z
  have hx'a : (transverseAdChains (r+2+m+2) (r+2) (classifyingSpace H)).iCycles _ x' =
      transverseBasis (r+2+m+2) (r+2) (classifyingSpace H) (r+2+m+1) _ hx X' -
        transverseBasis (r+2+m+2) (r+2) (classifyingSpace H) (r+2+m+1) _ hx
          (TransverseAdSimplex.zeroSimplex (r+2+m+2) (r+2) (classifyingSpace H) (r+2+m+1)) := by
    have e : (transverseAdChains (r+2+m+2) (r+2) (classifyingSpace H)).iCycles _ x' =
        L.f ((m+1 : ℕ):ℤ) ((transverseAdChains (r+2+m+2) (r+2) PUnit).iCycles _ x) :=
      ConcreteCategory.congr_hom (cyclesMap_i L ((m+1 : ℕ):ℤ)) x
    rw [e, hxa, map_sub, hmap, hmap, map_zeroSimplex]
  have hsig := transverseAdTotalComparison_zeroFaces (G := H) (q := r+2+m+2) (k := r+2)
    (N := r+2+m+1) (m := m) M (TopCat.ofHom (ContinuousMap.const M.space (g PUnit.unit))) hx X'
    (TransverseAdSimplex.zeroSimplex (r+2+m+2) (r+2) (classifyingSpace H) (r+2+m+1)) hX rfl ψ'
    hf u c hcc hfund hcycle' x' hx'a
  rw [hu] at hsig
  have hsig' : homologyMap (L ≫ transverseAdTotalComparison H (r+2+m+2) (r+2) ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport H).hom)
        ((m+1 : ℕ):ℤ) ((transverseAdChains (r+2+m+2) (r+2) PUnit).homologyπ _ x) =
      orientationSign (m+1) • complexSymmetricSignatureStableClass M
        (TopCat.ofHom (ContinuousMap.const M.space (g PUnit.unit)) :
          M.space ⟶ classifyingSpace H) := by
    refine Eq.trans ?_ hsig
    rw [homologyMap_comp]
    refine congrArg (fun y => homologyMap (transverseAdTotalComparison H (r+2+m+2) (r+2) ≫
      (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport H).hom)
      ((m+1 : ℕ):ℤ) y) ?_
    exact ConcreteCategory.congr_hom (homologyπ_naturality L ((m+1 : ℕ):ℤ)) x
  refine ⟨γ, orientationSign (m+1) • x, orientationSign (m+1) • w, orientationSign (m+1) • z,
    Submodule.smul_mem _ _ hz, hw, hγ, ?_, ?_, ?_, ?_⟩
  · rw [map_zsmul, map_zsmul]
    exact congrArg (orientationSign (m+1) • ·) hwz
  · refine (map_zsmul ((singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) ×
      PUnit)).quotientMap (m+1)) (orientationSign (m+1)) ⟨z, hz⟩).trans ?_
    refine (congrArg (orientationSign (m+1) • ·) ez).trans ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  · rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    exact congrArg (orientationSign (m+1) • ·) heq
  · rw [map_zsmul, map_zsmul]
    refine (congrArg (orientationSign (m+1) • ·) hsig').trans ?_
    rw [smul_smul, huu, one_smul]

end Novikov
