module

public import Novikov.NovikovTheorem

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Analysis
open scoped Simplicial Manifold ContDiff

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

section

attribute [-instance] CategoryTheory.ReflQuiver.toQuiver

theorem complexSymmetricSignatureStableClass_eq_ordinarySignature_smul {G : Type} [Group G]
    {l : ℕ} (M N : ClosedOrientedManifold.{0} (4 * l)) (x : classifyingSpace G)
    (hN : ordinarySignature N = 1) :
    complexSymmetricSignatureStableClass M (TopCat.ofHom (ContinuousMap.const M.space x)) =
      ordinarySignature M •
        complexSymmetricSignatureStableClass N (TopCat.ofHom (ContinuousMap.const N.space x)) := by
  have h : complexSymmetricSignature M (TopCat.ofHom (ContinuousMap.const M.space x)) =
      ordinarySignature M •
        complexSymmetricSignature N (TopCat.ofHom (ContinuousMap.const N.space x)) := by
    rw [complexSymmetricSignature_eq_ordinarySignature_smul_point M x,
      complexSymmetricSignature_eq_ordinarySignature_smul_point N x, hN, one_smul]
  refine (complexSymmetricSignatureStableClass_eq_hurewicz _ _).trans ?_
  rw [h, TensorProduct.tmul_smul, map_zsmul]
  exact congrArg _ (complexSymmetricSignatureStableClass_eq_hurewicz _ _).symm

theorem smooth_ordinarySignature_eq_hirzebruchNumber_of_group (H : Type) [Group H]
    [Countable H] (j : ℕ)
    (M : ClosedOrientedManifold.{0} (4 * (j + 1))) (hM : IsSmoothAtlas M) [Nonempty M.space]
    (L : rationalCohomology M.space (4 * (j + 1))) (hL : IsSmoothHirzebruchLClass M (j + 1) L) :
    (ordinarySignature M : ℚ) = L M.rationalFundamentalClass := by
  obtain ⟨N, hN, hne, hNL, hNsig, -⟩ := exists_gaussSpanning (j + 1)
  let I : Nat.Partition (j + 1) := Nat.Partition.indiscrete (j + 1)
  let M' := N I
  have hM' : IsSmoothAtlas M' := hN I
  have : Nonempty M'.space := hne I
  let x : classifyingSpace H := pointClassifyingPoint H PUnit.unit.{1}
  let f : M.space ⟶ classifyingSpace H := TopCat.ofHom (ContinuousMap.const M.space x)
  let f' : M'.space ⟶ classifyingSpace H := TopCat.ofHom (ContinuousMap.const M'.space x)
  have := M.hausdorff
  have := M.compact
  have := M'.hausdorff
  have := M'.compact
  have : IsManifold 𝓘(ℝ, Fin (4 * j + 3 + 1) → ℝ) ∞ M.space := hM
  have : IsManifold 𝓘(ℝ, Fin (4 * j + 3 + 1) → ℝ) ∞ M'.space := hM'
  have hreg : ∀ K : (Orbit.TrivialOrbits H).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=H) (S:=H ⧸ K.obj.subgroup)
        strictProjectiveAdTransport) :=
    fun K => freeOrbitAugmentation_quasiIso H (regularOrbitHurewicz_bijective H) K
  obtain ⟨r₀, hpt⟩ := exists_pointSlant (j + 1) (by omega) H hreg
  obtain ⟨d₁, h₁⟩ := exists_tubularEmbedding_forall M.space (n := 4 * j + 3 + 1)
  obtain ⟨d₂, h₂⟩ := exists_tubularEmbedding_forall M'.space (n := 4 * j + 3 + 1)
  let r := r₀ + d₁ + d₂
  obtain ⟨F⟩ := nonempty_fiberClass r
  obtain ⟨t, ht, hc⟩ := exists_transverseSignatureClass r (4 * j + 3) F
  obtain ⟨T⟩ := h₁ (r + 2 + (4 * j + 3) + 1) (by omega)
  obtain ⟨T'⟩ := h₂ (r + 2 + (4 * j + 3) + 1) (by omega)
  obtain ⟨D⟩ := hc H M hM inferInstance f T
  obtain ⟨D'⟩ := hc H M' hM' inferInstance f' T'
  have hq' : r + 2 + (4 * j + 3) + 2 = (r + 2) + (4 * j + 3 + 2) := by omega
  obtain ⟨μ, hμ⟩ := hpt r (by omega) (4 * j + 3) (by omega) F hq'
  have hp : 0 + 4 * (j + 1) = 4 * j + 3 + 1 := by omega
  let s : ℤ := ordinarySignature M
  have hsig : complexSymmetricSignatureStableClass M f =
      s • complexSymmetricSignatureStableClass M' f' :=
    complexSymmetricSignatureStableClass_eq_ordinarySignature_smul M M' x (hNsig I)
  have hc' : (s : ℚ) • D'.chain ∈ (singularComplex ℚ
      (OrientedPlane (r + 2 + (4 * j + 3) + 2) (r + 2) × classifyingSpace H)).cycles
        (4 * j + 3 + 1) := Submodule.smul_mem _ _ D'.chain_cycle
  have hx : homologyMap (transverseAdTotalComparison H (r + 2 + (4 * j + 3) + 2) (r + 2) ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport H).hom)
        ((4 * j + 3 + 1 : ℕ) : ℤ)
        ((transverseAdChains (r + 2 + (4 * j + 3) + 2) (r + 2) (classifyingSpace H)).homologyπ _
          D.adCycle) =
      homologyMap (transverseAdTotalComparison H (r + 2 + (4 * j + 3) + 2) (r + 2) ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport H).hom)
        ((4 * j + 3 + 1 : ℕ) : ℤ)
        ((transverseAdChains (r + 2 + (4 * j + 3) + 2) (r + 2) (classifyingSpace H)).homologyπ _
          (s • D'.adCycle)) := by
    rw [map_zsmul, map_zsmul]
    exact D.signature_eq.trans (hsig.trans (congrArg (s • ·) D'.signature_eq.symm))
  have hw : singularShiftedEquiv 0
        (OrientedPlane (r + 2 + (4 * j + 3) + 2) (r + 2) × classifyingSpace H) (4 * j + 3 + 1)
        ((4 * j + 3 + 1 : ℕ) : ℤ) (sub_zero _)
        ((shiftedSingular 0
          (OrientedPlane (r + 2 + (4 * j + 3) + 2) (r + 2) × classifyingSpace H)).iCycles
          ((4 * j + 3 + 1 : ℕ) : ℤ) (s • D'.baseCycle)) = (s : ℚ) • D'.chain := by
    rw [map_zsmul, map_zsmul, D'.base_eq, Int.cast_smul_eq_zsmul]
  have hwx : homologyMap (ThomSpace.thomChain F) ((4 * j + 3 + 1 : ℕ) : ℤ)
        ((shiftedSingular 0
          (OrientedPlane (r + 2 + (4 * j + 3) + 2) (r + 2) × classifyingSpace H)).homologyπ _
          (s • D'.baseCycle)) =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap (r + 2 + (4 * j + 3) + 2) (r + 2)
          (classifyingSpace H)) ((r + 2 : ℕ) : ℤ) ≫ ThomSpace.thomProjection)
        ((4 * j + 3 + 1 : ℕ) : ℤ)
        ((transverseAdChains (r + 2 + (4 * j + 3) + 2) (r + 2) (classifyingSpace H)).homologyπ _
          (s • D'.adCycle)) := by
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    exact congrArg (s • ·) D'.thom_eq
  have key := cup_eval_eq_of_transverse F H 0 (j + 1) (4 * j + 3 + 1) hp hreg
    ((actualAssemblyMap_bijective_iff H ((4 * j + 3 + 1 : ℕ) : ℤ)).mp (assembly H _)).injective
    (fun K => quasiIso_transverseAdSimplexMap_borelOrbit (r + 2 + (4 * j + 3) + 2) (r + 2) H K)
    (quasiIso_transverseAdSimplexMap_classifyingSpace (r + 2 + (4 * j + 3) + 2) (r + 2) H)
    μ (planeHirzebruchClass hq' (j + 1)) hμ (rationalCohomologyUnit (classifyingSpace H))
    D.adCycle (s • D'.adCycle) hx D.chain ((s : ℚ) • D'.chain) D.chain_cycle hc' D.baseCycle
    (s • D'.baseCycle) D.base_eq hw D.thom_eq hwx
  have ev := cup_eval_of_fundamentalClass (OrientedPlane (r + 2 + (4 * j + 3) + 2) (r + 2))
    (classifyingSpace H) 0 (4 * (j + 1)) (4 * j + 3 + 1) hp M (planeInclusion.comp D.normal) f
    (rationalCohomologyUnit (classifyingSpace H)) (planeHirzebruchClass hq' (j + 1)) t D.chain
    D.chain_cycle D.chain_class
  have ev' := cup_eval_of_fundamentalClass (OrientedPlane (r + 2 + (4 * j + 3) + 2) (r + 2))
    (classifyingSpace H) 0 (4 * (j + 1)) (4 * j + 3 + 1) hp M' (planeInclusion.comp D'.normal) f'
    (rationalCohomologyUnit (classifyingSpace H)) (planeHirzebruchClass hq' (j + 1)) t D'.chain
    D'.chain_cycle D'.chain_class
  have hq : r + 2 + (4 * j + 3) + 1 = (r + 2) + (4 * j + 3 + 1) := by omega
  have eL := (isSmoothHirzebruchLClass_existsUnique M hM (j + 1)).unique hL
    (isSmoothHirzebruchLClass_gaussMap M D.tubular D.normal D.normal_projection hq hq' (j + 1))
  have eL' := isSmoothHirzebruchLClass_gaussMap M' D'.tubular D'.normal D'.normal_projection hq hq'
    (j + 1)
  have hu (P : ClosedOrientedManifold.{0} (4 * j + 3 + 1))
      (g : P.space ⟶ classifyingSpace H) (c : rationalCohomology P.space (4 * (j + 1))) :
      rationalCupProduct P.space 0 (4 * (j + 1)) (4 * j + 3 + 1) hp
        (rationalCohomologyMap g 0 (rationalCohomologyUnit (classifyingSpace H))) c
        P.rationalFundamentalClass = c P.rationalFundamentalClass := by
    rw [rationalCohomologyUnit_pullback]
    exact congrArg (fun a : rationalCohomology P.space (4 * (j + 1)) =>
      a P.rationalFundamentalClass) (rationalCupProduct_unit_left P.space (4 * (j + 1)) c)
  have hs : (singularComplex ℚ _).cycleClass ((s : ℚ) • D'.chain) hc' =
      (s : ℚ) • (singularComplex ℚ _).cycleClass D'.chain D'.chain_cycle :=
    (singularComplex ℚ _).cycleClass_smul (s : ℚ) D'.chain_cycle
  rw [hs, map_smul, map_smul] at key
  have key' := ev.symm.trans (key.trans (congrArg ((s : ℚ) • ·) ev'))
  have eM' : rationalCohomologyMap (TopCat.ofHom (planeInclusion.comp D'.normal) :
        M'.space ⟶ TopCat.of (OrientedPlane (r + 2 + (4 * j + 3) + 2) (r + 2))) (4 * (j + 1))
      (planeHirzebruchClass hq' (j + 1)) M'.rationalFundamentalClass = 1 := hNL I _ eL'
  erw [hu, hu, eM', smul_eq_mul] at key'
  have k : rationalCohomologyMap (TopCat.ofHom (planeInclusion.comp D.normal) :
        M.space ⟶ TopCat.of (OrientedPlane (r + 2 + (4 * j + 3) + 2) (r + 2))) (4 * (j + 1))
      (planeHirzebruchClass hq' (j + 1)) M.rationalFundamentalClass = (s : ℚ) :=
    mul_left_cancel₀ ht (key'.trans (by ring))
  exact k.symm.trans (congrArg (fun a : rationalCohomology M.space (4 * (j + 1)) =>
    a M.rationalFundamentalClass) eL).symm

theorem smooth_ordinarySignature_eq_hirzebruchNumber_of_pos (j : ℕ)
    (M : ClosedOrientedManifold.{0} (4 * (j + 1))) (hM : IsSmoothAtlas M) [Nonempty M.space]
    (L : rationalCohomology M.space (4 * (j + 1))) (hL : IsSmoothHirzebruchLClass M (j + 1) L) :
    (ordinarySignature M : ℚ) = L M.rationalFundamentalClass :=
  smooth_ordinarySignature_eq_hirzebruchNumber_of_group PUnit.{1} j M hM L hL

end

end Novikov
